import Hansen_METRICS.Ch14.MixingLimits
import Hansen_PSE.Common.MultivariateGaussian
import StatLean.TimeSeries.Mixing.LimitTheorems
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.LevyConvergence

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Matrix Hansen_PSE.Common
open scoped Topology ENNReal RealInnerProductSpace Matrix

namespace Hansen_METRICS.Ch14

private theorem finite_laws_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hS : StrictlyStationary P X) :
    StatLean.TimeSeries.IsStrictlyStationary X P := by
  intro n t k
  let F := fun (y : ℤ → ℝ) (i : Fin n) => y (t i)
  let path := fun ω j => X j ω
  have hPath : Measurable path := measurable_pi_iff.mpr hX
  have hF : Measurable F := measurable_pi_iff.mpr fun i => measurable_pi_apply (t i)
  have hShift := strictlyStationary_shiftBy hS k
  have hEq := congrArg (Measure.map F) hShift.map_eq
  rw [Measure.map_map hF (measurable_timeShiftBy k)] at hEq
  change (P.map path).map (F ∘ timeShiftBy k) = (P.map path).map F at hEq
  rw [Measure.map_map (hF.comp (measurable_timeShiftBy k)) hPath, Measure.map_map hF hPath] at hEq
  have ha : Measurable (fun ω i => X (t i + k) ω) := measurable_pi_iff.mpr fun i => hX _
  have hb : Measurable (fun ω i => X (t i) ω) := measurable_pi_iff.mpr fun i => hX _
  rw [Measure.map₀_of_measurable ha, Measure.map₀_of_measurable hb]
  exact hEq

private theorem alphaCoeff_transform_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → E} {f : E → ℝ}
    (hf : Measurable f) (l : ℕ) :
    StatLean.TimeSeries.alphaCoeff (fun t ω => f (U t ω)) P l ≤ alphaMix P U l := by
  unfold StatLean.TimeSeries.alphaCoeff
  apply alphaMixCoeff_le_alphaMix (Y := U) (t := (l : ℤ))
  · rw [sub_self]
    apply iSup_le fun s => iSup_le fun hs => ?_
    exact (hf.comp (pastSigma_measurable (Y := U) (show s ≤ 0 from hs))).comap_le
  · apply iSup_le fun s => iSup_le fun hs => ?_
    exact (hf.comp (futureSigma_measurable (Y := U) (show (l : ℤ) ≤ s from hs))).comap_le

private theorem normalizedScalarSum_shift_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hS : StrictlyStationary P X) (n : ℕ) :
    P.map (normalizedSampleSum14 X n) =
      P.map (fun ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X ((i : ℤ) + 1) ω) := by
  let F := fun y : ℤ → ℝ => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, y (i : ℤ)
  let path := fun ω t => X t ω
  have hPath : Measurable path := measurable_pi_iff.mpr hX
  have hF : Measurable F := measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply _)
  have hShift : MeasurePreserving timeShift (processLaw P X) (processLaw P X) := hS
  have h := congrArg (Measure.map F) hShift.map_eq
  rw [Measure.map_map hF measurable_timeShift] at h
  change (P.map path).map (F ∘ timeShift) = (P.map path).map F at h
  rw [Measure.map_map (hF.comp measurable_timeShift) hPath, Measure.map_map hF hPath] at h
  exact h.symm

private theorem tsum_acvf_eq_symmetric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hS : StrictlyStationary P X)
    (hsum : Summable (StatLean.TimeSeries.acvf X P)) :
    (∑' k : ℤ, StatLean.TimeSeries.acvf X P k) =
      StatLean.TimeSeries.acvf X P 0 + 2 * ∑' j : ℕ, StatLean.TimeSeries.acvf X P ((j : ℤ) + 1) := by
  let g := StatLean.TimeSeries.acvf X P
  have hSym (k : ℤ) : g (-k) = g k := by
    have h := strictlyStationary_covariance_lag hX hS
      (f := id) (g := id) measurable_id measurable_id k 0
    rw [zero_sub] at h
    change cov[X k, X 0; P] = cov[X 0, X (-k); P] at h
    simpa only [g, StatLean.TimeSeries.acvf, covariance_comm (X (-k))] using h.symm
  have hA : Summable (fun n : ℕ => g (n : ℤ)) := hsum.comp_injective (by exact_mod_cast Nat.cast_injective)
  have hB : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) :=
    hsum.comp_injective (fun i j hij => by omega)
  have hRec : (fun k : ℤ => Int.rec (fun n => g (n : ℤ)) (fun n => g (-((n : ℤ) + 1))) k) = g := by
    funext k
    cases k <;> rfl
  have hT := tsum_int_rec hA hB
  rw [hRec, ← hA.sum_add_tsum_nat_add 1] at hT
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one, hSym] at hT
  rw [hT]
  ring

set_option maxHeartbeats 2200000 in
private theorem scalar_mixing_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hS : StrictlyStationary P X) {r : ℝ} (hr : 2 < r)
    (hMom : MemLp (X 0) (ENNReal.ofReal r) P) (hMean : (∫ ω, X 0 ω ∂P) = 0)
    (hMix : Summable (fun l => StatLean.TimeSeries.alphaCoeff X P l ^ (1 - 2 / r))) (u : ℝ) :
    Tendsto (fun n : ℕ => charFun (P.map (normalizedSampleSum14 X n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (∑' k : ℤ, StatLean.TimeSeries.acvf X P k))) u)) := by
  let g := StatLean.TimeSeries.acvf X P
  let σ := g 0 + 2 * ∑' j : ℕ, g ((j : ℤ) + 1)
  let S := fun (n : ℕ) ω => ∑ i ∈ Finset.range n, X ((i : ℤ) + 1) ω
  let Z := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * S n ω
  have hStat := finite_laws_stationary hX hS
  obtain ⟨hsum, hRate⟩ := StatLean.TimeSeries.summable_acvf_and_var_rate_debt hX hStat hr hMom hMean hMix
  have hRate' : Tendsto (fun n => variance (Z n) P) atTop (𝓝 σ) := by
    refine hRate.congr fun n => ?_
    change (n : ℝ)⁻¹ * variance (S n) P = variance (fun ω => (Real.sqrt n)⁻¹ * S n ω) P
    rw [variance_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hσ : 0 ≤ σ := ge_of_tendsto' hRate' (fun _ => variance_nonneg _ _)
  have hT : Tendsto (fun n => charFun (P.map (Z n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal σ)) u)) := by
    rcases eq_or_lt_of_le hσ with hσ₀ | hσpos
    · have h₂ (t : ℤ) : MemLp (X t) 2 P := ((strictlyStationary_identDistrib hX hS t).memLp_iff.mpr
        hMom).mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hr.le)
      have hZ₂ (n : ℕ) : MemLp (Z n) 2 P := by
        have hS₂ : MemLp (S n) 2 P := memLp_finsetSum _ (fun i _ => h₂ ((i : ℤ) + 1))
        exact hS₂.const_mul _
      have hMeanZ (n : ℕ) : (∫ ω, Z n ω ∂P) = 0 := by
        dsimp [Z, S]
        rw [integral_const_mul, integral_finsetSum (Finset.range n)
          (f := fun i : ℕ => X ((i : ℤ) + 1)) (fun i _ => (h₂ _).integrable one_le_two)]
        have h0 (i : ℕ) : (∫ ω, X ((i : ℤ) + 1) ω ∂P) = 0 :=
          (strictlyStationary_identDistrib hX hS _).integral_eq.trans hMean
        simp_rw [h0, Finset.sum_const_zero, mul_zero]
      have hRate₀ : Tendsto (fun n => variance (Z n) P) atTop (𝓝 0) := hσ₀.symm ▸ hRate'
      have hProb := AsymptoticStatistics.tendstoInMeasure_of_tendsto_mean_of_tendsto_variance hZ₂
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hMeanZ n).symm) hRate₀
      have hDist := hProb.tendstoInDistribution (fun n => (hZ₂ n).aemeasurable)
      have hChar := hDist.tendsto_charFun u
      simpa [← hσ₀, gaussianReal_zero_var] using hChar
    · exact StatLean.TimeSeries.clt_of_alphaMixing_debt hX hStat hr hMom hMean hMix hσpos u
  rw [tsum_acvf_eq_symmetric hX hS (summable_abs_iff.mp hsum)]
  simpa only [normalizedScalarSum_shift_law hX hS] using hT

set_option maxHeartbeats 2200000 in
private theorem projected_acvf_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {U : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h₂ : ∀ t, MemLp (U t) 2 P) (v : EuclideanSpace ℝ (Fin d))
    {Γ : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hΓ : ∀ l i j, Γ l i j = cov[fun ω => U 0 ω i, fun ω => U l ω j; P])
    (hCov : ∀ i j, Summable (fun l => |Γ l i j|)) :
    (∑' l : ℤ, StatLean.TimeSeries.acvf (fun t ω => ⟪v, U t ω⟫) P l) =
      v.ofLp ⬝ᵥ (Matrix.of fun i j => ∑' l : ℤ, Γ l i j) *ᵥ v.ofLp := by
  have hQ (l : ℤ) : StatLean.TimeSeries.acvf (fun t ω => ⟪v, U t ω⟫) P l =
      ∑ i : Fin d, ∑ j : Fin d, v i * Γ l i j * v j := by
    unfold StatLean.TimeSeries.acvf
    rw [covariance_comm]
    have hLin (t : ℤ) : (fun ω => ⟪v, U t ω⟫) = fun ω => ∑ i : Fin d, v i * U t ω i := by
      funext ω
      simp [PiLp.inner_apply, mul_comm]
    have hL (t : ℤ) (i : Fin d) : MemLp (fun ω => v i * U t ω i) 2 P :=
      ((h₂ t).eval_piLp (i := i)).const_mul _
    change cov[fun ω => ⟪v, U 0 ω⟫, fun ω => ⟪v, U l ω⟫; P] = _
    rw [hLin 0, hLin l, covariance_fun_sum_fun_sum (hL 0) (hL l)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, ← hΓ]
    ring
  simp_rw [hQ]
  have hEntry (i j : Fin d) : Summable (fun l => v i * Γ l i j * v j) :=
    ((summable_abs_iff.mp (hCov i j)).mul_left _).mul_right _
  rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hEntry i j))]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum (fun j _ => hEntry i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_mul_right, tsum_mul_left]
  ring

set_option maxHeartbeats 2500000 in
/-- ECON Theorem 14.15. The strong mixing central limit theorem for a
stationary vector process, allowing singular long-run covariance. -/
theorem theorem_14_15 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {U : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ∀ t, Measurable (U t)) (hS : StrictlyStationary P U)
    (hMean : (∫ ω, U 0 ω ∂P) = 0) {r : ℝ} (hr : 2 < r) (hMom : MemLp (U 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l => alphaMix P U l ^ (1 - 2 / r))) :
    let Γ := fun (l : ℤ) => Matrix.of fun i j : Fin d =>
      cov[fun ω => U 0 ω i, fun ω => U l ω j; P]
    let V := Matrix.of fun i j => ∑' l : ℤ, Γ l i j
    (∀ i j, Summable fun l => |Γ l i j|) ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ) (normalizedSampleSum14 U)
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 V) := by
  intro Γ V
  obtain ⟨hCov, hCovLim⟩ := result_14_13_of_mixing hU hS hr hMom hMix
  have h₂ (t : ℤ) : MemLp (U t) 2 P :=
    ((strictlyStationary_identDistrib hU hS t).memLp_iff.mpr hMom).mono_exponent
      (by exact_mod_cast ENNReal.ofReal_le_ofReal hr.le)
  have hZ₂ (n : ℕ) : MemLp (normalizedSampleSum14 U n) 2 P := by
    change MemLp ((Real.sqrt n)⁻¹ • (fun ω => ∑ i ∈ Finset.range n, U i ω)) 2 P
    exact (memLp_finsetSum (Finset.range n) (fun i _ => h₂ i)).const_smul _
  have hPsd : V.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hCovLim
    (Eventually.of_forall fun n => covMatrix_posSemidef (hZ₂ n))
  refine ⟨hCov, ?_⟩
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hZ₂ n).aemeasurable) measurable_id.aemeasurable
  intro v
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ v
  let X := fun t ω => B (U t ω)
  have hX (t : ℤ) : Measurable (X t) := B.continuous.measurable.comp (hU t)
  have hSX : StrictlyStationary P X := by
    have h := theorem_14_2 hU hS (φ := fun z => B (z 0))
      (B.continuous.measurable.comp (measurable_pi_apply 0))
    simpa only [Nat.cast_zero, sub_zero, X] using h
  have hθ : 0 ≤ 1 - 2 / r := by
    have hv : 2 / r < 1 := (div_lt_one (by linarith : 0 < r)).mpr hr
    linarith
  have hA (l : ℕ) : 0 ≤ StatLean.TimeSeries.alphaCoeff X P l :=
    StatLean.TimeSeries.alphaMixCoeff_nonneg
  have hMixX : Summable (fun l => StatLean.TimeSeries.alphaCoeff X P l ^ (1 - 2 / r)) :=
    hMix.of_nonneg_of_le (fun l => Real.rpow_nonneg (hA l) _) fun l =>
      Real.rpow_le_rpow (hA l) (alphaCoeff_transform_le (U := U) B.continuous.measurable l) hθ
  have hXMean : (∫ ω, X 0 ω ∂P) = 0 := by
    have hI : Integrable (U 0) P := (h₂ 0).integrable one_le_two
    rw [show (∫ ω, X 0 ω ∂P) = B (∫ ω, U 0 ω ∂P) from B.integral_comp_comm hI, hMean, map_zero]
  have hChar := scalar_mixing_charFun hX hSX hr (B.comp_memLp' hMom) hXMean hMixX 1
  have hV : (∑' l : ℤ, StatLean.TimeSeries.acvf X P l) = v.ofLp ⬝ᵥ V *ᵥ v.ofLp :=
    projected_acvf_sum h₂ v (Γ := Γ) (fun _ _ _ => rfl) hCov
  have hV₀ : 0 ≤ v.ofLp ⬝ᵥ V *ᵥ v.ofLp := by
    simpa using hPsd.dotProduct_mulVec_nonneg v.ofLp
  have hRhs : charFun (gaussianReal 0 (Real.toNNReal (∑' l : ℤ, StatLean.TimeSeries.acvf X P l))) 1 =
      charFun (multivariateGaussian 0 V) v := by
    rw [charFun_multivariateGaussian hPsd, charFun_gaussianReal, hV]
    simp [max_eq_left hV₀]
  have hLhs (n : ℕ) :
      charFun (P.map (normalizedSampleSum14 U n)) v = charFun (P.map (normalizedSampleSum14 X n)) 1 := by
    rw [charFun_map_eq_charFun_map_inner_one (hZ₂ n).aemeasurable]
    congr 1
    apply congrArg (fun f : Ω → ℝ => P.map f)
    funext ω
    rw [real_inner_comm v]
    change B (normalizedSampleSum14 U n ω) = normalizedSampleSum14 X n ω
    simp [normalizedSampleSum14, X]
  simpa only [Measure.map_id, hLhs, ← hRhs] using hChar

end Hansen_METRICS.Ch14
