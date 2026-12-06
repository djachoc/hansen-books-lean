import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Hansen_PSE.Ch09.Edgeworth.SmoothFunctionExpansion
import Hansen_PSE.Ch09.Edgeworth.WhitenAndAlign

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Polynomial
open scoped ENNReal NNReal Topology Asymptotics InnerProductSpace Matrix

namespace Hansen_PSE.Ch09

open SmoothEdgeworth

/-- Multivariate Cramér condition on a law on `EuclideanSpace ℝ ι`:
`limsup_{‖t‖ → ∞} ‖charFun F t‖ < 1`, i.e., `‖charFun F t‖ ≤ c < 1` off a compact set. -/
def MultivariateCramerCondition {ι : Type*} [Fintype ι]
    (F : Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ᶠ t in Filter.cocompact (EuclideanSpace ℝ ι), ‖charFun F t‖ ≤ c


open Hansen_PSE.Common

theorem multivariateCramer_nonRedundant
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ ι} (h : MultivariateCramerCondition (P.map W)) :
    NonRedundantCramerCondition P W := by
  classical
  let V : Matrix ι ι ℝ := Matrix.of fun i j =>
    ProbabilityTheory.covariance (fun ω => W ω i) (fun ω => W ω j) P
  let K := LinearMap.ker (Matrix.toEuclideanLin V)
  change ∃ c : ℝ, c < 1 ∧ ∀ᶠ t : Kᗮ in cocompact Kᗮ,
    ‖charFun (P.map W) (t : EuclideanSpace ℝ ι)‖ ≤ c
  obtain ⟨c, hc, hFar⟩ := h
  exact ⟨c, hc, K.isClosed_orthogonal.isClosedEmbedding_subtypeVal.tendsto_cocompact.eventually hFar⟩

/-- PSE Theorem 9.11. The two-term smooth-function expansion for any finite
coordinate set, with the statistic already centered and normalized. -/
theorem edgeworth_smooth_sample_mean_two_terms
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hI : iIndepFun W P) (hId : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hFour : MemLp (W 0) 4 P)
    (hCramer : MultivariateCramerCondition (P.map (W 0)))
    {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiffAt ℝ 4 F (∫ w, W 0 w ∂P))
    (hFzero : F (∫ w, W 0 w ∂P) = 0)
    (hFunit : (∫ w, (fderiv ℝ F (∫ z, W 0 z ∂P)
      (W 0 w - (∫ z, W 0 z ∂P)))^2 ∂P) = 1) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ => ⨆ x : ℝ,
        |P.real {w | Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) ≤ x} -
          (cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
            (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|) =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  obtain ⟨d, Z, G, hZm, hZI, hZId, hZ₄, hMean, hCov, hC, hG, hG₀, hGL, hRead⟩ :=
    edgeworth_whiten_and_align_raw_smooth_sample hFour hI hId
      (multivariateCramer_nonRedundant hCramer) F hF hFzero hFunit
  obtain ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, hExpansion⟩ :=
    edgeworth_iid_smooth_function_two_terms hZm hZI hZId hZ₄ hMean hCov hC hG hG₀ hGL
  refine ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, hExpansion.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 1
  funext x
  have hProb :
      P.real {w | Real.sqrt (n : ℝ) * G ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i w) ≤ x} =
        P.real {w | Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) ≤ x} := by
    apply measureReal_congr
    filter_upwards [hRead n hn] with w hw
    simp only [hw]
  rw [hProb]

/-- PSE Theorem 9.11. The population covariance entry is the centered second
moment of the scalar Jacobian projection. -/
theorem edgeworth_scalar_jacobian_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : ℕ} {W : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hW : MemLp W 2 P) (H : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    (∫ w, (H (W w - (∫ z, W z ∂P)) 0)^2 ∂P) =
      (clmToMatrix H * covMatrix W P * (clmToMatrix H)ᵀ) 0 0 := by
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L := proj.comp H
  let t : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 (clmToMatrix H 0)
  have hInner (v : EuclideanSpace ℝ (Fin ℓ)) : ⟪t, v⟫_ℝ = L v := by
    change ⟪t, v⟫_ℝ = H v 0
    conv_rhs => rw [← matrixToEuclideanCLMRect_clmToMatrix H]
    rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    simp [t, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hM := (hW.continuousLinearMap_comp L).aemeasurable
  have hMean : (∫ w, L (W w) ∂P) = L (∫ w, W w ∂P) :=
    L.integral_comp_comm (hW.integrable (by norm_num))
  have hV := variance_inner_eq_dotProduct_covMatrix hW t
  simp_rw [hInner] at hV
  rw [variance_eq_integral hM, hMean] at hV
  calc
    _ = ∫ w, (L (W w) - L (∫ z, W z ∂P))^2 ∂P := by
      apply integral_congr_ae
      exact ae_of_all P fun w => by
        change (L (W w - (∫ z, W z ∂P)))^2 = _
        rw [map_sub]
    _ = t.ofLp ⬝ᵥ (covMatrix W P) *ᵥ t.ofLp := hV
    _ = _ := by
      simp only [t, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

-- Allow extra elaboration time for the population variance normalization.
set_option maxHeartbeats 250000 in
-- The statement keeps Borel measurability of the outer function as a hypothesis, although the proof does not use it.
set_option linter.unusedVariables false in
/-- PSE Theorem 9.11.
Uniform two-term `o(n⁻¹)` Edgeworth expansion in the smooth function model (Hall 1992, Theorem 2.2),
with the misprinted exponential condition replaced by the multivariate Cramér condition
`MultivariateCramerCondition (P.map (fun ω => g (X 0 ω)))` and explicit positivity
`σ_β² = Hᵀ V H > 0`. -/
theorem theorem_9_11
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL4 : MemLp (fun ω => g (X 0 ω)) 4 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)} (hh_meas : Measurable h)
    (hh_C4 : ContDiffAt ℝ 4 h (P[fun ω => g (X 0 ω)]))
    (hVβ_pos : 0 < Hansen_PSE.Ch08.asympCov g (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P 0 0)
    (hCramer : MultivariateCramerCondition (P.map (fun ω => g (X 0 ω)))) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {ω |
              Real.sqrt (n : ℝ) *
                (h (Hansen_PSE.Ch08.pluginSampleMean g X n ω) 0 -
                  h (P[fun ω => g (X 0 ω)]) 0) /
                Real.sqrt
                  (Hansen_PSE.Ch08.asympCov g
                    (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P 0 0) ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let W := fun i w => g (X i w)
  let θ := ∫ w, W 0 w ∂P
  let H := fderiv ℝ h θ
  let v := Hansen_PSE.Ch08.asympCov g H X P 0 0
  let σ := Real.sqrt v
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L := proj.comp H
  let F := fun u => (proj (h u) - proj (h θ)) / σ
  have hI : iIndepFun W P := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hId (i : ℕ) : IdentDistrib (W i) (W 0) P P := (hident i).comp hg_meas
  have hF : ContDiffAt ℝ 4 F θ :=
    (((proj.contDiff.contDiffAt.comp θ hh_C4).sub contDiffAt_const).div_const σ)
  have hFzero : F θ = 0 := by simp [F]
  have hDL : HasFDerivAt (fun u => proj (h u) - proj (h θ)) L θ :=
    (proj.hasFDerivAt.comp θ (hh_C4.differentiableAt (by norm_num)).hasFDerivAt).sub_const _
  have hDF : HasFDerivAt F (σ⁻¹ • L) θ := by
    exact (hDL.mul_const σ⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)

  have hv : 0 < v := hVβ_pos
  have hSecond : (∫ w, (L (W 0 w - θ))^2 ∂P) = v :=
    edgeworth_scalar_jacobian_variance (hL4.mono_exponent (by norm_num)) H

  have hUnit : (∫ w, (fderiv ℝ F θ (W 0 w - θ))^2 ∂P) = 1 := by
    simp only [hDF.fderiv, smul_apply, smul_eq_mul, mul_pow]
    rw [integral_const_mul, hSecond, inv_pow, show σ^2 = v from Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'

  obtain ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, hExpansion⟩ :=
    edgeworth_smooth_sample_mean_two_terms (P := P) (W := W) (F := F)
      hI hId hL4 hCramer hF hFzero hUnit

  have hProb (n : ℕ) (x : ℝ) :
      P.real {w | Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) ≤ x} =
        P.real {w | Real.sqrt (n : ℝ) * (h (Hansen_PSE.Ch08.pluginSampleMean g X n w) 0 - h θ 0) / σ ≤ x} := by
    apply congrArg P.real
    ext w
    change Real.sqrt (n : ℝ) * ((h (Hansen_PSE.Ch08.pluginSampleMean g X n w) 0 - h θ 0) / σ) ≤ x ↔
      Real.sqrt (n : ℝ) * (h (Hansen_PSE.Ch08.pluginSampleMean g X n w) 0 - h θ 0) / σ ≤ x
    rw [mul_div_assoc]

  refine ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, ?_⟩
  simpa only [hProb] using hExpansion

/-- PSE Theorem 9.11. The two-term smooth-function expansion under the Cramér
condition restricted to the orthogonal complement of the covariance kernel, which
allows collinear or deterministic coordinates such as an intercept. -/
theorem edgeworth_smooth_sample_mean_two_terms_nonRedundant
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hI : iIndepFun W P) (hId : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hFour : MemLp (W 0) 4 P)
    (hCramer : NonRedundantCramerCondition P (W 0))
    {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiffAt ℝ 4 F (∫ w, W 0 w ∂P))
    (hFzero : F (∫ w, W 0 w ∂P) = 0)
    (hFunit : (∫ w, (fderiv ℝ F (∫ z, W 0 z ∂P)
      (W 0 w - (∫ z, W 0 z ∂P)))^2 ∂P) = 1) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ => ⨆ x : ℝ,
        |P.real {w | Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) ≤ x} -
          (cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
            (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|) =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  obtain ⟨d, Z, G, hZm, hZI, hZId, hZ₄, hMean, hCov, hC, hG, hG₀, hGL, hRead⟩ :=
    edgeworth_whiten_and_align_raw_smooth_sample hFour hI hId hCramer F hF hFzero hFunit
  obtain ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, hExpansion⟩ :=
    edgeworth_iid_smooth_function_two_terms hZm hZI hZId hZ₄ hMean hCov hC hG hG₀ hGL
  refine ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, hExpansion.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 1
  funext x
  have hProb :
      P.real {w | Real.sqrt (n : ℝ) * G ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i w) ≤ x} =
        P.real {w | Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) ≤ x} := by
    apply measureReal_congr
    filter_upwards [hRead n hn] with w hw
    simp only [hw]
  rw [hProb]

/-- PSE Theorem 9.11. The same uniform two-term `o(n⁻¹)` expansion as `theorem_9_11`,
without measurability of `h` and with the Cramér condition required only on the
orthogonal complement of the kernel of `V = Var[g(X)]`. It implies `theorem_9_11`. -/
theorem theorem_9_11_nonRedundant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL4 : MemLp (fun ω => g (X 0 ω)) 4 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)}
    (hh_C4 : ContDiffAt ℝ 4 h (P[fun ω => g (X 0 ω)]))
    (hVβ_pos : 0 < Hansen_PSE.Ch08.asympCov g (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P 0 0)
    (hCramer : NonRedundantCramerCondition P (fun ω => g (X 0 ω))) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {ω |
              Real.sqrt (n : ℝ) *
                (h (Hansen_PSE.Ch08.pluginSampleMean g X n ω) 0 -
                  h (P[fun ω => g (X 0 ω)]) 0) /
                Real.sqrt
                  (Hansen_PSE.Ch08.asympCov g
                    (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P 0 0) ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let W := fun i w => g (X i w)
  let θ := ∫ w, W 0 w ∂P
  let H := fderiv ℝ h θ
  let v := Hansen_PSE.Ch08.asympCov g H X P 0 0
  let σ := Real.sqrt v
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L := proj.comp H
  let F := fun u => (proj (h u) - proj (h θ)) / σ
  have hI : iIndepFun W P := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hId (i : ℕ) : IdentDistrib (W i) (W 0) P P := (hident i).comp hg_meas
  have hF : ContDiffAt ℝ 4 F θ :=
    (((proj.contDiff.contDiffAt.comp θ hh_C4).sub contDiffAt_const).div_const σ)
  have hFzero : F θ = 0 := by simp [F]
  have hDL : HasFDerivAt (fun u => proj (h u) - proj (h θ)) L θ :=
    (proj.hasFDerivAt.comp θ (hh_C4.differentiableAt (by norm_num)).hasFDerivAt).sub_const _
  have hDF : HasFDerivAt F (σ⁻¹ • L) θ := by
    exact (hDL.mul_const σ⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hv : 0 < v := hVβ_pos
  have hSecond : (∫ w, (L (W 0 w - θ))^2 ∂P) = v :=
    edgeworth_scalar_jacobian_variance (hL4.mono_exponent (by norm_num)) H
  have hUnit : (∫ w, (fderiv ℝ F θ (W 0 w - θ))^2 ∂P) = 1 := by
    simp only [hDF.fderiv, smul_apply, smul_eq_mul, mul_pow]
    rw [integral_const_mul, hSecond, inv_pow, show σ^2 = v from Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  obtain ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, hExpansion⟩ :=
    edgeworth_smooth_sample_mean_two_terms_nonRedundant (P := P) (W := W) (F := F)
      hI hId hL4 hCramer hF hFzero hUnit
  have hProb (n : ℕ) (x : ℝ) :
      P.real {w | Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) ≤ x} =
        P.real {w | Real.sqrt (n : ℝ) *
          (h (Hansen_PSE.Ch08.pluginSampleMean g X n w) 0 - h θ 0) / σ ≤ x} := by
    apply congrArg P.real
    ext w
    change Real.sqrt (n : ℝ) * ((h (Hansen_PSE.Ch08.pluginSampleMean g X n w) 0 - h θ 0) / σ) ≤ x ↔
      Real.sqrt (n : ℝ) * (h (Hansen_PSE.Ch08.pluginSampleMean g X n w) 0 - h θ 0) / σ ≤ x
    rw [mul_div_assoc]
  refine ⟨p₁, p₂, hD₁, hP₁, hD₂, hP₂, ?_⟩
  simpa only [hProb] using hExpansion

end Hansen_PSE.Ch09
