import Hansen_PSE.Ch09.EdgeworthSmoothFunction
import Hansen_PSE.Ch09.EdgeworthStudentizedMoments
import Hansen_PSE.Ch09.StudentizationDilation

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal NNReal Topology Asymptotics

namespace Hansen_PSE.Ch09

open Hansen_PSE.Ch08 Hansen_PSE.Common SmoothEdgeworth

/-- Uniform studentized Edgeworth expansion using the nonredundant augmented directions. -/
theorem theorem_9_12_nonRedundant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL8 : MemLp (fun ω => g (X 0 ω)) 8 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)}
    (hh_C5 : ContDiffAt ℝ 5 h (P[fun ω => g (X 0 ω)]))
    (hVβ_pos : 0 < Hansen_PSE.Ch08.asympCov g (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P 0 0)
    (hCramer : NonRedundantCramerCondition P (fun ω => vechAugment (g (X 0 ω)))) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {ω |
              Real.sqrt (n : ℝ) *
                (h (Hansen_PSE.Ch08.pluginSampleMean g X n ω) 0 -
                  h (P[fun ω => g (X 0 ω)]) 0) /
                Real.sqrt (Hansen_PSE.Ch08.pluginAsympCov g h X n ω 0 0) ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let W := fun i w => vechAugment (g (X i w))
  let θ := ∫ w, g (X 0 w) ∂P
  let μ := ∫ w, W 0 w ∂P
  let V := asympCov g (fderiv ℝ h θ) X P 0 0
  let F := vechStudentizingMap h θ
  have hV : 0 < V := hVβ_pos
  have hWmap : Measurable (fun x => vechAugment (g x)) :=
    measurable_vechAugment.comp hg_meas
  have hWI : iIndepFun W P := hindep.comp (fun _ x => vechAugment (g x)) (fun _ => hWmap)
  have hWId : ∀ i, IdentDistrib (W i) (W 0) P P := fun i => (hident i).comp hWmap
  have hW₄ : MemLp (W 0) 4 P := vechAugment_memLp_four hL8
  obtain ⟨hF,hFzero,hDeriv⟩ := vechStudentizingMap_inputs hL8 hh_C5 hVβ_pos
  change ∀ w, fderiv ℝ F μ (W 0 w - μ) =
    fderiv ℝ h θ (g (X 0 w) - θ) 0 / Real.sqrt V at hDeriv
  have hL2 : MemLp (fun w => g (X 0 w)) 2 P := hL8.mono_exponent (by norm_num)
  have hBase : (∫ w, (fderiv ℝ h θ (g (X 0 w) - θ) 0)^2 ∂P) = V :=
    edgeworth_scalar_jacobian_variance hL2 (fderiv ℝ h θ)
  have hUnit : (∫ w, (fderiv ℝ F μ (W 0 w - μ))^2 ∂P) = 1 := by
    simp_rw [hDeriv,div_pow,Real.sq_sqrt hV.le,div_eq_mul_inv]
    rw [integral_mul_const,hBase,mul_inv_cancel₀ hV.ne']
  obtain ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hExp⟩ :=
    edgeworth_smooth_sample_mean_two_terms_nonRedundant hWI hWId hW₄ hCramer hF hFzero hUnit
  let T := fun n : ℕ => fun w : Ω => Real.sqrt (n : ℝ) *
    F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w)
  have hs := studentization_divisor_edgeworth_transfer T p₁ p₂ hExp
  refine ⟨p₁,p₂ + C (1 / 2) * Polynomial.X,hD₁,hP₁,?_,?_,
    hs.congr' ?_ EventuallyEq.rfl⟩
  · refine (Polynomial.natDegree_add_le p₂ _).trans (max_le hD₂ ?_)
    rw [Polynomial.natDegree_C_mul_X _ (by norm_num)]
    decide
  · intro x
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,hP₂]
    ring
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    congr 1
    funext x
    have hp : P.real {w | T n w ≤ studentizationThresholdScale n * x} =
        P.real {w | Real.sqrt (n : ℝ) * (h (pluginSampleMean g X n w) 0 - h θ 0) /
          Real.sqrt (pluginAsympCov g h X n w 0 0) ≤ x} := by
      apply congrArg P.real
      ext w
      have hN : 1 < (n : ℝ) := by exact_mod_cast hn
      have ha : 0 < studentizationThresholdScale n :=
        inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)))
      change T n w ≤ studentizationThresholdScale n * x ↔
        Real.sqrt (n : ℝ) * (h (pluginSampleMean g X n w) 0 - h θ 0) /
          Real.sqrt (pluginAsympCov g h X n w 0 0) ≤ x
      rw [mul_comm (studentizationThresholdScale n) x, ← div_le_iff₀ ha]
      rw [show T n w / studentizationThresholdScale n =
        Real.sqrt (n : ℝ) * (h (pluginSampleMean g X n w) 0 - h θ 0) /
          Real.sqrt (pluginAsympCov g h X n w 0 0) from
            vechStudentizingMap_sample g X h θ hn w]
    rw [hp]

/-- PSE Theorem 9.12. The studentized statistic using covariance divisor $n-1$
has a uniform two-term Edgeworth expansion under the augmented Cramér condition. -/
theorem theorem_9_12
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL8 : MemLp (fun ω => g (X 0 ω)) 8 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)} (_hh_meas : Measurable h)
    (hh_C5 : ContDiffAt ℝ 5 h (P[fun ω => g (X 0 ω)]))
    (hVβ_pos : 0 < Hansen_PSE.Ch08.asympCov g (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P 0 0)
    (hCramer : MultivariateCramerCondition
      (P.map (fun ω => vechAugment (g (X 0 ω))))) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {ω |
              Real.sqrt (n : ℝ) *
                (h (Hansen_PSE.Ch08.pluginSampleMean g X n ω) 0 -
                  h (P[fun ω => g (X 0 ω)]) 0) /
                Real.sqrt (Hansen_PSE.Ch08.pluginAsympCov g h X n ω 0 0) ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) :=
  theorem_9_12_nonRedundant hindep hident hg_meas hL8 hh_C5 hVβ_pos
    (multivariateCramer_nonRedundant hCramer)

/-- PSE Theorem 9.12. The same uniform two-term `o(n⁻¹)` expansion of the studentized
statistic as `theorem_9_12`, without the measurability hypothesis on `h`. -/
theorem theorem_9_12_core
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL8 : MemLp (fun ω => g (X 0 ω)) 8 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)}
    (hh_C5 : ContDiffAt ℝ 5 h (P[fun ω => g (X 0 ω)]))
    (hVβ_pos : 0 < Hansen_PSE.Ch08.asympCov g (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P 0 0)
    (hCramer : MultivariateCramerCondition
      (P.map (fun ω => vechAugment (g (X 0 ω))))) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {ω |
              Real.sqrt (n : ℝ) *
                (h (Hansen_PSE.Ch08.pluginSampleMean g X n ω) 0 -
                  h (P[fun ω => g (X 0 ω)]) 0) /
                Real.sqrt (Hansen_PSE.Ch08.pluginAsympCov g h X n ω 0 0) ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) :=
  theorem_9_12_nonRedundant hindep hident hg_meas hL8 hh_C5 hVβ_pos
    (multivariateCramer_nonRedundant hCramer)

end Hansen_PSE.Ch09