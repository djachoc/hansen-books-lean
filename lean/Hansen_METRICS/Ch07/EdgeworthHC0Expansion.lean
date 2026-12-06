import Hansen_METRICS.Ch07.EdgeworthSmoothHC0
import Hansen_METRICS.Ch07.EdgeworthWhitenAndAlign
import Hansen_METRICS.Ch07.EdgeworthSmoothFunctionExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Real Polynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace Asymptotics Classical ContDiff

namespace Hansen_METRICS.Ch07

open Hansen_PSE.Common

/-- ECON Theorem 7.15.
Uniform two-term `o(n⁻¹)` Edgeworth expansion for the studentized `HC0` least-squares `t`-statistic
`T(θ) = tStatistic .hc0 Y X r θ n w` (`θ = r(β) 0`), under `Assumption7_2 P Y X`, `C⁵` smoothness
of `r` on an open neighborhood `U` of `β`, `Assumption7_3 r β`, positive definite score covariance
`Ω > 0`, finite `16`th moments `MemLp e 16 P` and `MemLp X 16 P`, and Cramér's condition on the
non-redundant degree-`≤ 4` moment vector `ḡ(e, X)`. -/
theorem theorem_7_15 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    (hβ_mem : projCoef P (Y 0) (X 0) ∈ U)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} (_hr_meas : Measurable r)
    (hr_C5 : ContDiffOn ℝ 5 r U)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hΩ_pos : (scoreCov P (Y 0) (X 0)).PosDef)
    (he16 : MemLp (obsError P Y X 0) 16 P)
    (hX16 : MemLp (X 0) 16 P)
    (hCramer : NonRedundantCramerCondition P
      (fun w => olsRawMoments (obsError P Y X 0 w) (X 0 w))) :
    let θ := r (projCoef P (Y 0) (X 0)) 0
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {w | tStatistic .hc0 Y X r θ n w ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  intro θ
  let β := projCoef P (Y 0) (X 0)
  let W := fun i w => olsRawMoments (obsError P Y X i w) (X i w)
  let m := ∫ w, W 0 w ∂P
  let F := hc0SmoothMomentFunction β r
  have hW : MemLp (W 0) 4 P := olsRawMoments_memLp_four he16 hX16
  obtain ⟨hWI,hWId⟩ := hc0_raw_moments_iid h2
  obtain ⟨hF₀,hF⟩ := hc0_smooth_moment_contDiffAt_population h2 hU_open hβ_mem
    hr_C5 h3 hΩ_pos he16 hX16
  have hr₂ : ContDiffAt ℝ 2 r β :=
    ((hr_C5 _ hβ_mem).contDiffAt (hU_open.mem_nhds hβ_mem)).of_le (by norm_num)
  have hUnit := hc0_smooth_moment_population_gradient_unit_second h2 hr₂ h3 hΩ_pos he16 hX16
  obtain ⟨d,Z,G,hZm,hZI,hZId,hZ₄,hMean,hCov,hC,hG,hG₀,hGL,hRead⟩ :=
    edgeworth_whiten_and_align_raw_smooth_sample (W := W) hW hWI hWId hCramer F hF hF₀ hUnit
  obtain ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hExpansion⟩ :=
    edgeworth_iid_smooth_function_two_terms hZm hZI hZId hZ₄ hMean hCov hC hG hG₀ hGL
  refine ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hExpansion.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 1
  funext x
  have hProb :
      P.real {w | Real.sqrt (n : ℝ) * G ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i w) ≤ x} =
        P.real {w | tStatistic .hc0 Y X r θ n w ≤ x} := by
    apply measureReal_congr
    filter_upwards [hRead n hn] with w hω
    rw [hω, show tStatistic .hc0 Y X r θ n w =
      Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) from
      hc0_tStatistic_eq_smooth_moment P Y X r n w]
  rw [hProb]

/-- ECON Theorem 7.15.
`theorem_7_15` without the unused measurability hypothesis on `r`: the uniform two-term
`o(n⁻¹)` Edgeworth expansion for the studentized `HC0` least-squares `t`-statistic holds for any
`r` that is `C⁵` on an open neighborhood of `β` (no global measurability of `r` is needed). -/
theorem theorem_7_15_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    (hβ_mem : projCoef P (Y 0) (X 0) ∈ U)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    (hr_C5 : ContDiffOn ℝ 5 r U)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hΩ_pos : (scoreCov P (Y 0) (X 0)).PosDef)
    (he16 : MemLp (obsError P Y X 0) 16 P)
    (hX16 : MemLp (X 0) 16 P)
    (hCramer : NonRedundantCramerCondition P
      (fun w => olsRawMoments (obsError P Y X 0 w) (X 0 w))) :
    let θ := r (projCoef P (Y 0) (X 0)) 0
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x : ℝ, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x : ℝ, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {w | tStatistic .hc0 Y X r θ n w ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  intro θ
  let β := projCoef P (Y 0) (X 0)
  let W := fun i w => olsRawMoments (obsError P Y X i w) (X i w)
  let F := hc0SmoothMomentFunction β r
  have hW : MemLp (W 0) 4 P := olsRawMoments_memLp_four he16 hX16
  obtain ⟨hWI,hWId⟩ := hc0_raw_moments_iid h2
  obtain ⟨hF₀,hF⟩ := hc0_smooth_moment_contDiffAt_population h2 hU_open hβ_mem
    hr_C5 h3 hΩ_pos he16 hX16
  have hr₂ : ContDiffAt ℝ 2 r β :=
    ((hr_C5 _ hβ_mem).contDiffAt (hU_open.mem_nhds hβ_mem)).of_le (by norm_num)
  have hUnit := hc0_smooth_moment_population_gradient_unit_second h2 hr₂ h3 hΩ_pos he16 hX16
  obtain ⟨d,Z,G,hZm,hZI,hZId,hZ₄,hMean,hCov,hC,hG,hG₀,hGL,hRead⟩ :=
    edgeworth_whiten_and_align_raw_smooth_sample (W := W) hW hWI hWId hCramer F hF hF₀ hUnit
  obtain ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hExpansion⟩ :=
    edgeworth_iid_smooth_function_two_terms hZm hZI hZId hZ₄ hMean hCov hC hG hG₀ hGL
  refine ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hExpansion.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 1
  funext x
  have hProb :
      P.real {w | Real.sqrt (n : ℝ) * G ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i w) ≤ x} =
        P.real {w | tStatistic .hc0 Y X r θ n w ≤ x} := by
    apply measureReal_congr
    filter_upwards [hRead n hn] with w hω
    rw [hω, show tStatistic .hc0 Y X r θ n w =
      Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i w) from
      hc0_tStatistic_eq_smooth_moment P Y X r n w]
  rw [hProb]

end Hansen_METRICS.Ch07
