import Hansen_METRICS.Ch23.ThresholdLocalProfileMarks
import Hansen_METRICS.Ch23.ThresholdLocalProfileBounds
import Hansen_METRICS.Ch23.ThresholdProfileScoreReadout
import Hansen_METRICS.Ch23.ThresholdCompactSupremum
import Hansen_METRICS.Ch23.ThresholdCompactProfile
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics
open AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The local finite profile improvement equals negative marked drift
and score plus the change in the least-squares projection gain. -/
theorem threshold_profiled_local_improvement_identity {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k₁ k₂ : ℕ} (hn : 0 < n)
    (x : ℕ → Ω) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ) (y : ℕ → ℝ)
    (hq : Measurable q) (c : E[k₂]) (a : E[k₁]) (γ : ℝ) {h δ : ℝ} (hh : 0 < h)
    (hScale : δ * Real.sqrt ((n : ℝ)*h) = 1) {lo t : ℝ} (hlo : lo ≤ 0) (ht : lo ≤ t)
    (hy : ∀ i, y i = thresholdFit a (δ • c) (x₁ (x i)) (x₂ (x i)) (q (x i)) γ + e (x i))
    (hG₀ : ((thresholdDesign (n := n) (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) γ)ᵀ *
      thresholdDesign (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) γ).PosDef)
    (hG : ((thresholdDesign (n := n) (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) (γ+h*t))ᵀ *
      thresholdDesign (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) (γ+h*t)).PosDef) :
    let d := fun ω => inner ℝ c (x₂ ω)
    let z := fun ω => d ω * e ω
    let E := fun i : Fin n => e (x i)
    let sig (u : ℝ) := ((n : ℝ)*h)⁻¹ * ∑ i : Fin n,
      (thresholdLocalBin q γ h lo u).indicator (fun ω => (d ω)^2) (x i)
    let V (u : ℝ) := empiricalProcess P n (fun i : Fin n => x i) (thresholdLocalScore q z γ h lo u)
    let X := thresholdDesign (n := n) (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) (γ+h*t)
    let X₀ := thresholdDesign (n := n) (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) γ
    let r := thresholdMismatch (n := n) (x₂ ∘ x) (q ∘ x) γ (γ+h*t) c δ
    Integrable z P → (P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0) →
    (n : ℝ) * (profiledThresholdLoss n (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) y γ -
      profiledThresholdLoss n (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) y (γ+h*t)) =
    -|sig t - sig 0| - 2*(V t - V 0) +
      (thresholdProjectionGain X (E+r) - thresholdProjectionGain X₀ E) := by
  dsimp only
  intro hz hzero
  let ds (ω : Ω) := inner ℝ c (x₂ ω)
  let z (ω : Ω) := ds ω * e ω
  let E (i : Fin n) := e (x i)
  let Q (i : Fin n) := q (x i)
  let D (i : Fin n) := ds (x i)
  let G (u : ℝ) := ∑ i : Fin n, (thresholdLocalBin q γ h lo u).indicator (fun ω => (ds ω)^2) (x i)
  let S (u : ℝ) := ∑ i : Fin n, (thresholdLocalBin q γ h lo u).indicator z (x i)
  let V (u : ℝ) := empiricalProcess P n (fun i : Fin n => x i) (thresholdLocalScore q z γ h lo u)
  let X := thresholdDesign (n := n) (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) (γ+h*t)
  let X₀ := thresholdDesign (n := n) (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) γ
  let r := thresholdMismatch (n := n) (x₂ ∘ x) (q ∘ x) γ (γ+h*t) c δ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr (mul_pos hn' hh)
  have hδ : δ = (Real.sqrt ((n : ℝ)*h))⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hs.ne').2 hScale
  have hδ₂ : δ^2 = ((n : ℝ)*h)⁻¹ := by
    rw [hδ,inv_pow,Real.sq_sqrt (mul_pos hn' hh).le]
  have hMark := threshold_local_profile_mark_decomposition Q D E (γ := γ) hh hlo ht δ
  have hTerm (u : ℝ) : (∑ i, (thresholdLocalBin Q γ h lo u).indicator (fun i => (D i)^2) i) = G u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ thresholdLocalBin q γ h lo u
    · have hi' : i ∈ thresholdLocalBin Q γ h lo u := hi
      simp only [indicator_of_mem hi, indicator_of_mem hi']
      rfl
    · have hi' : i ∉ thresholdLocalBin Q γ h lo u := hi
      simp only [indicator_of_notMem hi, indicator_of_notMem hi']
  have hScoreTerm (u : ℝ) :
      (∑ i, (thresholdLocalBin Q γ h lo u).indicator (fun i => E i * D i) i) = S u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ thresholdLocalBin q γ h lo u
    · have hi' : i ∈ thresholdLocalBin Q γ h lo u := hi
      simp only [indicator_of_mem hi, indicator_of_mem hi']
      exact mul_comm _ _
    · have hi' : i ∉ thresholdLocalBin Q γ h lo u := hi
      simp only [indicator_of_notMem hi, indicator_of_notMem hi']
  have hV (u : ℝ) : V u = δ * S u := by
    have hRead := threshold_profile_score_readout hq hz hzero γ hh lo u n (fun i : Fin n => x i)
    change V u = (Real.sqrt ((n : ℝ)*h))⁻¹ * S u at hRead
    simpa only [hδ] using hRead
  have hSquare : r ⬝ᵥ r =
      |((n : ℝ)*h)⁻¹ * G t - ((n : ℝ)*h)⁻¹ * G 0| := by
    rw [dotProduct]
    simp_rw [← pow_two]
    have hb := hMark.1
    change (∑ i, (r i)^2) = δ^2 * |(∑ i,
      (thresholdLocalBin Q γ h lo t).indicator (fun i => (D i)^2) i) -
      ∑ i, (thresholdLocalBin Q γ h lo 0).indicator (fun i => (D i)^2) i| at hb
    rw [hTerm, hTerm, hδ₂] at hb
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_pos hn' hh).le)]
    exact hb
  have hProd : E ⬝ᵥ r = V t - V 0 := by
    rw [dotProduct, hV, hV, ← mul_sub]
    have hz := hMark.2
    change (∑ i, E i * r i) = δ * ((∑ i,
      (thresholdLocalBin Q γ h lo t).indicator (fun i => E i*D i) i) -
      ∑ i, (thresholdLocalBin Q γ h lo 0).indicator (fun i => E i*D i) i) at hz
    rw [hScoreTerm,hScoreTerm] at hz
    exact hz
  have hFit := profiledThresholdLoss_difference hn (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) y (e ∘ x)
    γ (γ+h*t) a c δ hy hG₀ hG
  change (n : ℝ)*(profiledThresholdLoss n (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) y (γ+h*t) -
    profiledThresholdLoss n (x₁ ∘ x) (x₂ ∘ x) (q ∘ x) y γ) =
      r ⬝ᵥ r + 2*(E ⬝ᵥ r) - thresholdProjectionGain X (E+r) + thresholdProjectionGain X₀ E at hFit
  change _ = -|((n : ℝ)*h)⁻¹ * G t - ((n : ℝ)*h)⁻¹ * G 0| -
    2*(V t-V 0) + (thresholdProjectionGain X (E+r) - thresholdProjectionGain X₀ E)
  rw [hSquare,hProd] at hFit
  linear_combination -hFit

end Hansen_METRICS.Ch23
