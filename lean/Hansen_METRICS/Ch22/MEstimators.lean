import Hansen_PSE.Common.UniformLLN
import StatLean.AsymptoticStatistics.Consistency.UniformConsistency
import StatLean.AsymptoticStatistics.EmpiricalProcess.ZEstimatorNormality
import StatLean.AsymptoticStatistics.EmpiricalProcess.OuterPeeling
import StatLean.AsymptoticStatistics.EmpiricalProcess.UniformEntropyLimitAssembly
import Hansen_PSE.Ch18.EntropyAndAndrewsClasses
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix

namespace Hansen_METRICS.Ch22

/-- ECON Theorem 22.2. Empirical criterion, with the usual empirical average for positive
sample sizes. -/
def sampleCriterion {Ω Z E : Type*} (X : ℕ → Ω → Z) (ρ : Z → E → ℝ)
    (n : ℕ) (ω : Ω) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ρ (X i ω) θ

/-- ECON Theorem 22.2. Population criterion formed by integrating the observation loss. -/
def populationCriterion {Z E : Type*} [MeasurableSpace Z] (P : Measure Z)
    (ρ : Z → E → ℝ) (θ : E) : ℝ :=
  ∫ z, ρ z θ ∂P

/-- ECON Theorem 22.1. Measurable-envelope uniform convergence and a well-separated
population minimum imply consistency of an empirical near-minimizer. -/
theorem theorem_22_1 {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    {μ : Measure Ω} {Θ : Set E} {θ₀ : E} (h₀ : θ₀ ∈ Θ)
    {S : E → ℝ} {Sₙ : ℕ → Ω → E → ℝ} {θhat : ℕ → Ω → E}
    {U R : ℕ → Ω → ℝ}
    (hU : ∀ n, ∀ᵐ ω ∂μ, ∀ θ ∈ Θ, |Sₙ n ω θ - S θ| ≤ U n ω)
    (hUn : TendstoInMeasure μ U atTop (fun _ => 0))
    (hsep : ∀ ε > 0, ∃ η > 0, ∀ θ ∈ Θ, ε ≤ dist θ θ₀ → S θ₀ + η ≤ S θ)
    (hmem : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ)
    (hnear : ∀ n, ∀ᵐ ω ∂μ, Sₙ n ω (θhat n ω) ≤ Sₙ n ω θ₀ + R n ω)
    (hRn : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ θhat atTop (fun _ => θ₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨η, hη, hsepη⟩ := hsep ε hε
  have hconv : TendstoInMeasure μ (fun n ω => 2 * U n ω + R n ω) atTop
      (fun _ => (0 : ℝ)) := by
    simpa using AsymptoticStatistics.tendstoInMeasure_add
      (AsymptoticStatistics.tendstoInMeasure_const_mul (2 : ℝ) hUn) hRn
  have hdom (n : ℕ) :
      {ω | ε ≤ dist (θhat n ω) θ₀} ≤ᵐ[μ] {ω | η ≤ ‖2 * U n ω + R n ω - 0‖} := by
    filter_upwards [hU n, hmem n, hnear n] with ω hωU hωmem hωnear
    intro hω
    have hgap := hsepη (θhat n ω) hωmem hω
    have hpop := (abs_le.mp (hωU θ₀ h₀)).2
    have hhat := (abs_le.mp (hωU (θhat n ω) hωmem)).1
    change η ≤ ‖2 * U n ω + R n ω - 0‖
    rw [sub_zero, Real.norm_eq_abs]
    exact (show η ≤ 2 * U n ω + R n ω by linarith).trans (le_abs_self _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_norm.mp hconv η hη) (.of_forall fun _ => zero_le)
    (.of_forall fun n => measure_mono_ae (hdom n))

/-- ECON Theorem 22.2. Uniform strong law for compact parameter sets with an integrable
envelope and almost-sure sample-path continuity. The supremum is a.e. measurable, converges
almost surely and in probability, and dominates every pointwise deviation almost surely. -/
theorem theorem_22_2 {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z)
    {X : ℕ → Ω → Z} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    {Θ : Set E} (hΘ : IsCompact Θ) (ρ : Z → E → ℝ)
    (hρ : ∀ θ ∈ Θ, Measurable (fun z => ρ z θ))
    (hcont : ∀ᵐ z ∂P, ContinuousOn (ρ z) Θ)
    {G : Z → ℝ} (hG : Integrable G P)
    (hbound : ∀ᵐ z ∂P, ∀ θ ∈ Θ, |ρ z θ| ≤ G z) :
    let D := fun n ω =>
      ⨆ θ : Θ, |sampleCriterion X ρ n ω θ - populationCriterion P ρ θ|
    (∀ n, AEStronglyMeasurable (D n) μ) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 0)) ∧
    TendstoInMeasure μ D atTop (fun _ => (0 : ℝ)) ∧
    ∀ n, ∀ᵐ ω ∂μ, ∀ θ ∈ Θ,
      |sampleCriterion X ρ n ω θ - populationCriterion P ρ θ| ≤ D n ω := by
  have hX := (hident 0).aemeasurable_fst
  have hGmap : Integrable G (μ.map (X 0)) := hlaw.symm ▸ hG
  have hG₀ : Integrable (fun ω => G (X 0 ω)) μ :=
    (integrable_map_measure hGmap.aestronglyMeasurable hX).mp hGmap
  have hcomp θ (hθ : θ ∈ Θ) :
      (∫ ω, ρ (X 0 ω) θ ∂μ) = populationCriterion P ρ θ := by
    unfold populationCriterion
    rw [← hlaw, integral_map hX (hρ θ hθ).aestronglyMeasurable]
  have hct := Hansen_PSE.Common.ae_forall_iid_of_ae_map hident (hlaw.symm ▸ hcont)
  have hScont : ContinuousOn (populationCriterion P ρ) Θ := by
    refine continuousOn_of_dominated (fun θ hθ => (hρ θ hθ).aestronglyMeasurable) ?_ hG hcont
    intro θ hθ
    exact hbound.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz θ hθ
  obtain ⟨hm, ha, hp⟩ := Hansen_PSE.Common.uniform_lln_compact hindep hident hΘ hρ hG₀
    (by simpa only [Real.norm_eq_abs, hlaw] using
      (show ∀ᵐ z ∂P, ∀ θ ∈ Θ, ‖ρ z θ‖ ≤ G z by simpa only [Real.norm_eq_abs] using hbound))
    (hlaw.symm ▸ hcont)
  have heq : (fun (n : ℕ) (ω : Ω) => ⨆ θ : Θ,
      ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ρ (X i ω) θ -
        ∫ ω', ρ (X 0 ω') θ ∂μ‖) =
      (fun n ω => ⨆ θ : Θ, |sampleCriterion X ρ n ω θ - populationCriterion P ρ θ|) := by
    funext n ω
    apply congrArg iSup
    funext θ
    rw [Real.norm_eq_abs, hcomp θ θ.2, sampleCriterion]
  change (∀ n, AEStronglyMeasurable ((fun (n : ℕ) (ω : Ω) => ⨆ θ : Θ,
    ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ρ (X i ω) θ -
      ∫ ω', ρ (X 0 ω') θ ∂μ‖) n) μ) at hm
  change (∀ᵐ ω ∂μ, Tendsto (fun n => (fun (n : ℕ) (ω : Ω) => ⨆ θ : Θ,
    ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ρ (X i ω) θ -
      ∫ ω', ρ (X 0 ω') θ ∂μ‖) n ω) atTop (𝓝 0)) at ha
  rw [heq] at hm ha hp
  dsimp only
  refine ⟨hm, ha, hp, ?_⟩
  intro n
  filter_upwards [hct] with ω hω
  intro θ hθ
  let f := fun a : Θ => |sampleCriterion X ρ n ω a - populationCriterion P ρ a|
  change f ⟨θ, hθ⟩ ≤ iSup f
  apply le_ciSup _ (⟨θ, hθ⟩ : Θ)
  have hsample : ContinuousOn (sampleCriterion X ρ n ω) Θ := by
    unfold sampleCriterion
    exact (continuousOn_const (c := (n : ℝ)⁻¹)).smul
      (continuousOn_finsetSum _ fun i _ => hω i)
  exact (hΘ.image_of_continuousOn ((hsample.sub hScont).abs)).bddAbove.mono fun r hr => by
      rcases hr with ⟨a, rfl⟩
      exact ⟨a, a.2, rfl⟩

/-- ECON Theorem 22.3. Compactness, an integrable envelope and sample-path continuity
yield consistency of empirical near-minimizers when the population minimum is unique. -/
theorem theorem_22_3 {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MetricSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z)
    {X : ℕ → Ω → Z} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    {Θ : Set E} (hΘ : IsCompact Θ) (ρ : Z → E → ℝ)
    (hρ : ∀ θ ∈ Θ, Measurable (fun z => ρ z θ))
    (hcont : ∀ᵐ z ∂P, ContinuousOn (ρ z) Θ)
    {G : Z → ℝ} (hG : Integrable G P)
    (hbound : ∀ᵐ z ∂P, ∀ θ ∈ Θ, |ρ z θ| ≤ G z)
    {θ₀ : E} (h₀ : θ₀ ∈ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → populationCriterion P ρ θ₀ < populationCriterion P ρ θ)
    {θhat : ℕ → Ω → E} (hmem : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ)
    {R : ℕ → Ω → ℝ}
    (hnear : ∀ n, ∀ᵐ ω ∂μ,
      sampleCriterion X ρ n ω (θhat n ω) ≤ sampleCriterion X ρ n ω θ₀ + R n ω)
    (hRn : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ θhat atTop (fun _ => θ₀) := by
  obtain ⟨_, _, hUn, hU⟩ := theorem_22_2 μ P hindep hident hlaw hΘ ρ hρ hcont hG hbound
  apply theorem_22_1 h₀ hU hUn _ hmem hnear hRn
  have hScont : ContinuousOn (populationCriterion P ρ) Θ := by
    refine continuousOn_of_dominated (fun θ hθ => (hρ θ hθ).aestronglyMeasurable) ?_ hG hcont
    intro θ hθ
    exact hbound.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz θ hθ
  have hsep := Hansen_PSE.Common.well_separated_of_unique_zero_compact hΘ
    (hScont.sub (continuousOn_const (c := populationCriterion P ρ θ₀))) h₀ (sub_self _)
    (fun θ hθ heq => by
      change populationCriterion P ρ θ - populationCriterion P ρ θ₀ = 0 at heq
      by_contra hne
      linarith [huniq θ hθ hne])
  intro ε hε
  obtain ⟨η, hη, hgap⟩ := hsep ε hε
  refine ⟨η, hη, fun θ hθ hdist => ?_⟩
  have hgapθ := hgap θ hθ hdist
  change η ≤ ‖populationCriterion P ρ θ - populationCriterion P ρ θ₀‖ at hgapθ
  rw [Real.norm_eq_abs, abs_of_nonneg] at hgapθ
  · linarith
  · by_cases heq : θ = θ₀
    · simp [heq]
    · exact sub_nonneg.mpr (huniq θ hθ heq).le

end Hansen_METRICS.Ch22

namespace Hansen_METRICS.Ch22

open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open AsymptoticStatistics.EmpiricalProcess.UniformEntropyStructural
open InnerProductSpace

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Theorem 22.4. The scalar score indexed by the Euclidean coordinate. -/
def coordinateScore {Z : Type*} {k : ℕ} (ψ : E[k] → Z → E[k])
    (θ : E[k]) (j : Fin k) (z : Z) : ℝ := ψ θ z j

private theorem coordinateScore_vec {Z : Type*} {k : ℕ} (ψ : E[k] → Z → E[k]) (θ : E[k]) :
    psiVec (coordinateScore ψ) θ = ψ θ := by
  funext z
  rfl

private theorem coordinate_bound {k : ℕ} (v : E[k]) (j : Fin k) : |v j| ≤ ‖v‖ :=
  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v j)

private theorem coordinate_measurable {k : ℕ} (j : Fin k) :
    Measurable (fun v : E[k] => v j) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k => ℝ) j).continuous.measurable

private theorem integral_coordinateScore {Z : Type*} [MeasurableSpace Z] {k : ℕ}
    {P : Measure Z} {ψ : E[k] → Z → E[k]} {θ : E[k]} (hθ : Integrable (ψ θ) P) (j : Fin k) :
    (∫ z, coordinateScore ψ θ j z ∂P) = (∫ z, ψ θ z ∂P) j :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k => ℝ) j).integral_comp_comm hθ

private theorem score_frechet_bound {Z : Type*} [MeasurableSpace Z] {k : ℕ}
    {P : Measure Z} {ψ : E[k] → Z → E[k]} {θ₀ : E[k]} {r : ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ} (hr : 0 < r)
    (hI : ∀ θ ∈ Metric.ball θ₀ r, Integrable (ψ θ) P)
    (hQ : HasFDerivAt (fun θ => ∫ z, ψ θ z ∂P) (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ θ : E[k], 0 < ‖θ - θ₀‖ → ‖θ - θ₀‖ < δ →
      (⨆ j, ENNReal.ofReal |∫ z, coordinateScore ψ θ j z ∂P -
          ∫ z, coordinateScore ψ θ₀ j z ∂P - Vlin Q (θ - θ₀) j|) ≤
        ENNReal.ofReal (ε * ‖θ - θ₀‖) := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hasFDerivAt_iff_isLittleO.mp hQ).bound hε)
  refine ⟨min r δ, lt_min hr hδ, fun θ _ hθ => iSup_le fun j => ?_⟩
  have hθr : θ ∈ Metric.ball θ₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hθ.trans_le (min_le_left _ _)
  have hθδ : θ ∈ Metric.ball θ₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hθ.trans_le (min_le_right _ _)
  rw [integral_coordinateScore (hI θ hθr), integral_coordinateScore
    (hI θ₀ (Metric.mem_ball_self hr))]
  apply ENNReal.ofReal_le_ofReal
  exact (coordinate_bound _ j).trans (hbound θ hθδ)

private theorem outer_prob_coordinates_small {Ξ H : Type*} [MeasurableSpace Ξ]
    [Fintype H] {μ : Measure Ξ} {g : ℕ → Ξ → H → ℝ}
    (hg : ∀ h : H, TendstoZeroInOuterProbSup μ (fun n ξ (_ : Unit) => g n ξ h)) :
    TendstoZeroInOuterProbSup μ g := by
  classical
  intro ε hε
  have hlim : Tendsto (fun n => ∑ h : H, μ.outerMeasureStar {ξ | ε < |g n ξ h|})
      atTop (𝓝 0) := by
    have hsingle (h : H) : Tendsto (fun n => μ.outerMeasureStar {ξ | ε < |g n ξ h|})
        atTop (𝓝 0) := by simpa using hg h ε hε
    simpa using tendsto_finsetSum Finset.univ (fun h _ => hsingle h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le)
  refine .of_forall fun n => ?_
  simpa only [Set.ofPred_exists, Finset.mem_univ, Set.iUnion_true] using
    outerMeasureStar_finset_iUnion_le μ (Finset.univ : Finset H) (fun h => {ξ | ε < |g n ξ h|})

set_option maxHeartbeats 800000 in
private theorem score_increment_small {Z : Type*} {Ξ : Type} [MeasurableSpace Z] [MeasurableSpace Ξ]
    {k : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Z) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (ψ : E[k] → Fin k → Z → ℝ) (θ₀ : E[k]) (r : ℝ) (hr : 0 < r)
    (F : Fin k → Set (Z → ℝ)) (hF : ∀ j, IsAsymptoticallyEquicontinuous (F j) P)
    (hmem : ∀ t, ‖t - θ₀‖ < r → ∀ j, ψ t j ∈ F j)
    (hCont : ∀ ε > 0, ∃ δ > 0, ∀ t, ‖t - θ₀‖ < δ →
      (⨆ j, ENNReal.ofReal (distL2 P (ψ t j) (ψ θ₀ j))) ≤ ENNReal.ofReal ε)
    (θhat : ∀ n, (Fin n → Z) → E[k])
    (hcons : ∀ ε > 0, Tendsto (fun n =>
      μ {ξ | ε < ‖θhat n (fun i : Fin n => X i ξ) - θ₀‖}) atTop (𝓝 0)) :
    TendstoZeroInOuterProbSup μ (fun n ξ j =>
      empiricalProcess P n (fun i : Fin n => X i ξ) (ψ (θhat n (fun i : Fin n => X i ξ)) j) -
        empiricalProcess P n (fun i : Fin n => X i ξ) (ψ θ₀ j)) := by
  have hBad : Tendsto (fun n => μ {ξ | r ≤ ‖θhat n (fun i : Fin n => X i ξ) - θ₀‖})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hcons (r / 2) (half_pos hr)) (.of_forall fun _ => zero_le) (.of_forall fun _ => ?_)
    exact measure_mono fun _ h => (half_lt_self hr).trans_le h
  have hSup := sup_distL2_tendsto_zero_of_unif_L2_cont P ψ θ₀ hCont μ θhat X hcons
  have hTail := modifiedRandomFunction_tail P ψ θ₀ r θhat μ X hSup hBad
  let f := modifiedRandomFunction ψ θ₀ r θhat X
  have h0 : ∀ j, ψ θ₀ j ∈ F j := hmem θ₀ (by simpa using hr)
  have hf : ∀ n ξ j, f n ξ j ∈ F j := by
    intro n ξ j
    unfold f modifiedRandomFunction
    split
    · rename_i h
      exact hmem _ h j
    · exact h0 j
  have hSmall : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      empiricalProcess P n (fun i : Fin n => X i ξ) (f n ξ j) -
        empiricalProcess P n (fun i : Fin n => X i ξ) (ψ θ₀ j)) := by
    apply outer_prob_coordinates_small
    intro j
    apply uniform_donsker_random_function_consistency (F j) P (hF j) μ X hX hindep hident hlaw
      (fun n ξ (_ : Unit) => f n ξ j) (fun n ξ _ => hf n ξ j)
      (fun _ => ψ θ₀ j) (fun _ => h0 j)
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hTail ε hε) (.of_forall fun _ => zero_le) (.of_forall fun n => ?_)
    exact outerMeasureStar_mono μ fun _ ⟨_, hx⟩ => ⟨j, hx⟩
  refine tendstoZeroInOuterProbSup_of_eq_off_vanishing hSmall hBad ?_
  intro n ξ hb j
  simp only [Set.mem_ofPred_eq, not_le] at hb
  have heq : f n ξ j = ψ (θhat n (fun i : Fin n => X i ξ)) j :=
    modifiedRandomFunction_eq_on_good ψ θ₀ r θhat X n ξ j hb
  exact congrArg (fun g => empiricalProcess P n (fun i : Fin n => X i ξ) g -
    empiricalProcess P n (fun i : Fin n => X i ξ) (ψ θ₀ j)) heq.symm

set_option maxHeartbeats 800000 in
private theorem score_normality_of_small_increments {Z : Type*} {Ξ : Type}
    [MeasurableSpace Z] [MeasurableSpace Ξ] {k : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Z) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (ψ : E[k] → Fin k → Z → ℝ) (θ₀ : E[k])
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (hψ₀m : ∀ j, Measurable (ψ θ₀ j)) (hzero : ∀ j, ∫ z, ψ θ₀ j z ∂P = 0)
    (hψL2 : MemLp (psiVec ψ θ₀) 2 P)
    (hDeriv : ∀ ε > 0, ∃ δ > 0, ∀ t : E[k], 0 < ‖t - θ₀‖ → ‖t - θ₀‖ < δ →
      (⨆ j, ENNReal.ofReal |∫ z, ψ t j z ∂P - ∫ z, ψ θ₀ j z ∂P - Vlin Q (t - θ₀) j|)
        ≤ ENNReal.ofReal (ε * ‖t - θ₀‖))
    (θhat : ∀ n, (Fin n → Z) → E[k])
    (hθhat : ∀ n, Measurable (fun ξ : Ξ => θhat n (fun i : Fin n => X i ξ)))
    (hcons : ∀ ε > 0, Tendsto (fun n =>
      μ {ξ | ε < ‖θhat n (fun i : Fin n => X i ξ) - θ₀‖}) atTop (𝓝 0))
    (hR : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      empiricalProcess P n (fun i : Fin n => X i ξ) (ψ (θhat n (fun i : Fin n => X i ξ)) j) -
        empiricalProcess P n (fun i : Fin n => X i ξ) (ψ θ₀ j)))
    (hFOC : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg (ψ (θhat n (fun i : Fin n => X i ξ)) j) n
        (fun i : Fin n => X i ξ))) :
    WeakConverges (fun n => μ.map (fun ξ =>
      Real.sqrt n • (θhat n (fun i : Fin n => X i ξ) - θ₀)))
      (multivariateGaussian 0 (Q⁻¹ * psiCov P ψ θ₀ * Q⁻¹)) := by
  let x (n : ℕ) (ξ : Ξ) := fun i : Fin n => X i ξ
  let t (n : ℕ) (ξ : Ξ) := θhat n (x n ξ)
  let G (n : ℕ) (ξ : Ξ) (j : Fin k) := empiricalProcess P n (x n ξ) (ψ θ₀ j)
  let R (n : ℕ) (ξ : Ξ) (j : Fin k) := empiricalProcess P n (x n ξ) (ψ (t n ξ) j) - G n ξ j
  let A (n : ℕ) (ξ : Ξ) (j : Fin k) := Real.sqrt n * empiricalAvg (ψ (t n ξ) j) n (x n ξ)
  let L (n : ℕ) (ξ : Ξ) (j : Fin k) := Real.sqrt n * Vlin Q (t n ξ - θ₀) j
  let S (n : ℕ) (ξ : Ξ) (j : Fin k) :=
    Real.sqrt n * (∫ z, ψ (t n ξ) j z ∂P) - L n ξ j
  let a (n : ℕ) (ξ : Ξ) := Real.sqrt n * ‖t n ξ - θ₀‖
  have hidentity n ξ j : L n ξ j + G n ξ j = A n ξ j - R n ξ j - S n ξ j := by
    have h := master_identity P ψ θ₀ (Vlin Q) n (x n ξ) (t n ξ) j
    dsimp only [S, L, G, A, R]
    linarith [h]
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hGs := empiricalProcessVec_weakConverges P ψ θ₀ μ X hX hindep hident hlaw hψ₀m hψL2 hzero
  have hGm : ∀ n, Measurable (fun ξ : Ξ => empiricalProcessVec P ψ θ₀ n (x n ξ)) := by
    intro n
    apply (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    unfold x empiricalProcess empiricalAvg
    have hsum : Measurable (fun ξ : Ξ => ∑ i : Fin n, ψ θ₀ j (X i ξ)) :=
      Finset.measurable_sum Finset.univ (fun (i : Fin n) _ => (hψ₀m j).comp (hX i))
    exact measurable_const.mul ((measurable_const.mul hsum).sub measurable_const)
  have : IsProbabilityMeasure (multivariateGaussian (0 : E[k]) (psiCov P ψ θ₀)) :=
    isGaussian_multivariateGaussian.toIsProbabilityMeasure _
  have hbdd := isBoundedInProb_of_weakConverges (P := fun _ : ℕ => μ) hGm hGs
  have hG : IsBoundedInOuterProbSup μ G := by
    intro η hη
    obtain ⟨M, hM⟩ := hbdd η hη
    refine ⟨M, ?_⟩
    have hb n : μ.outerMeasureStar {ξ | ∃ j, M < |G n ξ j|} ≤ ENNReal.ofReal η := by
      have hsub : {ξ | ∃ j, M < |G n ξ j|} ⊆
          {ξ | M < ‖empiricalProcessVec P ψ θ₀ n (x n ξ)‖} := by
        rintro ξ ⟨j, hj⟩
        exact lt_of_lt_of_le hj (coordinate_bound (empiricalProcessVec P ψ θ₀ n (x n ξ)) j)
      refine (outerMeasureStar_mono μ hsub).trans ((outerMeasureStar_le_measure μ _).trans ?_)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hM n)
    calc
      _ ≤ limsup (fun _ : ℕ => ENNReal.ofReal η) atTop :=
        limsup_le_limsup (.of_forall hb) isCobounded_le_of_bot
          (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
      _ = _ := limsup_const _
  let W (n : ℕ) (ξ : Ξ) (j : Fin k) := (-G n ξ j + A n ξ j) + -R n ξ j
  have hW : IsBoundedInOuterProbSup μ W := OP_add_oP_sup (OP_add_oP_sup hG.neg hFOC) hR.neg
  have hLS n ξ j : L n ξ j = W n ξ j - S n ξ j := by
    dsimp only [W]
    linarith [hidentity n ξ j]
  have hsup n ξ :
      (⨆ j, ENNReal.ofReal |L n ξ j|) ≤
        (⨆ j, ENNReal.ofReal |W n ξ j|) + (⨆ j, ENNReal.ofReal |S n ξ j|) := by
    refine iSup_le fun j => ?_
    rw [hLS]
    calc
      _ ≤ ENNReal.ofReal (|W n ξ j| + |S n ξ j|) := ENNReal.ofReal_le_ofReal (abs_sub _ _)
      _ = ENNReal.ofReal |W n ξ j| + ENNReal.ofReal |S n ξ j| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := add_le_add (le_iSup (fun j => ENNReal.ofReal |W n ξ j|) j)
        (le_iSup (fun j => ENNReal.ofReal |S n ξ j|) j)
  obtain ⟨c, hc, hlow⟩ := matrix_bddbelow_of_isUnit_det Q hunit
  have hlow' n ξ : ENNReal.ofReal (c * a n ξ) ≤ ⨆ j, ENNReal.ofReal |L n ξ j| := by
    have h := hlow (Real.sqrt n • (t n ξ - θ₀))
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      map_smul, Pi.smul_apply, smul_eq_mul, a, L] using h
  have hS := frechet_remainder_sup_bound P ψ θ₀ (Vlin Q) hzero hDeriv μ θhat X hcons
  obtain ⟨_, hSsmall⟩ := rate_bootstrap_oP μ L W S a
    (fun n ξ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (t n ξ - θ₀)))
    c hc hlow' hsup hW hS
  have hLinSmall : TendstoZeroInOuterProbSup μ (fun n ξ j => L n ξ j + G n ξ j) := by
    have heq : (fun n ξ j => L n ξ j + G n ξ j) =
        (fun n ξ j => (A n ξ j + -R n ξ j) + -S n ξ j) :=
      funext fun n => funext fun ξ => funext fun j => by linarith [hidentity n ξ j]
    rw [heq]
    exact oP_sup_add (oP_sup_add hFOC hR.neg) hSsmall.neg
  -- The affine score has the same score at the population root and its empirical
  -- estimating equation is exactly the linear representation.
  let ψaff (v : E[k]) (j : Fin k) (z : Z) := ψ θ₀ j z + Vlin Q (v - θ₀) j
  have hAf0 : ψaff θ₀ = ψ θ₀ := by funext j z; simp [ψaff]
  have hAfvec : psiVec ψaff θ₀ = psiVec ψ θ₀ := by
    funext z
    apply (WithLp.equiv 2 (Fin k → ℝ)).injective
    funext j
    change ψaff θ₀ j z = ψ θ₀ j z
    rw [hAf0]
  have hψI j : Integrable (ψ θ₀ j) P := (hψL2.eval_piLp j).integrable (by norm_num)
  have hpopAff v j : (∫ z, ψaff v j z ∂P) = Vlin Q (v - θ₀) j := by
    unfold ψaff
    rw [integral_add (hψI j) (integrable_const _), hzero]
    simp
  have hAfsmall : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg (ψaff (t n ξ) j) n (x n ξ)) := by
    have heq : (fun (n : ℕ) ξ j => Real.sqrt n * empiricalAvg (ψaff (t n ξ) j) n (x n ξ)) =
        fun n ξ j => L n ξ j + G n ξ j := by
      funext n ξ j
      by_cases hn : n = 0
      · subst n
        simp [L, G, empiricalProcess]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      unfold L G empiricalProcess empiricalAvg ψaff
      rw [hzero, sub_zero, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rwa [heq]
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hLip : ∀ v : E[k], ‖v - θ₀‖ < 1 → ∀ t : E[k], ‖t - θ₀‖ < 1 →
      ∀ j z, |ψaff v j z - ψaff t j z| ≤ ‖D‖ * ‖v - t‖ := by
    intro v _ t _ j z
    have e : ψaff v j z - ψaff t j z = D (v - t) j := by
      change (ψ θ₀ j z + D (v - θ₀) j) - (ψ θ₀ j z + D (t - θ₀) j) = D (v - t) j
      have hd : D (v - θ₀) - D (t - θ₀) = D (v - t) := by rw [← map_sub]; congr 1; abel
      have hj := congrArg (fun w : E[k] => w j) hd
      change D (v - θ₀) j - D (t - θ₀) j = D (v - t) j at hj
      linarith
    rw [e]
    exact (coordinate_bound _ j).trans (D.le_opNorm _)
  have hAfjoint n j : Measurable (fun p : Ξ × Z => ψaff (t n p.1) j p.2) := by
    refine ((hψ₀m j).comp measurable_snd).add ?_
    exact (coordinate_measurable j).comp
      (D.continuous.measurable.comp (((hθhat n).comp measurable_fst).sub measurable_const))
  have hNormal := zEstimator_asymptotic_normality P ψaff θ₀ Q hunit 1 one_pos
    (fun _ => ‖D‖) (memLp_const _) measurable_const hLip
    (fun v j => (hψ₀m j).add_const _) (fun j => by simpa [hAf0] using hzero j)
    (fun ε _ => ⟨1, one_pos, fun v _ _ => iSup_le fun j => by
      simp only [hpopAff, sub_self, map_zero, Pi.zero_apply, sub_zero, abs_zero,
        ENNReal.ofReal_zero, zero_le]⟩)
    (hAfvec.symm ▸ hψL2) θhat μ X hX hindep hident hlaw
    hθhat hAfjoint hcons hAfsmall
  have hQs : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hAfCov : psiCov P ψaff θ₀ = psiCov P ψ θ₀ := by
    unfold psiCov
    congr 1
    funext i j
    simp only [hAf0]
  simpa only [hAfCov, Matrix.transpose_nonsing_inv, hQs] using hNormal

/-- ECON Theorem 22.6. The local class of scalar scores for one coordinate. -/
def scoreClass {Z : Type*} {k : ℕ} (ψ : E[k] → Z → E[k]) (θ₀ : E[k])
    (r : ℝ) (j : Fin k) : Set (Z → ℝ) :=
  Hansen_PSE.Ch18.paramFunctionClass (fun z θ => ψ θ z j) (Metric.ball θ₀ r)

private theorem distL2_of_vector_bound {Z : Type*} [MeasurableSpace Z] {k : ℕ}
    {P : Measure Z} {ψ : E[k] → Z → E[k]} {t θ₀ : E[k]}
    (hψm : ∀ v, Measurable (ψ v)) {E : Z → ℝ}
    (hb : ∀ z, ‖ψ t z - ψ θ₀ z‖ ≤ E z) {η : ℝ}
    (hη : eLpNorm E 2 P ≤ ENNReal.ofReal η) (j : Fin k) :
    ENNReal.ofReal (distL2 P (coordinateScore ψ t j) (coordinateScore ψ θ₀ j)) ≤
      ENNReal.ofReal η := by
  have hc (v : E[k]) : Measurable (coordinateScore ψ v j) :=
    (coordinate_measurable j).comp (hψm v)
  have hdiffm : AEStronglyMeasurable (coordinateScore ψ t j - coordinateScore ψ θ₀ j) P :=
    ((hc t).sub (hc θ₀)).aestronglyMeasurable
  rw [distL2_eq_eLpNorm hdiffm]
  have hnorm : eLpNorm (coordinateScore ψ t j - coordinateScore ψ θ₀ j) 2 P ≤ ENNReal.ofReal η := by
    apply le_trans (eLpNorm_mono_ae_real hdiffm ?_) hη
    exact .of_forall fun z => by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, Pi.sub_apply, coordinateScore] using
        (coordinate_bound (ψ t z - ψ θ₀ z) j).trans (hb z)
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnorm)]
  exact hnorm

private theorem normality_of_score_classes {Z : Type*} {Ξ : Type}
    [MeasurableSpace Z] [MeasurableSpace Ξ] {k : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Z) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (θ₀ : E[k]) (r : ℝ) (hr : 0 < r) (ψ : E[k] → Z → E[k])
    (hψm : ∀ v, Measurable (ψ v)) (hψL2 : MemLp (ψ θ₀) 2 P)
    (hI : ∀ v ∈ Metric.ball θ₀ r, Integrable (ψ v) P)
    (hzero : (∫ z, ψ θ₀ z ∂P) = 0)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (hDeriv : HasFDerivAt (fun v => ∫ z, ψ v z ∂P) (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀)
    (hF : ∀ j, IsAsymptoticallyEquicontinuous (scoreClass ψ θ₀ r j) P)
    (hCont : ∀ ε > 0, ∃ δ > 0, ∀ t, ‖t - θ₀‖ < δ →
      (⨆ j, ENNReal.ofReal (distL2 P (coordinateScore ψ t j) (coordinateScore ψ θ₀ j))) ≤
        ENNReal.ofReal ε)
    (θhat : ∀ n, (Fin n → Z) → E[k])
    (hθhat : ∀ n, Measurable (fun ξ : Ξ => θhat n (fun i : Fin n => X i ξ)))
    (hcons : TendstoInMeasure μ (fun n ξ => θhat n (fun i : Fin n => X i ξ))
      atTop (fun _ => θ₀))
    (hFOC : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg (coordinateScore ψ (θhat n (fun i : Fin n => X i ξ)) j) n
        (fun i : Fin n => X i ξ))) :
    WeakConverges (fun n => μ.map (fun ξ =>
      Real.sqrt n • (θhat n (fun i : Fin n => X i ξ) - θ₀)))
      (multivariateGaussian 0 (Q⁻¹ * psiCov P (coordinateScore ψ) θ₀ * Q⁻¹)) := by
  have hcons' ε (hε : 0 < ε) :
      Tendsto (fun n => μ {ξ | ε < ‖θhat n (fun i : Fin n => X i ξ) - θ₀‖}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInMeasure_iff_norm.mp hcons ε hε) (.of_forall fun _ => zero_le)
      (.of_forall fun _ => measure_mono fun _ h => le_of_lt (show ε < _ from h))
  refine score_normality_of_small_increments P μ X hX hindep hident hlaw
    (coordinateScore ψ) θ₀ Q hQ (fun j => (coordinate_measurable j).comp (hψm θ₀))
    (fun j => by rw [integral_coordinateScore (hI θ₀ (Metric.mem_ball_self hr)), hzero]; rfl)
    (by simpa only [coordinateScore_vec] using hψL2)
    (score_frechet_bound hr hI hDeriv) θhat hθhat hcons' ?_ hFOC
  exact score_increment_small P μ X hX hindep hident hlaw (coordinateScore ψ) θ₀ r hr
    (scoreClass ψ θ₀ r) hF (fun v hv j => ⟨v, by simpa [Metric.mem_ball, dist_eq_norm] using hv, rfl⟩)
    hCont θhat hcons'

private theorem population_score_deriv {Z : Type*} [MeasurableSpace Z] {k : ℕ}
    {P : Measure Z} {Q : Matrix (Fin k) (Fin k) ℝ} {θ₀ : E[k]} {Θ : Set E[k]}
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball θ₀ r ⊆ Θ)
    {ρ : Z → E[k] → ℝ} {ψ : E[k] → Z → E[k]}
    (hgrad : ∀ θ ∈ Metric.ball θ₀ r,
      HasGradientAt (populationCriterion P ρ) (∫ z, ψ θ z ∂P) θ)
    (hpop : IsMinOn (populationCriterion P ρ) Θ θ₀)
    (hHessian : HasFDerivAt (gradient (populationCriterion P ρ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀) :
    ((∫ z, ψ θ₀ z ∂P) = 0) ∧
      HasFDerivAt (fun θ => ∫ z, ψ θ z ∂P) (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀ := by
  have hm := hpop.isLocalMin (mem_of_superset (Metric.ball_mem_nhds θ₀ hr) hball)
  have hz := hm.hasFDerivAt_eq_zero (hgrad θ₀ (Metric.mem_ball_self hr)).hasFDerivAt
  refine ⟨(toDual ℝ E[k]).injective (by simpa only [map_zero] using hz), ?_⟩
  exact hHessian.congr_of_eventuallyEq (Filter.Eventually.mono
    (Metric.ball_mem_nhds θ₀ hr) fun θ hθ => (hgrad θ hθ).gradient.symm)

set_option maxHeartbeats 600000 in
/-- ECON Theorem 22.5. A local square-integrable Hölder oscillation modulus for the score,
the population Hessian and the approximate first-order condition imply the Gaussian limit. -/
theorem theorem_22_5 {Z : Type*} {Ξ : Type} [MeasurableSpace Z] [MeasurableSpace Ξ] {k : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Z) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (Θ : Set E[k]) (θ₀ : E[k]) (r : ℝ) (hr : 0 < r) (hball : Metric.ball θ₀ r ⊆ Θ)
    (ρ : Z → E[k] → ℝ) (ψ : E[k] → Z → E[k])
    (hψm : ∀ v, Measurable (ψ v)) (hψL2 : MemLp (ψ θ₀) 2 P)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 < α)
    (M : E[k] → ℝ → Z → ℝ)
    (hMm : ∀ t ∈ Metric.ball θ₀ r, ∀ δ > 0, Measurable (M t δ))
    (hMosc : ∀ t ∈ Metric.ball θ₀ r, ∀ δ > 0, ∀ v ∈ Metric.ball θ₀ r, ‖v - t‖ < δ →
      ∀ z, ‖ψ v z - ψ t z‖ ≤ M t δ z)
    (hML2 : ∀ t ∈ Metric.ball θ₀ r, ∀ δ > 0, eLpNorm (M t δ) 2 P ≤ ENNReal.ofReal (C * δ ^ α))
    (hgrad : ∀ θ ∈ Metric.ball θ₀ r,
      HasGradientAt (populationCriterion P ρ) (∫ z, ψ θ z ∂P) θ)
    (hpop : IsMinOn (populationCriterion P ρ) Θ θ₀)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (hHessian : HasFDerivAt (gradient (populationCriterion P ρ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀)
    (θhat : ∀ n, (Fin n → Z) → E[k])
    (hθhat : ∀ n, Measurable (fun ξ : Ξ => θhat n (fun i : Fin n => X i ξ)))
    (hcons : TendstoInMeasure μ (fun n ξ => θhat n (fun i : Fin n => X i ξ))
      atTop (fun _ => θ₀))
    (hFOC : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg (coordinateScore ψ (θhat n (fun i : Fin n => X i ξ)) j) n
        (fun i : Fin n => X i ξ))) :
    WeakConverges (fun n => μ.map (fun ξ =>
      Real.sqrt n • (θhat n (fun i : Fin n => X i ξ) - θ₀)))
      (multivariateGaussian 0 (Q⁻¹ * psiCov P (coordinateScore ψ) θ₀ * Q⁻¹)) := by
  have h₀ := Metric.mem_ball_self hr (x := θ₀)
  have hMr : MemLp (M θ₀ r) 2 P := (hML2 θ₀ h₀ r hr).trans_lt ENNReal.ofReal_lt_top
  have hI t (ht : t ∈ Metric.ball θ₀ r) : Integrable (ψ t) P := by
    have htr : ‖t - θ₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
    have hd : MemLp ((ψ t) - (ψ θ₀)) 2 P := hMr.mono'
      ((hψm t).sub (hψm θ₀)).aestronglyMeasurable (.of_forall (hMosc θ₀ h₀ r hr t ht htr))
    have hLp := hd.add hψL2
    exact ((sub_add_cancel (ψ t) (ψ θ₀)) ▸ hLp).integrable (by norm_num)
  obtain ⟨hzero, hDeriv⟩ := population_score_deriv hr hball hgrad hpop hHessian
  refine normality_of_score_classes P μ X hX hindep hident hlaw θ₀ r hr ψ hψm hψL2 hI hzero
    Q hQ hDeriv ?_ ?_ θhat hθhat hcons hFOC
  · intro j Ξ' _ μ' _ X' hXm' hind' hid' hlaw' ε η hε hη
    have hcoord t : Measurable (fun z => ψ t z j) := (coordinate_measurable j).comp (hψm t)
    exact (Hansen_PSE.Ch18.theorem_18_5 P (fun z t => ψ t z j) (Metric.ball θ₀ r)
      Metric.isBounded_ball (fun t _ => hcoord t) (fun _ => ⟨θ₀, h₀, hψL2.eval_piLp j⟩)
      hC hα M hMm (fun t ht δ hδ v hv hvt z => (coordinate_bound (ψ v z - ψ t z) j).trans
        (hMosc t ht δ hδ v hv hvt z)) hML2).2.2 μ' X' hXm' hind' hid' hlaw' ε η hε hη
  · intro ε hε
    let δ := min r ((ε / (C + 1)) ^ (1 / α))
    have hbase : 0 < ε / (C + 1) := div_pos hε (by linarith)
    have hδ : 0 < δ := lt_min hr (Real.rpow_pos_of_pos hbase _)
    have hδα : δ ^ α ≤ ε / (C + 1) := by
      calc
        δ ^ α ≤ ((ε / (C + 1)) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow hδ.le (min_le_right _ _) hα.le
        _ = _ := by rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hε' : C * δ ^ α ≤ ε := by
      calc
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hδα hC
        _ = ε * C / (C + 1) := by ring
        _ ≤ ε := (div_le_iff₀ (by linarith : 0 < C + 1)).mpr (by linarith)
    refine ⟨δ, hδ, fun t ht => iSup_le fun j => ?_⟩
    have ht' : t ∈ Metric.ball θ₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ht.trans_le (min_le_left _ _)
    exact distL2_of_vector_bound hψm (hMosc θ₀ h₀ δ hδ t ht' ht)
      ((hML2 θ₀ h₀ δ hδ).trans (ENNReal.ofReal_le_ofReal hε')) j

set_option maxHeartbeats 600000 in
/-- ECON Theorem 22.6. An enveloped score in one of the four admissible classes, with
mean-square continuity and an approximate first-order condition, has the Gaussian limit.
The Andrews constructors encode the bounded-variation single-index and permanence cases. -/
theorem theorem_22_6 {Z : Type*} {Ξ : Type} [MeasurableSpace Z] [MeasurableSpace Ξ] {k : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Z) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (Θ : Set E[k]) (θ₀ : E[k]) (r : ℝ) (hr : 0 < r) (hball : Metric.ball θ₀ r ⊆ Θ)
    (ρ : Z → E[k] → ℝ) (ψ : E[k] → Z → E[k])
    (hψm : ∀ v, Measurable (ψ v))
    (G : Z → ℝ) (hG : MemLp G 2 P)
    (hEnv : ∀ t ∈ Metric.ball θ₀ r, ∀ z, ‖ψ t z‖ ≤ G z)
    (hPM : ∀ j, IsPointwiseMeasurable (scoreClass ψ θ₀ r j))
    (hClass : ∀ j,
      (∃ B : Z → ℝ, MemLp B 2 P ∧
        ∀ v ∈ Metric.ball θ₀ r, ∀ t ∈ Metric.ball θ₀ r, ∀ z,
          |ψ v z j - ψ t z j| ≤ B z * ‖v - t‖) ∨
      (∃ H : Z → ℝ, MemLp H 2 P ∧ Hansen_PSE.Ch18.IsAndrewsClass (scoreClass ψ θ₀ r j) H) ∨
      (∃ V : ℕ, IsVCSubgraphClass (scoreClass ψ θ₀ r j) V))
    (hCont : Tendsto (fun t => eLpNorm (fun z => ψ t z - ψ θ₀ z) 2 P) (𝓝 θ₀) (𝓝 0))
    (hgrad : ∀ θ ∈ Metric.ball θ₀ r,
      HasGradientAt (populationCriterion P ρ) (∫ z, ψ θ z ∂P) θ)
    (hpop : IsMinOn (populationCriterion P ρ) Θ θ₀)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (hHessian : HasFDerivAt (gradient (populationCriterion P ρ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀)
    (θhat : ∀ n, (Fin n → Z) → E[k])
    (hθhat : ∀ n, Measurable (fun ξ : Ξ => θhat n (fun i : Fin n => X i ξ)))
    (hcons : TendstoInMeasure μ (fun n ξ => θhat n (fun i : Fin n => X i ξ))
      atTop (fun _ => θ₀))
    (hFOC : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg (coordinateScore ψ (θhat n (fun i : Fin n => X i ξ)) j) n
        (fun i : Fin n => X i ξ))) :
    WeakConverges (fun n => μ.map (fun ξ =>
      Real.sqrt n • (θhat n (fun i : Fin n => X i ξ) - θ₀)))
      (multivariateGaussian 0 (Q⁻¹ * psiCov P (coordinateScore ψ) θ₀ * Q⁻¹)) := by
  have h₀ := Metric.mem_ball_self hr (x := θ₀)
  have hG0 z : 0 ≤ G z := (norm_nonneg _).trans (hEnv θ₀ h₀ z)
  have hLp t (ht : t ∈ Metric.ball θ₀ r) : MemLp (ψ t) 2 P :=
    hG.mono' (hψm t).aestronglyMeasurable (.of_forall (hEnv t ht))
  have hClassEnv j : UniformEntropyStructural.IsEnvelope (scoreClass ψ θ₀ r j) G := by
    refine ⟨hG0, ?_⟩
    rintro f ⟨t, ht, rfl⟩ z
    exact (coordinate_bound (ψ t z) j).trans (hEnv t ht z)
  obtain ⟨hzero, hDeriv⟩ := population_score_deriv hr hball hgrad hpop hHessian
  refine normality_of_score_classes P μ X hX hindep hident hlaw θ₀ r hr ψ hψm (hLp θ₀ h₀)
    (fun t ht => (hLp t ht).integrable (by norm_num)) hzero Q hQ hDeriv ?_ ?_ θhat hθhat hcons hFOC
  · intro j Ξ' _ μ' _ X' hXm' hind' hid' hlaw' ε η hε hη
    rcases hClass j with ⟨B, hB, hLip⟩ | ⟨H, hHL2, hH⟩ | ⟨V, hVC⟩
    · have hB' : MemLp (fun z => max (G z) ‖B z‖) 2 P := by
        refine (hG.norm.add hB.norm).mono' (hG.aemeasurable.max hB.norm.aemeasurable).aestronglyMeasurable
          (.of_forall fun z => ?_)
        change ‖max (G z) ‖B z‖‖ ≤ ‖G z‖ + ‖B z‖
        rw [Real.norm_eq_abs (max _ _), abs_of_nonneg ((hG0 z).trans (le_max_left _ _)),
          Real.norm_eq_abs (G z), abs_of_nonneg (hG0 z)]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (hG0 z))
      exact (Hansen_PSE.Ch18.theorem_18_6_part1 (Ω := Z) (fun z t => ψ t z j) (Metric.ball θ₀ r)
        Metric.isBounded_ball (fun t _ => (coordinate_measurable j).comp (hψm t)) G (fun z => ‖B z‖)
        (hClassEnv j) (fun _ => norm_nonneg _)
        (fun v hv t ht z => (hLip v hv t ht z).trans
          (mul_le_mul_of_nonneg_right (Real.le_norm_self _) (norm_nonneg _)))).2.2.2 P hB'
            μ' X' hXm' hind' hid' hlaw' ε η hε hη
    · exact (Hansen_PSE.Ch18.theorem_18_6 hH).2.2.2 P (hPM j) hHL2
        μ' X' hXm' hind' hid' hlaw' ε η hε hη
    · exact (Hansen_PSE.Ch18.theorem_18_7 hVC (hClassEnv j)).2.2 P (hPM j) hG
        μ' X' hXm' hind' hid' hlaw' ε η hε hη
  · intro ε hε
    have hev := hCont.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨δ, hδ, hle⟩ := Metric.eventually_nhds_iff_ball.mp hev
    refine ⟨δ, hδ, fun t ht => iSup_le fun j => ?_⟩
    have htd : t ∈ Metric.ball θ₀ δ := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
    have hmeas := (hψm t).sub (hψm θ₀)
    exact distL2_of_vector_bound hψm (fun _ => le_rfl)
      ((eLpNorm_norm _ hmeas.aestronglyMeasurable).trans_le (hle t htd).le) j

set_option maxHeartbeats 800000 in
/-- ECON Theorem 22.6. Part 1 (Lipschitz score) needs neither the pointwise-measurability of
the score class, nor a separate mean-square continuity hypothesis, nor the envelope `G`:
a square-integrable Lipschitz constant `B` gives the `L²`-Hölder modulus of Theorem 22.5 with
exponent `1` and constant `‖B‖₂`, and mean-square continuity at `θ₀` follows from it. -/
theorem theorem_22_6_part1 {Z : Type*} {Ξ : Type} [MeasurableSpace Z] [MeasurableSpace Ξ] {k : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Z) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (Θ : Set E[k]) (θ₀ : E[k]) (r : ℝ) (hr : 0 < r) (hball : Metric.ball θ₀ r ⊆ Θ)
    (ρ : Z → E[k] → ℝ) (ψ : E[k] → Z → E[k])
    (hψm : ∀ v, Measurable (ψ v)) (hψL2 : MemLp (ψ θ₀) 2 P)
    (B : Z → ℝ) (hB : Measurable B) (hBL2 : MemLp B 2 P)
    (hLip : ∀ v ∈ Metric.ball θ₀ r, ∀ t ∈ Metric.ball θ₀ r, ∀ z,
      ‖ψ v z - ψ t z‖ ≤ B z * ‖v - t‖)
    (hgrad : ∀ θ ∈ Metric.ball θ₀ r,
      HasGradientAt (populationCriterion P ρ) (∫ z, ψ θ z ∂P) θ)
    (hpop : IsMinOn (populationCriterion P ρ) Θ θ₀)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (hHessian : HasFDerivAt (gradient (populationCriterion P ρ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀)
    (θhat : ∀ n, (Fin n → Z) → E[k])
    (hθhat : ∀ n, Measurable (fun ξ : Ξ => θhat n (fun i : Fin n => X i ξ)))
    (hcons : TendstoInMeasure μ (fun n ξ => θhat n (fun i : Fin n => X i ξ))
      atTop (fun _ => θ₀))
    (hFOC : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg (coordinateScore ψ (θhat n (fun i : Fin n => X i ξ)) j) n
        (fun i : Fin n => X i ξ))) :
    WeakConverges (fun n => μ.map (fun ξ =>
      Real.sqrt n • (θhat n (fun i : Fin n => X i ξ) - θ₀)))
      (multivariateGaussian 0 (Q⁻¹ * psiCov P (coordinateScore ψ) θ₀ * Q⁻¹)) := by
  have hBfin : eLpNorm B 2 P ≠ ⊤ := hBL2.eLpNorm_ne_top
  refine theorem_22_5 P μ X hX hindep hident hlaw Θ θ₀ r hr hball ρ ψ hψm hψL2
    (eLpNorm B 2 P).toReal 1 ENNReal.toReal_nonneg one_pos
    (fun _ δ z => |B z| * δ)
    (fun _ _ δ _ => (continuous_abs.measurable.comp hB).mul_const δ) ?_ ?_
    hgrad hpop Q hQ hHessian θhat hθhat hcons hFOC
  · intro t ht δ hδ v hv hvt z
    calc ‖ψ v z - ψ t z‖ ≤ B z * ‖v - t‖ := hLip v hv t ht z
      _ ≤ |B z| * ‖v - t‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |B z| * δ := mul_le_mul_of_nonneg_left hvt.le (abs_nonneg _)
  · intro t _ δ hδ
    show eLpNorm (fun z => |B z| * δ) 2 P ≤ ENNReal.ofReal ((eLpNorm B 2 P).toReal * δ ^ (1 : ℝ))
    rw [Real.rpow_one]
    have hfun : (fun z => |B z| * δ) = δ • (fun z => ‖B z‖) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      ring
    rw [hfun, eLpNorm_const_smul, eLpNorm_norm _ hBL2.aestronglyMeasurable,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hBfin,
      Real.enorm_of_nonneg hδ.le]
    exact le_of_eq (mul_comm _ _)

private theorem sample_score_zero {Z : Type*} {k : ℕ}
    {θ : E[k]} {Θ : Set E[k]} (hΘ : Θ ∈ 𝓝 θ)
    (ρ : Z → E[k] → ℝ) (ψ : E[k] → Z → E[k]) {n : ℕ}
    (x : Fin n → Z)
    (hdiff : ∀ i, HasGradientAt (ρ (x i)) (ψ θ (x i)) θ)
    (hmin : IsMinOn (fun t => (n : ℝ)⁻¹ * ∑ i, ρ (x i) t) Θ θ) :
    ∀ j, empiricalAvg (coordinateScore ψ θ j) n x = 0 := by
  let L := (toDual ℝ E[k]).toLinearEquiv.toLinearMap
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hdiff i).hasFDerivAt)).const_smul ((n : ℝ)⁻¹)
  change HasFDerivAt
    (fun t => (n : ℝ)⁻¹ * ∑ i, ρ (x i) t) ((n : ℝ)⁻¹ • ∑ i, L (ψ θ (x i))) θ at hd
  have hz := (hmin.isLocalMin hΘ).hasFDerivAt_eq_zero hd
  rw [← map_sum, ← map_smul, ← map_zero L] at hz
  have hz' : (n : ℝ)⁻¹ • ∑ i, ψ θ (x i) = 0 := (toDual ℝ E[k]).injective hz
  intro j
  simpa [empiricalAvg, coordinateScore] using
    congrArg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k => ℝ) j) hz'

set_option maxHeartbeats 800000 in
/-- ECON Theorem 22.4. A consistent exact M-estimator with a square-integrable locally
Lipschitz score and a positive-definite population Hessian is asymptotically Gaussian. -/
theorem theorem_22_4 {Z : Type*} {Ξ : Type} [MeasurableSpace Z] [MeasurableSpace Ξ] {k : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Z) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (Θ : Set E[k]) (θ₀ : E[k]) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball θ₀ r ⊆ Θ)
    (ρ : Z → E[k] → ℝ) (ψ : E[k] → Z → E[k])
    (hρ : ∀ θ ∈ Metric.ball θ₀ r, AEStronglyMeasurable (fun z => ρ z θ) P)
    (hρI : ∀ θ ∈ Metric.ball θ₀ r, Integrable (fun z => ρ z θ) P)
    (hψ : Measurable (fun p : E[k] × Z => ψ p.1 p.2))
    (hdiff : ∀ θ ∈ Metric.ball θ₀ r, ∀ z, HasGradientAt (ρ z) (ψ θ z) θ)
    (B : Z → ℝ) (hB : Measurable B) (hBL2 : MemLp B 2 P)
    (hLip : ∀ θ ∈ Metric.ball θ₀ r, ∀ t ∈ Metric.ball θ₀ r, ∀ z,
      ‖ψ θ z - ψ t z‖ ≤ B z * ‖θ - t‖)
    (hψL2 : MemLp (ψ θ₀) 2 P)
    (hpop : IsMinOn (populationCriterion P ρ) Θ θ₀)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (hHessian : HasFDerivAt (gradient (populationCriterion P ρ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) θ₀)
    (θhat : ∀ n, (Fin n → Z) → E[k])
    (hθhat : ∀ n, Measurable (fun ξ : Ξ => θhat n (fun i : Fin n => X i ξ)))
    (hcons : TendstoInMeasure μ (fun n ξ => θhat n (fun i : Fin n => X i ξ))
      atTop (fun _ => θ₀))
    (hmin : ∀ n : ℕ, ∀ᵐ ξ ∂μ, IsMinOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, ρ (X i ξ) θ)
      Θ (θhat n (fun i : Fin n => X i ξ))) :
    WeakConverges (fun n => μ.map (fun ξ =>
      Real.sqrt n • (θhat n (fun i : Fin n => X i ξ) - θ₀)))
      (multivariateGaussian 0 (Q⁻¹ * psiCov P (coordinateScore ψ) θ₀ * Q⁻¹)) := by
  have hB0 := Metric.mem_ball_self hr (x := θ₀)
  have hψm : ∀ θ, Measurable (ψ θ) := fun θ => hψ.comp (measurable_const.prodMk measurable_id)
  let D := fun z => ‖ψ θ₀ z‖ + r * ‖B z‖
  have hD : Integrable D P := (hψL2.integrable (by norm_num)).norm.add
    ((hBL2.integrable (by norm_num)).norm.const_mul r)
  have hDbound θ (hθ : θ ∈ Metric.ball θ₀ r) z : ‖ψ θ z‖ ≤ D z := by
    have hθdist : ‖θ - θ₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hθ
    calc
      ‖ψ θ z‖ ≤ ‖ψ θ z - ψ θ₀ z‖ + ‖ψ θ₀ z‖ := norm_le_norm_sub_add _ _
      _ ≤ B z * ‖θ - θ₀‖ + ‖ψ θ₀ z‖ := add_le_add_left (hLip θ hθ θ₀ hB0 z) _
      _ ≤ D z := by
        dsimp only [D]
        have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (B z)) (norm_nonneg (θ - θ₀))
        have h₂ := mul_le_mul_of_nonneg_left hθdist.le (abs_nonneg (B z))
        rw [Real.norm_eq_abs]
        linarith
  have hψI θ (hθ : θ ∈ Metric.ball θ₀ r) : Integrable (ψ θ) P :=
    hD.mono' (hψm θ).aestronglyMeasurable (.of_forall (hDbound θ hθ))
  have hgrad θ (hθ : θ ∈ Metric.ball θ₀ r) :
      HasGradientAt (populationCriterion P ρ) (∫ z, ψ θ z ∂P) θ := by
    let L := (toDual ℝ E[k]).toLinearIsometry
    have hnb : Metric.ball θ₀ r ∈ 𝓝 θ := Metric.isOpen_ball.mem_nhds hθ
    have hFm : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (fun z => ρ z t) P :=
      Filter.Eventually.mono hnb hρ
    have hF'm : AEStronglyMeasurable (fun z => L (ψ θ z)) P :=
      (L.continuous.measurable.comp (hψm θ)).aestronglyMeasurable
    have hb : ∀ᵐ z ∂P, ∀ t ∈ Metric.ball θ₀ r, ‖L (ψ t z)‖ ≤ D z := by
      exact .of_forall fun z t ht => L.norm_map _ ▸ hDbound t ht z
    have hder : ∀ᵐ z ∂P, ∀ t ∈ Metric.ball θ₀ r, HasFDerivAt (ρ z) (L (ψ t z)) t :=
      .of_forall fun z t ht => (hdiff t ht z).hasFDerivAt
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le hnb hFm
      (hρI θ hθ) hF'm hb hD hder
    rw [L.integral_comp_comm] at h
    exact hasGradientAt_iff_hasFDerivAt.mpr h
  have hzero : (∫ z, ψ θ₀ z ∂P) = 0 := by
    have hm := hpop.isLocalMin (mem_of_superset (Metric.ball_mem_nhds θ₀ hr) hball)
    have hz := hm.hasFDerivAt_eq_zero (hgrad θ₀ hB0).hasFDerivAt
    exact (toDual ℝ E[k]).injective (by simpa only [map_zero] using hz)
  have hloc : (fun θ => ∫ z, ψ θ z ∂P) =ᶠ[𝓝 θ₀] gradient (populationCriterion P ρ) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds θ₀ hr) fun θ hθ => (hgrad θ hθ).gradient.symm
  have hmeanDeriv := hHessian.congr_of_eventuallyEq hloc
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hcons' ε (hε : 0 < ε) :
      Tendsto (fun n => μ {ξ | ε < ‖θhat n (fun i : Fin n => X i ξ) - θ₀‖}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInMeasure_iff_norm.mp hcons ε hε) (.of_forall fun _ => zero_le)
      (.of_forall fun _ => measure_mono fun _ h => le_of_lt (show ε < _ from h))
  have hcoordm θ j : Measurable (coordinateScore ψ θ j) :=
    (coordinate_measurable j).comp (hψm θ)
  have hjoint n j : Measurable (fun p : Ξ × Z =>
      coordinateScore ψ (θhat n (fun i : Fin n => X i p.1)) j p.2) :=
    ((coordinate_measurable j).comp hψ).comp
      (((hθhat n).comp measurable_fst).prodMk measurable_snd)
  have hFOC : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg (coordinateScore ψ (θhat n (fun i : Fin n => X i ξ)) j)
        n (fun i : Fin n => X i ξ)) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInMeasure_iff_norm.mp hcons r hr) (.of_forall fun _ => zero_le) ?_
    refine .of_forall fun n => ?_
    rw [outerMeasureStar_eq_measure]
    · apply measure_mono_ae
      filter_upwards [hmin n] with ξ hξ
      rintro ⟨j, hj⟩
      by_contra hn
      have ht : θhat n (fun i : Fin n => X i ξ) ∈ Metric.ball θ₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_not_ge hn
      have hx := sample_score_zero (mem_of_superset (Metric.isOpen_ball.mem_nhds ht) hball)
        ρ ψ (fun i : Fin n => X i ξ) (fun i => hdiff _ ht (X i ξ)) hξ j
      rw [hx, mul_zero, abs_zero] at hj
      exact (not_lt_of_ge hε.le) hj
    · simp only [Set.ofPred_exists]
      apply MeasurableSet.iUnion (f := fun j : Fin k => {ξ | ε < |Real.sqrt n *
          empiricalAvg (coordinateScore ψ (θhat n (fun i : Fin n => X i ξ)) j) n
            (fun i : Fin n => X i ξ)|})
      intro j
      have hm : Measurable (fun ξ : Ξ =>
          Real.sqrt n * empiricalAvg (coordinateScore ψ (θhat n (fun i : Fin n => X i ξ)) j)
            n (fun i : Fin n => X i ξ)) := by
        unfold empiricalAvg
        exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (hjoint n j).comp (measurable_id.prodMk (hX i))))
      simpa only [Real.norm_eq_abs] using measurableSet_lt (measurable_const (a := ε)) hm.norm
  have h := zEstimator_asymptotic_normality P (coordinateScore ψ) θ₀ Q hunit r hr B hBL2 hB
    (fun θ hθ t ht j z =>
      (coordinate_bound (ψ θ z - ψ t z) j).trans
        (hLip θ (by simpa [Metric.mem_ball, dist_eq_norm] using hθ)
          t (by simpa [Metric.mem_ball, dist_eq_norm] using ht) z))
    hcoordm
    (fun j => by rw [integral_coordinateScore (hψI θ₀ hB0), hzero]; rfl)
    (score_frechet_bound hr hψI hmeanDeriv)
    (by simpa only [coordinateScore_vec] using hψL2)
    θhat μ X hX hindep hident hlaw hθhat hjoint hcons' hFOC
  have hQs : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  simpa only [Matrix.transpose_nonsing_inv, hQs] using h

end Hansen_METRICS.Ch22
