import Hansen_PSE.Ch07.ConvergenceAndWeakLaws
import Hansen_PSE.Common.StochasticOrder
import StatLean.AsymptoticStatistics.ForMathlib.MeanVarConvergence
import StatLean.MultipleTesting.ForMathlib.ChiSquared
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # ECON Chapter 28: Selection by Information Criteria -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open Hansen_PSE.Common
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

namespace Hansen_METRICS.Ch28

section Supremum

variable {Ω M S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Population-optimal and empirical log-likelihoods for a family of candidate models. -/
structure ModelLikelihoods (Ω M S : Type*) [MeasurableSpace S] where
  Parameter : M → Type*
  observe : ℕ → Ω → S
  law : Measure S
  logTruth : S → ℝ
  logLikelihood : (m : M) → Parameter m → S → ℝ
  dimension : M → ℕ

namespace ModelLikelihoods

variable (L : ModelLikelihoods Ω M S)

def empirical (n : ℕ) (m : M) (ω : Ω) (θ : L.Parameter m) : ℝ :=
  ∑ i ∈ Finset.range n, L.logLikelihood m θ (L.observe i ω)

def population (m : M) (θ : L.Parameter m) : ℝ :=
  ∫ x, L.logLikelihood m θ x ∂L.law

def maximum (n : ℕ) (m : M) (ω : Ω) : ℝ :=
  ⨆ θ : L.Parameter m, L.empirical n m ω θ

def populationMaximum (m : M) : ℝ :=
  ⨆ θ : L.Parameter m, L.population m θ

def trueModels : Set M :=
  {m | ∃ θ : L.Parameter m, L.logLikelihood m θ =ᵐ[L.law] L.logTruth}

def criterion (penalty : ℕ → ℕ → ℝ) (n : ℕ) (m : M) (ω : Ω) : ℝ :=
  -2 * L.maximum n m ω + penalty n (L.dimension m)

def minimalTrueModels : Set M :=
  {m ∈ L.trueModels | ∀ j ∈ L.trueModels, L.dimension m ≤ L.dimension j}

end ModelLikelihoods

open AsymptoticStatistics

variable {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype M] [MeasurableSpace M]
variable [MeasurableSingletonClass M]

omit [MeasurableSpace M] [MeasurableSingletonClass M] in
private lemma finite_union_probability_tendsto_zero (bad : ℕ → Set Ω) (events : ℕ → M → Set Ω)
    (hCover : ∀ n, bad n ⊆ ⋃ m, events n m)
    (hVanishing : ∀ m, Tendsto (fun n => μ.real (events n m)) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0) := by
  have hSum : Tendsto (fun n => ∑ m, μ.real (events n m)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun m _ => hVanishing m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n =>
      (measureReal_mono (μ := μ) (hCover n)).trans (measureReal_iUnion_fintype_le _))

private lemma probability_of_complement_tendsto_one {good : ℕ → Set Ω}
    (hMeas : ∀ n, MeasurableSet (good n))
    (h : Tendsto (fun n => μ.real (good n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (good n)) atTop (𝓝 1) := by
  have hOne := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa [measureReal_compl, hMeas, probReal_univ] using hOne

/-- ECON Theorem 28.6.
For separated likelihood models in a finite collection, a sublinear information
criterion penalty gives selection consistency for the true model set. -/
theorem theorem_28_6 (L : ModelLikelihoods Ω M S) (penalty : ℕ → ℕ → ℝ)
    (hIID : iIndepFun L.observe μ) (hLaw : ∀ i, μ.map (L.observe i) = L.law)
    (hLogTruth : Integrable L.logTruth L.law)
    (hTrue : L.trueModels.Nonempty)
    (hObserve : ∀ i, AEMeasurable (L.observe i) μ)
    (hLogMeasurable : Measurable L.logTruth)
    (hEmpiricalBound : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ m,
      BddAbove (range (L.empirical n m ω)))
    (hGap : ∀ m ∉ L.trueModels, L.populationMaximum m < ∫ x, L.logTruth x ∂L.law)
    (hFalseMax : ∀ m ∉ L.trueModels,
      TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * L.maximum n m ω)
        atTop (fun _ => L.populationMaximum m))
    (hPenalty : ∀ k, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * penalty n k) atTop (𝓝 0))
    (chosen : ℕ → Ω → M) (hChosen : ∀ n, Measurable (chosen n))
    (hMin : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ m,
      L.criterion penalty n (chosen n ω) ω ≤ L.criterion penalty n m ω) :
    Tendsto (fun n => μ.real {ω | chosen n ω ∈ L.trueModels}) atTop (𝓝 1) := by
  classical
  obtain ⟨m₀, θ₀, hθ₀⟩ := hTrue
  let p₀ := ∫ x, L.logTruth x ∂L.law
  let truthAvg : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, L.logTruth (L.observe i ω)
  have hId (i : ℕ) : IdentDistrib (L.observe i) (L.observe 0) μ μ :=
    ⟨hObserve i, hObserve 0, (hLaw i).trans (hLaw 0).symm⟩
  have hInt : Integrable (L.logTruth ∘ L.observe 0) μ := by
    have h := hLogTruth
    rw [← hLaw 0] at h
    exact h.comp_aemeasurable (hObserve 0)
  have hW := Hansen_PSE.Ch07.theorem_7_4
    (hIID.comp (fun _ => L.logTruth) (fun _ => hLogMeasurable))
    (fun i => (hId i).comp hLogMeasurable) hInt
  have hWLLN : TendstoInMeasure μ truthAvg atTop (fun _ => p₀) := by
    dsimp only [p₀]
    rw [← hLaw 0, integral_map (hObserve 0) hLogMeasurable.aestronglyMeasurable]
    exact hW
  have hTruthLe : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ,
      truthAvg n ω ≤ (n : ℝ)⁻¹ * L.maximum n m₀ ω := by
    filter_upwards [hEmpiricalBound] with n hBound
    have hEq (i : ℕ) : ∀ᵐ ω ∂μ, L.logLikelihood m₀ θ₀ (L.observe i ω) =
        L.logTruth (L.observe i ω) := by
      exact ae_of_ae_map (p := fun x => L.logLikelihood m₀ θ₀ x = L.logTruth x)
        (hObserve i) (by rwa [hLaw i])
    filter_upwards [hBound, ae_all_iff.mpr hEq] with ω hBoundω hEqω
    have hEmp : L.empirical n m₀ ω θ₀ =
         ∑ i ∈ Finset.range n, L.logTruth (L.observe i ω) :=
      Finset.sum_congr rfl fun i _ => hEqω i
    dsimp only [truthAvg]
    rw [← hEmp]
    exact mul_le_mul_of_nonneg_left (le_ciSup (hBoundω m₀) θ₀)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  let normalisedPenalty := fun (m : M) (n : ℕ) => (n : ℝ)⁻¹ * penalty n (L.dimension m)
  have hCrit (m : M) (A : ℕ → Ω → ℝ) (a : ℝ)
      (hL : TendstoInMeasure μ A atTop (fun _ => a)) :
      TendstoInMeasure μ (fun n ω => -2 * A n ω + normalisedPenalty m n)
        atTop (fun _ => -2 * a) := by
    have hP : TendstoInMeasure μ (fun (n : ℕ) _ => (n : ℝ)⁻¹ * penalty n (L.dimension m))
        atTop (fun _ => (0 : ℝ)) := by
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro ε hε
      apply tendsto_const_nhds.congr'
      have hNorm := (hPenalty (L.dimension m)).norm.eventually (gt_mem_nhds (by simpa using hε))
      filter_upwards [hNorm] with n hn
      have hEmpty : {ω : Ω | ε ≤ ‖(n : ℝ)⁻¹ * penalty n (L.dimension m) - 0‖} = ∅ := by
        ext
        simpa using not_le.mpr hn
      rw [hEmpty, measureReal_empty]
    have h := tendstoInMeasure_add (tendstoInMeasure_const_mul (-2) hL) hP
    simpa [normalisedPenalty] using h
  have hFalseCriterion (m : M) (hm : m ∉ L.trueModels) :
      TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * L.criterion penalty n m ω)
        atTop (fun _ => -2 * L.populationMaximum m) := by
    convert hCrit m _ _ (hFalseMax m hm) using 1
    funext n ω
    unfold ModelLikelihoods.criterion normalisedPenalty
    ring
  apply probability_of_complement_tendsto_one
  · intro n
    exact hChosen n (Set.to_countable _).measurableSet
  · refine finite_union_probability_tendsto_zero
      (fun n => {ω | chosen n ω ∈ L.trueModels}ᶜ)
      (fun n m => {ω | chosen n ω = m ∧ m ∉ L.trueModels}) ?_ ?_
    · intro n ω hω
      exact mem_iUnion.mpr ⟨chosen n ω, rfl, hω⟩
    · intro m
      by_cases hm : m ∈ L.trueModels
      · simp [hm]
      · let δ := p₀ - L.populationMaximum m
        have hδ : 0 < δ := sub_pos.mpr (hGap m hm)
        let E (n : ℕ) := {ω |
          δ ≤ ‖(n : ℝ)⁻¹ * L.criterion penalty n m ω - (-2 * L.populationMaximum m)‖}
        let F (n : ℕ) := {ω |
          δ ≤ ‖(-2 * truthAvg n ω + normalisedPenalty m₀ n) - (-2 * p₀)‖}
        have hE : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) :=
          tendstoInMeasure_iff_measureReal_norm.mp (hFalseCriterion m hm) δ hδ
        have hF : Tendsto (fun n => μ.real (F n)) atTop (𝓝 0) :=
          tendstoInMeasure_iff_measureReal_norm.mp (hCrit m₀ truthAvg p₀ hWLLN) δ hδ
        have hSum := hE.add hF
        rw [add_zero] at hSum
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
          (Eventually.of_forall fun _ => measureReal_nonneg)
          ?_
        filter_upwards [hTruthLe, hMin] with n hTruthLe_n hMin_n
        refine le_trans ?_ (measureReal_union_le (μ := μ) (E n) (F n))
        apply ENNReal.toReal_mono (measure_ne_top μ _)
        apply measure_mono_ae
        filter_upwards [hTruthLe_n, hMin_n] with ω hLower hMinω hω
        by_cases hEa : ω ∈ E n
        · exact Or.inl hEa
        by_cases hFa : ω ∈ F n
        · exact Or.inr hFa
        exfalso
        have hOrder := mul_le_mul_of_nonneg_left (hMinω m₀)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
        rw [hω.1] at hOrder
        have hEω : ‖(n : ℝ)⁻¹ * L.criterion penalty n m ω -
            (-2 * L.populationMaximum m)‖ < δ := lt_of_not_ge hEa
        have hFω : ‖(-2 * truthAvg n ω + normalisedPenalty m₀ n) - (-2 * p₀)‖ < δ :=
          lt_of_not_ge hFa
        have hUp : (n : ℝ)⁻¹ * L.criterion penalty n m₀ ω ≤
            -2 * truthAvg n ω + normalisedPenalty m₀ n := by
          unfold ModelLikelihoods.criterion normalisedPenalty
          linarith only [hLower]
        rw [Real.norm_eq_abs, abs_lt] at hEω hFω
        dsimp [δ] at hEω hFω
        linarith [hEω.1, hFω.2, hUp]

/-- ECON Theorem 28.8.
Among a finite collection, a sublinear penalty whose dimension differences
diverge selects a smallest true model when the true-model likelihood ratios
are bounded in probability. -/
theorem theorem_28_8 (L : ModelLikelihoods Ω M S) (penalty : ℕ → ℕ → ℝ)
    (hIID : iIndepFun L.observe μ) (hLaw : ∀ i, μ.map (L.observe i) = L.law)
    (hLogTruth : Integrable L.logTruth L.law)
    (hTrue : L.trueModels.Nonempty)
    (hObserve : ∀ i, AEMeasurable (L.observe i) μ)
    (hLogMeasurable : Measurable L.logTruth)
    (hEmpiricalBound : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ m,
      BddAbove (range (L.empirical n m ω)))
    (hGap : ∀ m ∉ L.trueModels, L.populationMaximum m < ∫ x, L.logTruth x ∂L.law)
    (hFalseMax : ∀ m ∉ L.trueModels,
      TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * L.maximum n m ω)
        atTop (fun _ => L.populationMaximum m))
    (hPenalty : ∀ k, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * penalty n k) atTop (𝓝 0))
    (chosen : ℕ → Ω → M) (hChosen : ∀ n, Measurable (chosen n))
    (hMin : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ m,
      L.criterion penalty n (chosen n ω) ω ≤ L.criterion penalty n m ω)
    (hLR : ∀ m₁ ∈ L.trueModels, ∀ m₂ ∈ L.trueModels,
      BoundedInProbability (fun _ : ℕ => μ)
        (fun n ω => 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω)) atTop 1)
    (hDiverge : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      Tendsto (fun n => penalty n k₂ - penalty n k₁) atTop atTop) :
    Tendsto (fun n => μ.real {ω | chosen n ω ∈ L.minimalTrueModels}) atTop (𝓝 1) := by
  classical
  have hConsistent := theorem_28_6 L penalty hIID hLaw hLogTruth hTrue hObserve
    hLogMeasurable hEmpiricalBound hGap hFalseMax hPenalty chosen hChosen hMin
  obtain ⟨m₀, hm₀, hmLeast⟩ :=
    L.trueModels.exists_min_image L.dimension (Set.toFinite _) hTrue
  have hTrueEvent (n : ℕ) : MeasurableSet {ω | chosen n ω ∈ L.trueModels} :=
    hChosen n (Set.to_countable _).measurableSet
  have hFalse : Tendsto (fun n => μ.real {ω | chosen n ω ∈ L.trueModels}ᶜ)
      atTop (𝓝 0) := by
    simpa [measureReal_compl, hTrueEvent, probReal_univ] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hConsistent
  have hAgainst (m : M) (hm : m ∈ L.trueModels) (hk : L.dimension m₀ < L.dimension m) :
      Tendsto (fun n => μ.real {ω | chosen n ω = m}) atTop (𝓝 0) := by
    rw [show (fun n => μ.real {ω | chosen n ω = m}) =
      (fun n => (μ {ω | chosen n ω = m}).toReal) from rfl,
      ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)]
    apply ennreal_tendsto_zero_of_forall_limsup_le_ofReal
    intro ε hε
    obtain ⟨C, _, hC⟩ := hLR m₀ hm₀ m hm ε hε
    refine le_trans (limsup_le_limsup ?_) hC
    filter_upwards [(tendsto_atTop.1 (hDiverge _ _ hk)) (C + 1), hMin] with n hn hMin_n
    apply measure_mono_ae
    filter_upwards [hMin_n] with ω hMinω hω
    have h := hMinω m₀
    change chosen n ω = m at hω
    rw [hω] at h
    simp only [ModelLikelihoods.criterion] at h
    simp only [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs]
    exact lt_of_lt_of_le (by linarith : C <
      2 * (L.maximum n m ω - L.maximum n m₀ ω)) (le_abs_self _)
  have hLarge : Tendsto (fun n => μ.real {ω | chosen n ω ∈ L.trueModels ∧
      L.dimension m₀ < L.dimension (chosen n ω)}) atTop (𝓝 0) := by
    refine finite_union_probability_tendsto_zero _
      (fun n m => {ω | chosen n ω = m ∧ m ∈ L.trueModels ∧ L.dimension m₀ < L.dimension m})
      ?_ ?_
    · intro n ω hω
      exact mem_iUnion.mpr ⟨chosen n ω, rfl, hω⟩
    · intro m
      by_cases hm : m ∈ L.trueModels ∧ L.dimension m₀ < L.dimension m
      · simpa [hm] using hAgainst m hm.1 hm.2
      · simp [hm]
  apply probability_of_complement_tendsto_one
  · intro n
    exact hChosen n (Set.to_countable _).measurableSet
  · have hSum := hFalse.add hLarge
    rw [add_zero] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
    refine le_trans ?_ (measureReal_union_le (μ := μ) {ω | chosen n ω ∈ L.trueModels}ᶜ
      {ω | chosen n ω ∈ L.trueModels ∧ L.dimension m₀ < L.dimension (chosen n ω)})
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro ω hω
    by_cases h : chosen n ω ∈ L.trueModels
    · right
      refine ⟨h, lt_of_not_ge fun hle => hω ?_⟩
      exact ⟨h, fun j hj => hle.trans (hmLeast j hj)⟩
    · exact Or.inl h

/-- ECON Theorem 28.8.
Version in which the pairwise likelihood-ratio bound between true models is
derived, as in the remark, from a per-model bound
`2 (sup_θ ℓ_{m,n}(θ) - Σ_i log g₀(Y_i)) = O_p(1)` for each true model
(e.g. from Wilks's theorem). -/
theorem theorem_28_8_of_wilks (L : ModelLikelihoods Ω M S) (penalty : ℕ → ℕ → ℝ)
    (hIID : iIndepFun L.observe μ) (hLaw : ∀ i, μ.map (L.observe i) = L.law)
    (hLogTruth : Integrable L.logTruth L.law)
    (hTrue : L.trueModels.Nonempty)
    (hObserve : ∀ i, AEMeasurable (L.observe i) μ)
    (hLogMeasurable : Measurable L.logTruth)
    (hEmpiricalBound : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ m,
      BddAbove (range (L.empirical n m ω)))
    (hGap : ∀ m ∉ L.trueModels, L.populationMaximum m < ∫ x, L.logTruth x ∂L.law)
    (hFalseMax : ∀ m ∉ L.trueModels,
      TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * L.maximum n m ω)
        atTop (fun _ => L.populationMaximum m))
    (hPenalty : ∀ k, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * penalty n k) atTop (𝓝 0))
    (chosen : ℕ → Ω → M) (hChosen : ∀ n, Measurable (chosen n))
    (hMin : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ m,
      L.criterion penalty n (chosen n ω) ω ≤ L.criterion penalty n m ω)
    (hWilks : ∀ m ∈ L.trueModels, BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => 2 * (L.maximum n m ω -
        ∑ i ∈ Finset.range n, L.logTruth (L.observe i ω))) atTop 1)
    (hDiverge : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      Tendsto (fun n => penalty n k₂ - penalty n k₁) atTop atTop) :
    Tendsto (fun n => μ.real {ω | chosen n ω ∈ L.minimalTrueModels}) atTop (𝓝 1) := by
  refine theorem_28_8 L penalty hIID hLaw hLogTruth hTrue hObserve
    hLogMeasurable hEmpiricalBound hGap hFalseMax hPenalty chosen hChosen hMin ?_ hDiverge
  intro m₁ h₁ m₂ h₂
  have hNeg : BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => -(2 * (L.maximum n m₁ ω -
        ∑ i ∈ Finset.range n, L.logTruth (L.observe i ω)))) atTop 1 := by
    intro ε hε
    simpa only [norm_neg] using hWilks m₁ h₁ ε hε
  have hSum := (hWilks m₂ h₂).add hNeg
  have hEq : (fun (n : ℕ) (ω : Ω) => 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω)) =
      fun n ω => 2 * (L.maximum n m₂ ω - ∑ i ∈ Finset.range n, L.logTruth (L.observe i ω)) +
        -(2 * (L.maximum n m₁ ω - ∑ i ∈ Finset.range n, L.logTruth (L.observe i ω))) := by
    funext n ω
    ring
  rw [hEq]
  exact hSum

end Supremum

section Nested

open StatLean.MultipleTesting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma chiSquared_Ioi_pos (r : ℕ) [NeZero r] (B : ℝ) :
    0 < chiSquared r (Ioi B) := by
  let b := max B 0
  have hvol : 0 < (volume : Measure ℝ) (Ioi b) :=
    isOpen_Ioi.measure_pos volume ⟨b + 1, by simp⟩
  have hr : 0 < (r : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (NeZero.pos r)) (by norm_num)
  refine lt_of_lt_of_le ?_ (measure_mono (Ioi_subset_Ioi (le_max_left B 0)))
  change 0 < (volume.withDensity (gammaPDF ((r : ℝ) / 2) (1 / 2))) (Ioi b)
  rw [withDensity_apply _ (measurableSet_Ioi (a := b))]
  contrapose! hvol
  have hd : Measurable (gammaPDF ((r : ℝ) / 2) (1 / 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have ha := (lintegral_eq_zero_iff hd).mp (nonpos_iff_eq_zero.mp hvol)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi, ae_iff] at ha
  apply nonpos_iff_eq_zero.mpr
  refine measure_mono_null ?_ ha
  intro x hx
  have hPos : 0 < x := lt_of_le_of_lt (le_max_right B 0) hx
  exact fun h => (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos hr (by norm_num) hPos)).ne' (h hx)

/-- ECON Theorem 28.7.
For nested true models with a positive dimension difference, a bounded
penalty difference leaves a strictly positive asymptotic probability of
selecting the larger model. -/
theorem theorem_28_7 {S M : Type*} [MeasurableSpace S] (L : ModelLikelihoods Ω M S)
    (m₁ m₂ : M) (_hTrue₁ : m₁ ∈ L.trueModels) (_hTrue₂ : m₂ ∈ L.trueModels)
    (_hNested : ∀ θ₁ : L.Parameter m₁,
      ∃ θ₂ : L.Parameter m₂, L.logLikelihood m₁ θ₁ = L.logLikelihood m₂ θ₂)
    (r : ℕ) [NeZero r] (_hDim : L.dimension m₂ = L.dimension m₁ + r)
    (penalty : ℕ → ℕ → ℝ) (B : ℝ)
    (hBound : ∀ n, penalty n (L.dimension m₂) - penalty n (L.dimension m₁) ≤ B)
    (hWilks : TendstoInDistribution
      (fun n ω => 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω)) atTop id
      (fun _ : ℕ => μ) (chiSquared r)) :
    0 < chiSquared r (Ioi B) ∧
      chiSquared r (Ioi B) ≤ atTop.liminf (fun n =>
        μ {ω | L.criterion penalty n m₂ ω < L.criterion penalty n m₁ ω}) := by
  let R : ℕ → Ω → ℝ := fun n ω => 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω)
  have hPort := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWilks.tendsto
    (isOpen_Ioi (a := B))
  change (chiSquared r).map id (Ioi B) ≤
    atTop.liminf (fun n => μ.map (R n) (Ioi B)) at hPort
  rw [Measure.map_id] at hPort
  have hMap (n : ℕ) : μ.map (R n) (Ioi B) = μ {ω | B < R n ω} :=
    Measure.map_apply_of_aemeasurable (hWilks.forall_aemeasurable n) measurableSet_Ioi
  simp_rw [hMap] at hPort
  refine ⟨chiSquared_Ioi_pos r B, hPort.trans (liminf_le_liminf (Eventually.of_forall ?_))⟩
  intro n
  apply measure_mono
  intro ω hω
  change B < 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω) at hω
  simp only [mem_ofPred_eq, ModelLikelihoods.criterion]
  linarith [hBound n]

/-- ECON Theorem 28.7.
Version with the penalty-difference bound required only eventually (as with
`B = limsup_n (c(n, K₂) - c(n, K₁))` plus any margin). The truth, nesting and
dimension hypotheses of `theorem_28_7` are omitted because they enter only
through the Wilks limit `hWilks`. -/
theorem theorem_28_7_eventually {S M : Type*} [MeasurableSpace S]
    (L : ModelLikelihoods Ω M S) (m₁ m₂ : M) (r : ℕ) [NeZero r]
    (penalty : ℕ → ℕ → ℝ) (B : ℝ)
    (hBound : ∀ᶠ n in atTop, penalty n (L.dimension m₂) - penalty n (L.dimension m₁) ≤ B)
    (hWilks : TendstoInDistribution
      (fun n ω => 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω)) atTop id
      (fun _ : ℕ => μ) (chiSquared r)) :
    0 < chiSquared r (Ioi B) ∧
      chiSquared r (Ioi B) ≤ atTop.liminf (fun n =>
        μ {ω | L.criterion penalty n m₂ ω < L.criterion penalty n m₁ ω}) := by
  let R : ℕ → Ω → ℝ := fun n ω => 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω)
  have hPort := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWilks.tendsto
    (isOpen_Ioi (a := B))
  change (chiSquared r).map id (Ioi B) ≤
    atTop.liminf (fun n => μ.map (R n) (Ioi B)) at hPort
  rw [Measure.map_id] at hPort
  have hMap (n : ℕ) : μ.map (R n) (Ioi B) = μ {ω | B < R n ω} :=
    Measure.map_apply_of_aemeasurable (hWilks.forall_aemeasurable n) measurableSet_Ioi
  simp_rw [hMap] at hPort
  refine ⟨chiSquared_Ioi_pos r B, hPort.trans (liminf_le_liminf ?_)⟩
  filter_upwards [hBound] with n hn
  apply measure_mono
  intro ω hω
  change B < 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω) at hω
  simp only [mem_ofPred_eq, ModelLikelihoods.criterion]
  linarith

/-- ECON Theorem 28.7.
Over-selection in the sense of Definition 28.2: for the two-model candidate set
`{m₁, m₂}` and any minimizer `chosen` of the information criterion,
`liminf P[chosen = m₂] ≥ P[χ²_r > B] > 0`. -/
theorem theorem_28_7_selected {S M : Type*} [MeasurableSpace S]
    (L : ModelLikelihoods Ω M S) (m₁ m₂ : M) (hTwo : ∀ m, m = m₁ ∨ m = m₂)
    (r : ℕ) [NeZero r] (penalty : ℕ → ℕ → ℝ) (B : ℝ)
    (hBound : ∀ᶠ n in atTop, penalty n (L.dimension m₂) - penalty n (L.dimension m₁) ≤ B)
    (hWilks : TendstoInDistribution
      (fun n ω => 2 * (L.maximum n m₂ ω - L.maximum n m₁ ω)) atTop id
      (fun _ : ℕ => μ) (chiSquared r))
    (chosen : ℕ → Ω → M)
    (hMin : ∀ n ω m, L.criterion penalty n (chosen n ω) ω ≤ L.criterion penalty n m ω) :
    0 < chiSquared r (Ioi B) ∧
      chiSquared r (Ioi B) ≤ atTop.liminf (fun n => μ {ω | chosen n ω = m₂}) := by
  obtain ⟨hPos, hLe⟩ := theorem_28_7_eventually L m₁ m₂ r penalty B hBound hWilks
  refine ⟨hPos, hLe.trans (liminf_le_liminf (Eventually.of_forall fun n => measure_mono ?_))⟩
  intro ω hω
  change L.criterion penalty n m₂ ω < L.criterion penalty n m₁ ω at hω
  change chosen n ω = m₂
  rcases hTwo (chosen n ω) with hc | hc
  · exfalso
    have h' := hMin n ω m₂
    rw [hc] at h'
    linarith
  · exact hc

end Nested

end Hansen_METRICS.Ch28
