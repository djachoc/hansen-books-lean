import Hansen_METRICS.Ch23.ThresholdCompactScore
import Hansen_METRICS.Ch23.ThresholdBrownianScoreLimit
import Hansen_METRICS.Ch23.ThresholdLocalDrift
import Hansen_METRICS.Ch14.ConditionalHistory
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)


/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The moment assumptions of the threshold regression in Result 23.7 imply the
measurability, conditional mean, conditional variance, and fourth-moment
envelope of its scalar marked score. -/
theorem threshold_stated_homoskedastic_mark {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (he₄ : MemLp e 4 P)
    {σ : ℝ}
    (hzero : P[e | MeasurableSpace.comap (fun ω => (x₁ ω, x₂ ω, q ω)) inferInstance] =ᵐ[P] 0)
    (hvar : P[fun ω => (e ω)^2 |
      MeasurableSpace.comap (fun ω => (x₁ ω, x₂ ω, q ω)) inferInstance] =ᵐ[P] fun _ => σ)
    (c : E[k₂]) (D : ℝ → ℝ)
    (hD : P[fun ω => (inner ℝ c (x₂ ω))^2 | MeasurableSpace.comap q inferInstance]
      =ᵐ[P] fun ω => D (q ω))
    (hMark : Integrable (fun ω => ((‖x₁ ω‖ + ‖x₂ ω‖) * e ω)^4) P)
    {Γ : Set ℝ} {K : ℝ}
    (hLoc : ∀ᵐ ω ∂P, q ω ∈ Γ →
      P[fun ω => ((‖x₁ ω‖ + ‖x₂ ω‖) * e ω)^4 | MeasurableSpace.comap q inferInstance] ω ≤ K) :
    let z := fun ω => inner ℝ c (x₂ ω) * e ω
    let H := MeasurableSpace.comap q inferInstance
    @Measurable Ω ℝ mΩ _ z ∧ MemLp z 2 P ∧ Integrable (fun ω => (z ω)^4) P ∧
      P[z | H] =ᵐ[P] 0 ∧
      P[fun ω => (z ω)^2 | H] =ᵐ[P] (fun ω => σ * D (q ω)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, q ω ∈ Γ →
        P[fun ω => (z ω)^4 | H] ω ≤ C := by
  let Cobs (ω : Ω) := (x₁ ω, x₂ ω, q ω)
  let G := MeasurableSpace.comap Cobs inferInstance
  let H := MeasurableSpace.comap q inferInstance
  let _ : MeasurableSpace Ω := mΩ
  let d (ω : Ω) := inner ℝ c (x₂ ω)
  let z (ω : Ω) := d ω * e ω
  let V (ω : Ω) := ((‖x₁ ω‖ + ‖x₂ ω‖) * e ω)^4
  have hCobs : Measurable Cobs := hx₁.prodMk (hx₂.prodMk hq)
  have hObsG : Measurable[G] Cobs := measurable_iff_comap_le.mpr le_rfl
  have hG : G ≤ mΩ := hCobs.comap_le
  have hHG : H ≤ G := ((measurable_snd.comp measurable_snd).comp hObsG).comap_le
  have hLinM : Measurable (fun x : E[k₂] => inner ℝ c x) :=
    (innerSL ℝ c).continuous.measurable
  have hdG : Measurable[G] d := hLinM.comp ((measurable_fst.comp measurable_snd).comp hObsG)
  have hzm : Measurable z := (hdG.mono hG le_rfl).mul he
  have hCmp (ω : Ω) : |z ω| ≤ ‖c‖ * |(‖x₁ ω‖ + ‖x₂ ω‖) * e ω| := by
    have hInner : |d ω| ≤ ‖c‖ * ‖x₂ ω‖ := by
      simpa only [d, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) c (x₂ ω)
    rw [show |z ω| = |d ω| * |e ω| by simp only [z, abs_mul], abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (‖c‖ * ‖x₂ ω‖) * |e ω| := mul_le_mul_of_nonneg_right hInner (abs_nonneg _)
      _ = ‖c‖ * (‖x₂ ω‖ * |e ω|) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (norm_nonneg _)
  have hAbsFour (a : ℝ) : |a|^4 = a^4 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, pow_mul, sq_abs]
  have hFourthDom (ω : Ω) : (z ω)^4 ≤ ‖c‖^4 * V ω := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hCmp ω) 4
    simpa only [mul_pow, hAbsFour, V] using h
  have hDomInt : Integrable (fun ω => ‖c‖^4 * V ω) P := hMark.const_mul _
  have hz₄ : Integrable (fun ω => (z ω)^4) P := by
    apply hDomInt.mono' (hzm.pow_const _).aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (z ω)^4)]
    exact hFourthDom ω
  have hz₂ : MemLp z 2 P := by
    apply (memLp_two_iff_integrable_sq hzm.aestronglyMeasurable).2
    apply ((integrable_const (1 : ℝ)).add hz₄).mono' (hzm.pow_const _).aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (z ω)^2 ≤ 1 + (z ω)^4
    nlinarith only [sq_nonneg ((z ω)^2 - 1/2)]
  have he₂ : MemLp e 2 P := he₄.mono_exponent (by norm_num)
  have hMom := threshold_conditional_score_moments hHG hG hdG
    (he₂.integrable (by norm_num)) he₂.integrable_sq
    (hz₂.integrable (by norm_num)) hz₂.integrable_sq hD hzero hvar
  refine ⟨hzm, hz₂, hz₄, hMom.1, hMom.2, ‖c‖^4 * max K 0, by positivity, ?_⟩
  have hMono := condExp_mono (m := H) hz₄ hDomInt (ae_of_all _ hFourthDom)
  have hScale := condExp_smul (μ := P) (‖c‖^4) V H
  filter_upwards [hMono, hScale, hLoc] with ω ha hb hc hΓ
  have hb' : P[fun ω => ‖c‖^4 * V ω | H] ω = ‖c‖^4 * P[V | H] ω := hb
  rw [hb'] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left ((hc hΓ).trans (le_max_left _ _)) (by positivity))




/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A measurable conditional version which agrees almost surely with a
function continuous at an atomless cutoff can itself be chosen continuous
at that cutoff, with the same cutoff value. -/
theorem threshold_continuous_conditional_version {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {q : Ω → ℝ} {F D : ℝ → ℝ} {γ : ℝ}
    (hF : Measurable F) (hD : ContinuousAt D γ)
    (hAgree : (fun ω => F (q ω)) =ᵐ[μ] fun ω => D (q ω))
    (hAtom : μ {ω | q ω = γ} = 0) :
    ∃ G : ℝ → ℝ, Measurable G ∧ ContinuousAt G γ ∧ G γ = D γ ∧
      (fun ω => G (q ω)) =ᵐ[μ] (fun ω => F (q ω)) := by
  classical
  let δ (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hT : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r hr hNear using fun n : ℕ => Metric.continuousAt_iff.1 hD (δ n) (hδ n)
  let Bad (n : ℕ) := Metric.ball γ (r n) ∩ {t | δ n ≤ dist (F t) (D γ)}
  let S := {γ} ∪ ⋃ n, Bad n
  have hSm : MeasurableSet S := (measurableSet_singleton γ).union
    (MeasurableSet.iUnion fun n => Metric.isOpen_ball.measurableSet.inter
      (measurableSet_le measurable_const (hF.dist measurable_const)))
  let G := S.piecewise (fun _ => D γ) F
  have hGm : Measurable G := measurable_const.piecewise hSm hF
  have hGγ : G γ = D γ := piecewise_eq_of_mem S _ _ (Or.inl rfl)
  have hSae : ∀ᵐ ω ∂μ, q ω ∉ S := by
    have hNo : ∀ᵐ ω ∂μ, q ω ≠ γ := by simpa only [ae_iff, not_not] using hAtom
    filter_upwards [hAgree, hNo] with ω hw hω
    rintro (hSing | hBad)
    · exact hω hSing
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hBad
      have he := hNear n hn.1
      rw [← hw] at he
      exact (not_lt_of_ge hn.2) he
  refine ⟨G, hGm, ?_, hGγ, hSae.mono fun ω hω => piecewise_eq_of_notMem S _ _ hω⟩
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨n, hn⟩ := (hT.eventually (Iio_mem_nhds hε)).exists
  refine ⟨r n, hr n, fun x hx => ?_⟩
  rw [hGγ]
  by_cases hxs : x ∈ S
  · rw [show G x = D γ from piecewise_eq_of_mem S _ _ hxs, dist_self]
    exact hε
  · rw [show G x = F x from piecewise_eq_of_notMem S _ _ hxs]
    have hsmall : dist (F x) (D γ) < δ n := by
      apply lt_of_not_ge
      intro hb
      exact hxs (Or.inr (mem_iUnion.2 ⟨n, hx, hb⟩))
    exact hsmall.trans hn


/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Transfer the marked-score moments from the sample space to its
observation law, keeping a version of the conditional variance continuous
at the cutoff even if the original function is given only there. -/
theorem threshold_observation_score_law {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : Ξ → Ω) (hX : MeasurePreserving X μ P) (q z : Ω → ℝ)
    (hq : Measurable q) (hz : Measurable z)
    (h₂ : MemLp (z ∘ X) 2 μ) (h₄ : Integrable (fun ξ => (z (X ξ))^4) μ)
    {D : ℝ → ℝ} {γ : ℝ} (hD : ContinuousAt D γ)
    (hAtom : μ {ξ | q (X ξ) = γ} = 0)
    (hZero : μ[z ∘ X | MeasurableSpace.comap (q ∘ X) inferInstance] =ᵐ[μ] 0)
    (hVar : μ[fun ξ => (z (X ξ))^2 | MeasurableSpace.comap (q ∘ X) inferInstance]
      =ᵐ[μ] fun ξ => D (q (X ξ)))
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) {K : ℝ}
    (hFourth : ∀ᵐ ξ ∂μ, q (X ξ) ∈ Γ →
      μ[fun ξ => (z (X ξ))^4 | MeasurableSpace.comap (q ∘ X) inferInstance] ξ ≤ K) :
    ∃ D' : ℝ → ℝ, Measurable D' ∧ ContinuousAt D' γ ∧ D' γ = D γ ∧
      MemLp z 2 P ∧ Integrable (fun x => (z x)^4) P ∧
      P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0 ∧
      P[fun x => (z x)^2 | MeasurableSpace.comap q inferInstance] =ᵐ[P] (fun x => D' (q x)) ∧
      (∀ᵐ x ∂P, q x ∈ Γ → P[fun x => (z x)^4 | MeasurableSpace.comap q inferInstance] x ≤ K) := by
  let H := MeasurableSpace.comap q inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := hq.comap_le
  have hMem : MemLp z 2 P := by
    rw [← hX.map_eq]
    exact (memLp_map_measure_iff hz.aestronglyMeasurable hX.measurable.aemeasurable).2 h₂
  have hInt4 : Integrable (fun x => (z x)^4) P := by
    rw [← hX.map_eq]
    exact (integrable_map_measure (hz.pow_const 4).aestronglyMeasurable hX.measurable.aemeasurable).2 h₄
  have hMap {p : Ω → Prop} (hp : MeasurableSet {x | p x}) :
      (∀ᵐ x ∂P, p x) ↔ ∀ᵐ ξ ∂μ, p (X ξ) := by
    rw [← hX.map_eq]
    exact ae_map_iff hX.measurable.aemeasurable hp
  have hPull {u : Ω → ℝ} (hu : Integrable u P) :
      μ[u ∘ X | MeasurableSpace.comap (q ∘ X) inferInstance] =ᵐ[μ] P[u | H] ∘ X := by
    rw [← MeasurableSpace.comap_comp]
    exact Hansen_METRICS.Ch14.condExp_comp_measurePreserving_history hX hH hu
  have hCE (u : Ω → ℝ) : Measurable (P[u | H]) := by
    have hm : Measurable[H] (P[u | H]) := stronglyMeasurable_condExp.measurable
    exact hm.mono hH le_rfl
  let V : Ω → ℝ := fun x => (z x)^2
  let W : Ω → ℝ := fun x => (z x)^4
  have hVmeas : Measurable[H] (P[V | H]) := stronglyMeasurable_condExp.measurable
  obtain ⟨F, hFm, hFactor⟩ := hVmeas.exists_eq_measurable_comp
  have hEq : (fun ξ => F (q (X ξ))) =ᵐ[μ] fun ξ => D (q (X ξ)) := by
    have hp := (hPull hMem.integrable_sq).symm.trans hVar
    filter_upwards [hp] with ξ hξ
    exact (congrFun hFactor (X ξ)).symm.trans hξ
  obtain ⟨D', hD'm, hD'c, hD'γ, hD'E⟩ :=
    threshold_continuous_conditional_version hFm hD hEq hAtom
  refine ⟨D', hD'm, hD'c, hD'γ, hMem, hInt4, ?_, ?_, ?_⟩
  · apply (hMap (measurableSet_eq_fun (hCE z) measurable_const)).2
    exact (hPull (hMem.integrable (by norm_num))).symm.trans hZero
  · apply (hMap (measurableSet_eq_fun (hCE V) (hD'm.comp hq))).2
    filter_upwards [hD'E] with ξ hξ
    exact (congrFun hFactor (X ξ)).trans hξ.symm
  · have hGood : MeasurableSet {x | q x ∈ Γ → P[W | H] x ≤ K} := by
      rw [show {x | q x ∈ Γ → P[W | H] x ≤ K} = (q ⁻¹' Γ)ᶜ ∪ {x | P[W | H] x ≤ K} by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]]
      exact (hq hΓ).compl.union (measurableSet_le (hCE W) measurable_const)
    apply (hMap hGood).2
    filter_upwards [hPull hInt4, hFourth] with ξ hξ hℓ hΓξ
    exact hξ.symm.le.trans (hℓ hΓξ)




/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Cutoff bandwidth for a local effect of order n^(-α).
The zeroth row is assigned the same bandwidth as the first. -/
def thresholdLocalBandwidth (α : ℝ) (n : ℕ) : ℝ :=
  ((max n 1 : ℕ) : ℝ) ^ (2*α-1)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The cutoff bandwidth is positive at every sample size. -/
theorem thresholdLocalBandwidth_pos (α : ℝ) (n : ℕ) :
    0 < thresholdLocalBandwidth α n := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (show 0 < max n 1 by omega)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The cutoff range shrinks while its effective sample size diverges. -/
theorem thresholdLocalBandwidth_limits {α : ℝ} (hα : 0 < α) (hα₂ : α < 1/2) :
    Tendsto (thresholdLocalBandwidth α) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * thresholdLocalBandwidth α n) atTop atTop := by
  have hEq : ∀ᶠ n in atTop, thresholdLocalBandwidth α n = (n : ℝ) ^ (2*α-1) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [thresholdLocalBandwidth, max_eq_left (by omega : 1 ≤ n)]
  constructor
  · have hNeg : 0 < 1-2*α := by linarith
    have h := (tendsto_rpow_neg_atTop hNeg).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    have h' : Tendsto (fun n : ℕ => (n : ℝ) ^ (2*α-1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using h
    exact h'.congr' (hEq.mono fun _ hn => hn.symm)
  · have ht := (tendsto_rpow_atTop (show 0 < 2*α by positivity)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    refine ht.congr' ?_
    filter_upwards [hEq, eventually_gt_atTop (0 : ℕ)] with n he hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    change (n : ℝ) ^ (2*α) = (n : ℝ) * thresholdLocalBandwidth α n
    calc
      (n : ℝ) ^ (2*α) = (n : ℝ) ^ (1+(2*α-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hnR, Real.rpow_one, he]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). At the local scale, the deterministic drift and signed score both
have unit normalization under the book's local effect. -/
theorem threshold_local_effect_scale (α : ℝ) {n : ℕ} (hn : 0 < n) :
    ((n : ℝ)^(-α))^2 * ((n : ℝ) * thresholdLocalBandwidth α n) = 1 ∧
      (n : ℝ)^(-α) * Real.sqrt ((n : ℝ) * thresholdLocalBandwidth α n) = 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ : 0 < (n : ℝ)^(-α) := Real.rpow_pos_of_pos hnR _
  have hB : 0 < (n : ℝ) * thresholdLocalBandwidth α n :=
    mul_pos hnR (thresholdLocalBandwidth_pos α n)
  have h1 : ((n : ℝ)^(-α))^2 * ((n : ℝ) * thresholdLocalBandwidth α n) = 1 := by
    have hBand : (n : ℝ) * thresholdLocalBandwidth α n = (n : ℝ)^(2*α) := by
      rw [thresholdLocalBandwidth, max_eq_left (by omega : 1 ≤ n)]
      calc
        _ = (n : ℝ)^(1 : ℝ) * (n : ℝ)^(2*α-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hnR]; congr 1; ring
    rw [hBand, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le, ← Real.rpow_add hnR]
    rw [show -α * ((2 : ℕ) : ℝ) + 2*α = 0 by push_cast; ring, Real.rpow_zero]
  refine ⟨h1, ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).1
  rw [mul_pow, Real.sq_sqrt hB.le, h1, one_pow]


set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The marked threshold score appearing in Result 23.7 converges on a
compact local cutoff range to the scaled Brownian path. This uses the
iid sampling, conditional moments, density, and local effect of Result 23.7. -/
theorem threshold_stated_compact_brownian_score_limit {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (σ : ℝ) (hσ : 0 < σ)
    (hmean : μ[e 0 | MeasurableSpace.comap (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance]
      =ᵐ[μ] 0)
    (hvar : μ[fun ξ => (e 0 ξ)^2 | MeasurableSpace.comap
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance] =ᵐ[μ] fun _ => σ)
    (he₄ : MemLp (e 0) 4 μ)
    (hMark : Integrable (fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖)*e 0 ξ)^4) μ)
    {γ : ℝ} {Γ : Set ℝ} (hΓ : IsCompact Γ) (hγ : γ ∈ interior Γ)
    (hLoc : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
      μ[fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖)*e 0 ξ)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K)
    (f D : ℝ → ℝ) (hfm : Measurable f) (hfc : ContinuousAt f γ) (hfPos : 0 < f γ)
    (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hDc : ContinuousAt D γ) (hDPos : 0 < D γ)
    (c : E[k₂]) (hD : μ[fun ξ => (inner ℝ c (x₂ 0 ξ))^2 | MeasurableSpace.comap (q 0) inferInstance]
        =ᵐ[μ] fun ξ => D (q 0 ξ))
    {α : ℝ} (hα : 0 < α) (hα₂ : α < 1/2)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W ν) {lo hi : ℝ} (hRange : lo ≤ hi) :
    let X (i : ℕ) (ξ : Ξ) := (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)
    let Q := μ.map (X 0)
    let q' (x : E[k₁] × E[k₂] × ℝ × ℝ) := x.2.2.1
    let z' (x : E[k₁] × E[k₂] × ℝ × ℝ) := inner ℝ c x.2.1 * x.2.2.2
    ∃ (Y : ℕ → Ξ → LinfT (Icc lo hi)) (G : Ω → LinfT (Icc lo hi)),
      (∀ n ξ t, Y n ξ t = empiricalProcess Q n (fun i : Fin n => X i.val ξ)
        (thresholdLocalScore q' z' γ (thresholdLocalBandwidth α n) lo t.val)) ∧
      AEMeasurable G ν ∧
      (∀ᵐ ω ∂ν, ∀ t : Icc lo hi, G ω t =
        Real.sqrt (f γ * (σ * D γ)) * W (Real.toNNReal (t.val-lo)) ω) ∧
      WeakConvergesOuter (fun _ => μ) Y (ν.map G) := by
  let X (i : ℕ) (ξ : Ξ) := (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)
  let Q := μ.map (X 0)
  let q' (x : E[k₁] × E[k₂] × ℝ × ℝ) := x.2.2.1
  let z' (x : E[k₁] × E[k₂] × ℝ × ℝ) := inner ℝ c x.2.1 * x.2.2.2
  have hX (i : ℕ) : Measurable (X i) := (hx₁ i).prodMk ((hx₂ i).prodMk ((hq i).prodMk (he i)))
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hX0 : MeasurePreserving (X 0) μ Q := ⟨hX 0, rfl⟩
  have hq' : Measurable q' := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hz' : Measurable z' := by
    have hm : Measurable (fun y : E[k₂] => inner ℝ c y) := (innerSL ℝ c).continuous.measurable
    exact (hm.comp (measurable_fst.comp measurable_snd)).mul
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  obtain ⟨K, hK⟩ := hLoc
  obtain ⟨_, hz₂, hz₄, hzmean, hzvar, J, hJ, hJloc⟩ :=
    threshold_stated_homoskedastic_mark (x₁ 0) (x₂ 0) (q 0) (e 0) (hx₁ 0) (hx₂ 0) (hq 0) (he 0)
      he₄ hmean hvar c D hD hMark hK
  have hAtom : μ {ξ | q' (X 0 ξ) = γ} = 0 := by
    change μ ((q 0) ⁻¹' {γ}) = 0
    have hr : volume.restrict ({γ} : Set ℝ) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_singleton γ)
    rw [← Measure.map_apply (hq 0) (measurableSet_singleton _), hDensity,
      withDensity_apply _ (measurableSet_singleton _), hr, lintegral_zero_measure]
  obtain ⟨D', _, hD'c, hD'γ, hzQ₂, hzQ₄, hzero, hvar', hloc'⟩ :=
    threshold_observation_score_law (X 0) hX0 q' z' hq' hz' hz₂ hz₄
      (continuousAt_const.mul hDc) hAtom hzmean hzvar hΓ.measurableSet hJloc
  have hDensityQ : Q.map q' = volume.withDensity (fun t => ENNReal.ofReal (f t)) := by
    change (μ.map (X 0)).map q' = _
    rw [Measure.map_map hq' (hX 0)]
    exact hDensity
  obtain ⟨hh0, hnT⟩ := thresholdLocalBandwidth_limits hα hα₂
  obtain ⟨Y, hr, hAEC, hFDD⟩ := threshold_compact_score_process Q μ X hX hind hid rfl
    hq' hz' hzQ₂ hzQ₄ hzero hfm hDensityQ hvar' hRange hfc hfPos.le hD'c
    (mem_interior_iff_mem_nhds.1 hγ) hJ hloc' (thresholdLocalBandwidth_pos α) hh0 hnT
  have hScale : 0 ≤ f γ * D' γ := by
    rw [hD'γ, Pi.mul_apply]
    exact mul_nonneg hfPos.le (mul_nonneg hσ.le hDPos.le)
  have hFDD' : FDDConverges (fun _ => μ) Y (fun s t => (min s.val t.val-lo)*(f γ * D' γ)) := by
    intro j t
    simpa only [mul_assoc] using hFDD t
  obtain ⟨G, hm, hG, hWeak⟩ := threshold_compact_score_brownian_limit μ ν hW lo hi (f γ * D' γ) hScale Y hAEC hFDD'
  exact ⟨Y, G, hr, hm, by simpa only [hD'γ, Pi.mul_apply] using hG, hWeak⟩

end Hansen_METRICS.Ch23
