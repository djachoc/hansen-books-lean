import Hansen_METRICS.Ch23.NLLSPopulation
import Hansen_METRICS.Ch23.NLLSCompletedSample

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

set_option maxHeartbeats 800000 in
/-- ECON Theorem 23.2. Asymptotic normality of the correctly specified nonlinear
least-squares estimator with a vanishing criterion gap and approximate first-order condition. -/
theorem theorem_23_2 {Ξ : Type} {X : Type*} [MeasurableSpace Ξ] [MeasurableSpace X] {k : ℕ}
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {P : Measure (ℝ × X)}
    [IsProbabilityMeasure P] {Z : ℕ → Ξ → ℝ × X}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θ₀ : EuclideanSpace ℝ (Fin k)}
    {m : X → EuclideanSpace ℝ (Fin k) → ℝ}
    (h₁ : Assumption23_1 μ P Z Θ θ₀ m) (h₂ : Assumption23_2 P Θ θ₀ m)
    (θhat : ∀ n, (Fin n → ℝ × X) → EuclideanSpace ℝ (Fin k))
    (hθhat : ∀ n, Measurable (fun ξ => θhat n (fun i : Fin n => Z i ξ)))
    (hmem : ∀ n, ∀ᵐ ξ ∂μ, θhat n (fun i : Fin n => Z i ξ) ∈ Θ)
    {R : ℕ → Ξ → ℝ}
    (hnear : ∀ n, ∀ᵐ ξ ∂μ,
      Hansen_METRICS.Ch22.sampleCriterion Z (fun z θ => (z.1 - m z.2 θ) ^ 2)
          n ξ (θhat n (fun i : Fin n => Z i ξ)) ≤
        Hansen_METRICS.Ch22.sampleCriterion Z (fun z θ => (z.1 - m z.2 θ) ^ 2) n ξ θ₀ + R n ξ)
    (hR : TendstoInMeasure μ R atTop (fun _ => 0))
    (hFOC : TendstoZeroInOuterProbSup μ (fun n ξ j =>
      Real.sqrt n * empiricalAvg
        (fun z => nllsScore m (θhat n (fun i : Fin n => Z i ξ)) z j)
        n (fun i : Fin n => Z i ξ))) :
    WeakConverges
      (fun n => μ.map (fun ξ => Real.sqrt n • (θhat n (fun i : Fin n => Z i ξ) - θ₀)))
      (multivariateGaussian 0
        ((gradientGram P m θ₀)⁻¹ * errorWeightedGram P m θ₀ * (gradientGram P m θ₀)⁻¹)) := by
  have hconsistent := theorem_23_1 h₁ hmem hnear hR
  obtain ⟨S⟩ := exists_nllsLocalScore h₁.measurable_section h₂
  let μc := nllsCompletedMeasure μ
  let Zc (i : ℕ) := nllsOnCompleted μ (Z i)
  have hZa (i : ℕ) : AEMeasurable (Z i) μ := (h₁.ident i).aemeasurable_fst
  have hZc (i : ℕ) : Measurable (Zc i) := nllsOnCompleted_measurable (hZa i)
  have hZi (i : ℕ) : μ.map (Z i) = P := (h₁.ident i).map_eq.trans h₁.law
  have hZlaw (i : ℕ) : μc.map (Zc i) = P := (nllsOnCompleted_map (hZa i)).trans (hZi i)
  have hZident (i : ℕ) : IdentDistrib (Zc i) (Zc 0) μc μc :=
    ⟨(hZc i).aemeasurable, (hZc 0).aemeasurable, (hZlaw i).trans (hZlaw 0).symm⟩
  have hθc (n : ℕ) : Measurable (fun ξ : NLLSCompleted Ξ μ => θhat n (fun i : Fin n => Zc i ξ)) :=
    nllsOnCompleted_measurable (hθhat n).aemeasurable
  have hG : ∀ᵐ ξ ∂μ, ∀ i : ℕ, Z i ξ ∈ S.G := by
    rw [ae_all_iff]
    intro i
    have hh : ∀ᵐ z ∂(μ.map (Z i)), z ∈ S.G := hZi i ▸ S.aeG
    exact ae_of_ae_map (hZa i) hh
  have hFc : TendstoZeroInOuterProbSup μc (fun n ξ j =>
      Real.sqrt n * empiricalAvg
        (Hansen_METRICS.Ch22.coordinateScore S.ψ (θhat n (fun i : Fin n => Zc i ξ)) j)
        n (fun i : Fin n => Zc i ξ)) := by
    intro ε hε
    have hh := hFOC ε hε
    simp only [nlls_outerMeasureStar_eq] at hh ⊢
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
    intro n
    apply measure_mono_ae
    filter_upwards [hG] with ξ hξ
    rintro ⟨j,hj⟩
    let t := θhat n (fun i : Fin n => Z i ξ)
    by_cases ht : t ∈ S.U
    · refine ⟨j,?_⟩
      have heq : empiricalAvg (Hansen_METRICS.Ch22.coordinateScore S.ψ t j)
          n (fun i : Fin n => Z i ξ) =
          empiricalAvg (fun z => nllsScore m t z j) n (fun i : Fin n => Z i ξ) := by
        unfold empiricalAvg
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        change S.ψ t (Z i ξ) j = nllsScore m t (Z i ξ) j
        rw [S.agrees _ (hξ i) _ ht]
      rwa [← heq]
    · exfalso
      have h0 : empiricalAvg (Hansen_METRICS.Ch22.coordinateScore S.ψ t j)
          n (fun i : Fin n => Z i ξ) = 0 := by
        simp [empiricalAvg, Hansen_METRICS.Ch22.coordinateScore, S.outside t ht]
      change ε < |Real.sqrt n * empiricalAvg (Hansen_METRICS.Ch22.coordinateScore S.ψ t j)
        n (fun i : Fin n => Z i ξ)| at hj
      rw [h0, mul_zero, abs_zero] at hj
      exact (not_lt_of_ge hε.le) hj
  let C := (eLpNorm S.B 2 P).toReal
  have hML2 (δ : ℝ) (hδ : 0 < δ) :
      eLpNorm (fun z => δ * S.B z) 2 P ≤ ENNReal.ofReal (C * δ ^ (1 : ℝ)) := by
    change eLpNorm (δ • S.B) 2 P ≤ _
    rw [eLpNorm_const_smul, Real.rpow_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal S.memLpB.eLpNorm_lt_top.ne, ← Real.enorm_eq_ofReal hδ.le, mul_comm]
  have hpop : IsMinOn (Hansen_METRICS.Ch22.populationCriterion P (nllsHalfLoss m)) Θ θ₀ := by
    apply isMinOn_iff.mpr
    intro t ht
    by_cases ht₀ : t = θ₀
    · rw [ht₀]
    · have hi := h₁.identified t ht ht₀
      unfold Hansen_METRICS.Ch22.populationCriterion nllsHalfLoss
      simp only [integral_div]
      exact div_le_div_of_nonneg_right hi.le (by norm_num)
  have hcons : TendstoInMeasure μc (fun n ξ => θhat n (fun i : Fin n => Zc i ξ))
      atTop (fun _ => θ₀) := hconsistent
  have hN := Hansen_METRICS.Ch22.theorem_22_5 P μc Zc hZc
    (nllsOnCompleted_indep hZa h₁.indep) hZident (hZlaw 0)
    Θ θ₀ S.r S.hr (fun _ h => S.parameter_subset (S.ball_subset h))
    (nllsHalfLoss m) S.ψ S.measurableψ (S.memLp_score S.mem_ball_center)
    C 1 ENNReal.toReal_nonneg zero_lt_one (fun _ δ z => δ * S.B z)
    (fun _ _ δ _ => measurable_const.mul S.measurableB)
    (fun t ht δ _ v hv hvt z => (S.score_lipschitz ht hv z).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hvt.le (S.nonnegB z)))
    (fun _ _ δ hδ => hML2 δ hδ)
    (fun _ => S.population_gradient) hpop _ h₂.gram_pos (S.population_hessian h₂)
    θhat hθc hcons hFc
  have hCov : psiCov P (Hansen_METRICS.Ch22.coordinateScore S.ψ) θ₀ = errorWeightedGram P m θ₀ := by
    rw [← nllsScore_cov]
    ext i j
    apply integral_congr_ae
    filter_upwards [S.aeG] with z hz
    simp only [Hansen_METRICS.Ch22.coordinateScore, S.agrees z hz θ₀ (S.ball_subset S.mem_ball_center)]
  rw [hCov] at hN
  have hread (n : ℕ) : μc.map (fun ξ => Real.sqrt n • (θhat n (fun i : Fin n => Zc i ξ) - θ₀)) =
      μ.map (fun ξ => Real.sqrt n • (θhat n (fun i : Fin n => Z i ξ) - θ₀)) :=
    by
      let f (ξ : Ξ) := Real.sqrt n • (θhat n (fun i : Fin n => Z i ξ) - θ₀)
      have hsub : Measurable (fun ξ : Ξ => θhat n (fun i : Fin n => Z i ξ) - θ₀) :=
        (hθhat n).sub_const θ₀
      have hf : Measurable f :=
        (measurable_const).fun_smul hsub
      exact nllsOnCompleted_map (f := f) hf.aemeasurable
  simpa only [hread] using hN

end Hansen_METRICS.Ch23
