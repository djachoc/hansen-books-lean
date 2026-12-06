import Hansen_METRICS.Ch23.ThresholdRegularSampleGram
import Hansen_METRICS.Ch23.ThresholdUniformNoiseTail
import Hansen_METRICS.Ch23.ThresholdGainBounds

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). At the true cutoff, the sample average squared residual is the
sample average squared error minus the normalized projection gain. -/
theorem threshold_trueCutoff_loss_eq {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y e : ℕ → ℝ)
    (γ : ℝ) (a : E[k₁]) (c : E[k₂])
    (hy : ∀ i, y i = thresholdFit a c (x₁ i) (x₂ i) (q i) γ + e i)
    (hG : ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ * thresholdDesign x₁ x₂ q γ).PosDef) :
    profiledThresholdLoss n x₁ x₂ q y γ =
      empiricalAvg (fun e : ℝ => e^2) n (fun i => e i) -
      (n : ℝ)⁻¹ * thresholdProjectionGain (thresholdDesign (n := n) x₁ x₂ q γ) (fun i => e i) := by
  let X := thresholdDesign (n := n) x₁ x₂ q γ
  let E : Fin n → ℝ := fun i => e i
  have hY : (fun i : Fin n => y i) = X *ᵥ thresholdCoefficients (a,c) + E := by
    funext i
    change y i = (X *ᵥ thresholdCoefficients (a,c)) i + e i
    rw [thresholdDesign_mulVec]
    exact hy i
  rw [profiledThresholdLoss_eq_sse x₁ x₂ q y γ hG, hY,
    thresholdProfileSSE_eq_residual_sub_gain hG, mul_sub, empiricalAvg, dotProduct]
  simp only [E, pow_two]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The true-cutoff profiled loss estimates the error second moment.
The sample projection gain is negligible after dividing by sample size. -/
theorem threshold_trueCutoff_loss_consistent {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) (he₄ : MemLp e 4 P)
    (hNoAtom : ∀ t, P {ω | q ω = t} = 0) (γ : ℝ)
    (hRank : (Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)).PosDef)
    (hOrth : ∀ t, Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) e = 0)
    {σ : ℝ} (hVar : ∫ ω, (e ω)^2 ∂P = σ)
    (a : E[k₁]) (c : ℕ → E[k₂]) (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ n i ξ, y n i ξ = thresholdFit a (c n) (x₁ (X i ξ)) (x₂ (X i ξ))
      (q (X i ξ)) γ + e (X i ξ)) :
    TendstoInMeasure μ (fun n ξ => profiledThresholdLoss n
      (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) (fun i => y n i ξ) γ)
      atTop (fun _ => σ) := by
  let D (n : ℕ) (ξ : Ξ) := thresholdDesign (n := n) (fun i => x₁ (X i ξ))
    (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) γ
  let F (n : ℕ) (ξ : Ξ) := profiledThresholdLoss n (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ))
    (fun i => q (X i ξ)) (fun i => y n i ξ) γ
  let V (n : ℕ) (ξ : Ξ) := empiricalAvg (fun ω => (e ω)^2) n (fun i : Fin n => X i.val ξ)
  let u (n : ℕ) (ξ : Ξ) := (Real.sqrt n)⁻¹ • ((D n ξ)ᵀ *ᵥ fun i : Fin n => e (X i.val ξ))
  let G (n : ℕ) (ξ : Ξ) := (n : ℝ)⁻¹ • ((D n ξ)ᵀ * D n ξ)
  have hHas : HasLaw (X 0) P μ := ⟨(hX 0).aemeasurable, hLaw⟩
  obtain ⟨C,hC,hGram⟩ := threshold_sample_gram_regular X hind hid hHas x₁ x₂ q
    hx₁ hx₂ hq h₁ h₂ hNoAtom (isCompact_singleton (x := γ)) (by
      intro t ht
      have h : t = γ := ht
      rwa [h])
  let bG (n : ℕ) := {ξ | ¬(((D n ξ)ᵀ * D n ξ).PosDef ∧ ‖(G n ξ)⁻¹‖ ≤ C)}
  have hGlim : Tendsto (fun n => μ.real (bG n)) atTop (𝓝 0) := by
    simpa [bG, D, G] using hGram
  obtain ⟨K,hK,hTail⟩ := threshold_uniform_noise_score_tail X hX hind hid hLaw x₁ x₂ q e
    hx₁ hx₂ hq he h₁ h₂ he₄ hOrth (le_refl γ)
  let _ := nlls_holder_four_four_two
  have he₂₄ : MemLp (fun ω => (e ω)^2) 2 P := by
    have hp : MemLp (e*e) 2 P := he₄.mul he₄
    convert hp using 1
    funext ω
    exact pow_two _
  have hVlim : TendstoInMeasure μ V atTop (fun _ => σ) := by
    simpa only [V, hVar] using threshold_sample_mark_wlln X hind hid hHas
      (he.pow_const 2) he₂₄
  rw [tendstoInMeasure_iff_measureReal_dist] at hVlim ⊢
  intro ε hε
  refine Metric.tendsto_atTop.2 fun θ hθ => ?_
  let A := max 1 (4*K.toReal/θ)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let bS (n : ℕ) := {ξ | A ≤ ‖u n ξ‖}
  have hTail' (n : ℕ) : μ.real (bS n) ≤ θ/4 := by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
      (ENNReal.toReal_ofReal (by positivity : 0 ≤ θ/4))
    refine (measure_mono (fun ξ hξ => ?_)).trans ((hTail n hA).trans ?_)
    · exact ⟨γ, ⟨le_rfl, le_rfl⟩, hξ⟩
    · rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_div_of_pos hA]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hA).2
      have hu := (div_le_iff₀ hθ).1 (le_max_right 1 (4*K.toReal/θ))
      linarith only [hu]
  let C₁ := ((k₁+k₂ : ℕ) : ℝ)^2*C*A^2
  have hSize : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * C₁ < ε/2 := by
    have hlim := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const C₁
    simp only [zero_mul] at hlim
    exact hlim.eventually (Iio_mem_nhds (half_pos hε))
  have hVE := (hVlim (ε/2) (half_pos hε)).eventually (Iio_mem_nhds (show 0 < θ/4 by positivity))
  have hGE := hGlim.eventually (Iio_mem_nhds (show 0 < θ/4 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℕ)).and (hSize.and (hVE.and hGE)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn₀,hSize',hVsmall,hGsmall⟩ := hN n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
  let bV := {ξ | ε/2 ≤ dist (V n ξ) σ}
  have hCover : {ξ | ε ≤ dist (F n ξ) σ} ⊆ bG n ∪ (bS n ∪ bV) := by
    intro ξ hξ
    by_contra hbad
    have hGood : ((D n ξ)ᵀ * D n ξ).PosDef ∧ ‖(G n ξ)⁻¹‖ ≤ C := by
      by_contra h
      exact hbad (Or.inl h)
    have hu : ‖u n ξ‖ ≤ A := (lt_of_not_ge fun h => hbad (Or.inr (Or.inl h))).le
    have hV : dist (V n ξ) σ < ε/2 := lt_of_not_ge fun h => hbad (Or.inr (Or.inr h))
    have hFit := threshold_trueCutoff_loss_eq (n := n) (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ))
      (fun i => q (X i ξ)) (fun i => y n i ξ) (fun i => e (X i ξ)) γ a (c n)
      (fun i => hy n i ξ) hGood.1
    rw [thresholdProjectionGain_scaled hGood.1 _ hn'] at hFit
    change F n ξ = V n ξ - (n : ℝ)⁻¹ * thresholdGramScoreGain (G n ξ) (u n ξ) at hFit
    have hGain := thresholdGramScoreGain_abs_le (G n ξ) (u n ξ)
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hGain
    have hGain' : |thresholdGramScoreGain (G n ξ) (u n ξ)| ≤ C₁ := hGain.trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left hGood.2 (sq_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (by positivity)
    have hDiff : dist (F n ξ) (V n ξ) < ε/2 := by
      rw [Real.dist_eq,hFit,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
      exact (mul_le_mul_of_nonneg_left hGain' (by positivity)).trans_lt hSize'
    change ε ≤ dist (F n ξ) σ at hξ
    linarith only [hξ,hV,hDiff,dist_triangle (F n ξ) (V n ξ) σ]
  have hMass := measureReal_mono (μ := μ) hCover (measure_ne_top μ _)
  have hGUnion := measureReal_union_le (μ := μ) (bG n) (bS n ∪ bV)
  have hSVUnion := measureReal_union_le (μ := μ) (bS n) bV
  change dist (μ.real {ξ | ε ≤ dist (F n ξ) σ}) 0 < θ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith only [hMass,hGUnion,hSVUnion,hVsmall,hGsmall,hTail' n,hθ]

end Hansen_METRICS.Ch23
