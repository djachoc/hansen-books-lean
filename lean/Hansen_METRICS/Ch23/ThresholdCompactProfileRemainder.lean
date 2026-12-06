import Hansen_METRICS.Ch23.ThresholdLocalErrorScore
import Hansen_METRICS.Ch23.ThresholdCompactSampleTerms
import Hansen_METRICS.Ch23.ThresholdCompactGain

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The quadratic profiling adjustment changes negligibly on each
compact local cutoff range. The true-cutoff error score is allowed to
remain random and only needs to be bounded in probability. -/
theorem threshold_compact_profile_remainder_vanish {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) (he₄ : MemLp e 4 P)
    (hAtom : ∀ t, P {ω | q ω = t} = 0) (γ : ℝ) (c : E[k₂])
    (hRank : (Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)).PosDef)
    (hMean : ∀ t, Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) e = 0)
    {lo hi : ℝ} (hI : (0 : ℝ) ∈ Icc lo hi)
    (h d : ℕ → ℝ) (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ)*h n) atTop atTop)
    (hd : ∀ n > 0, 0 < d n)
    (hScale : ∀ (n : ℕ), 0 < n → (n : ℝ)*(d n)^2*h n = 1)
    {C : ℝ} (hC : 0 < C) :
    let w := fun ω => (‖x₁ ω‖+‖x₂ ω‖) * |inner ℝ c (x₂ ω)|
    let B (n : ℕ) := thresholdLocalBin q γ (h n) lo hi
    let S (n : ℕ) (ξ : Ξ) (t : ℝ) := thresholdDesign (n := n) (fun i => x₁ (X i ξ))
      (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) t
    let G (n : ℕ) (ξ : Ξ) (t : ℝ) := (n : ℝ)⁻¹ • ((S n ξ t)ᵀ * S n ξ t)
    let u (n : ℕ) (ξ : Ξ) (t : ℝ) (v : Fin n → ℝ) :=
      (Real.sqrt n)⁻¹ • ((S n ξ t)ᵀ *ᵥ v)
    let E (n : ℕ) (ξ : Ξ) := fun i : Fin n => e (X i.val ξ)
    let r (n : ℕ) (ξ : Ξ) (t : ℝ) :=
      thresholdMismatch (n := n) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) γ t c (d n)
    MemLp w 2 P →
    (∀ᶠ n in atTop, (∫ ω in B n, w ω ∂P) ≤ C*h n ∧ (∫ ω in B n, (w ω)^2 ∂P) ≤ C*h n) →
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t : Icc lo hi, ε ≤
      |thresholdGramScoreGain (G n ξ (γ+h n*t.val)) (u n ξ (γ+h n*t.val) (E n ξ+r n ξ (γ+h n*t.val))) -
        thresholdGramScoreGain (G n ξ γ) (u n ξ γ (E n ξ))|}) atTop (𝓝 0) := by
  dsimp only
  intro hw hMom
  let T := Icc lo hi
  let t₀ : T := ⟨0,hI⟩
  let S (n : ℕ) (ξ : Ξ) (t : ℝ) := thresholdDesign (n := n) (fun i => x₁ (X i ξ))
    (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) t
  let G (n : ℕ) (ξ : Ξ) (t : ℝ) := (n : ℝ)⁻¹ • ((S n ξ t)ᵀ * S n ξ t)
  let u (n : ℕ) (ξ : Ξ) (t : ℝ) (v : Fin n → ℝ) :=
    (Real.sqrt n)⁻¹ • ((S n ξ t)ᵀ *ᵥ v)
  let E (n : ℕ) (ξ : Ξ) := fun i : Fin n => e (X i.val ξ)
  let r (n : ℕ) (ξ : Ξ) (t : ℝ) :=
    thresholdMismatch (n := n) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) γ t c (d n)
  let s (n : ℕ) (t : T) := γ+h n*t.val
  let u₀ (n : ℕ) (ξ : Ξ) := u n ξ γ (E n ξ)
  let V (n : ℕ) (ξ : Ξ) (t : T) := u n ξ (s n t) (E n ξ + r n ξ (s n t))
  let Q := Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)
  have hQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 hRank.isUnit
  have hHas : HasLaw (X 0) P μ := ⟨(hX 0).aemeasurable,hLaw⟩
  obtain ⟨K,hK,hTail⟩ := threshold_uniform_noise_score_tail X hX hind hid hLaw x₁ x₂ q e
    hx₁ hx₂ hq he h₁ h₂ he₄ hMean (le_refl γ)
  have hBase : IsBoundedInProb (fun _ => μ) u₀ := by
    intro ε hε
    let A := max 1 (K.toReal/ε)
    have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨A, fun n => ?_⟩
    have hBound : μ.real {ξ | A ≤ ‖u₀ n ξ‖} ≤ ε := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hε.le)
      refine (measure_mono (fun ξ hξ => ?_)).trans ((hTail n hA).trans ?_)
      · exact ⟨γ, ⟨le_rfl,le_rfl⟩, hξ⟩
      · rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_div_of_pos hA]
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ hA).2
        have h := (div_le_iff₀ hε).1 (le_max_right 1 (K.toReal/ε))
        linarith only [h]
    exact (measureReal_mono (fun ξ hξ => (show A < ‖u₀ n ξ‖ from hξ).le)).trans hBound
  have hG := threshold_compact_sample_gram_uniform X hind hid hHas x₁ x₂ q
    hx₁ hx₂ hq h₁ h₂ hAtom γ lo hi h hh h0
  have hError := threshold_local_error_score_difference_vanish X hX hind hid hLaw
    x₁ x₂ q e hx₂ hq he h₂ he₄ hMean γ (hAtom γ) hI h hh h0
  have hR := threshold_compact_mismatch_score_vanish X hX hind hid hLaw x₁ x₂ q hq c γ hI
    h d hh h0 hnh hd hScale hC hw hMom
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => μ.real {ξ | ∃ t : T, ε ≤ dist (V n ξ t) (u₀ n ξ)}) atTop (𝓝 0) := by
    let b₁ (n : ℕ) := {ξ | ∃ t : T, ε/2 ≤ ‖u n ξ (s n t) (E n ξ) - u₀ n ξ‖}
    let b₂ (n : ℕ) := {ξ | ∃ t : T, ε/2 ≤ ‖u n ξ (s n t) (r n ξ (s n t))‖}
    have h₁' : Tendsto (fun n => μ.real (b₁ n)) atTop (𝓝 0) := hError _ (half_pos hε)
    have h₂' : Tendsto (fun n => μ.real (b₂ n)) atTop (𝓝 0) := hR _ (half_pos hε)
    have hSum : Tendsto (fun n => μ.real (b₁ n) + μ.real (b₂ n)) atTop (𝓝 0) := by
      simpa only [zero_add] using h₁'.add h₂'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
    have hSub : {ξ | ∃ t : T, ε ≤ dist (V n ξ t) (u₀ n ξ)} ⊆ b₁ n ∪ b₂ n := by
      rintro ξ ⟨t,ht⟩
      by_contra hNo
      have h₁'' : ‖u n ξ (s n t) (E n ξ) - u₀ n ξ‖ < ε/2 :=
        lt_of_not_ge fun h => hNo (Or.inl ⟨t,h⟩)
      have h₂'' : ‖u n ξ (s n t) (r n ξ (s n t))‖ < ε/2 :=
        lt_of_not_ge fun h => hNo (Or.inr ⟨t,h⟩)
      have hlin : V n ξ t - u₀ n ξ =
          (u n ξ (s n t) (E n ξ) - u₀ n ξ) + u n ξ (s n t) (r n ξ (s n t)) := by
        simp only [V,u,Matrix.mulVec_add,smul_add]
        abel
      rw [dist_eq_norm,hlin] at ht
      linarith only [ht,h₁'',h₂'',norm_add_le (u n ξ (s n t) (E n ξ)-u₀ n ξ) (u n ξ (s n t) (r n ξ (s n t)))]
    exact (measureReal_mono hSub).trans (measureReal_union_le _ _)
  have hlim := threshold_compact_gain_difference_vanish (fun n ξ t => G n ξ (s n t))
    V u₀ t₀ hQ hBase hG hUniform
  have ht₀ (n : ℕ) : s n t₀ = γ := by simp [s,t₀]
  simpa only [ht₀] using hlim

end Hansen_METRICS.Ch23
