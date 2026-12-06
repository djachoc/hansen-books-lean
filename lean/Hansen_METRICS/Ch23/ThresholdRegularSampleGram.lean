import Hansen_METRICS.Ch23.ThresholdSampleGram
import Hansen_METRICS.Ch23.ThresholdGramNeighborhood

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Uniform Gram convergence and population rank give uniformly positive
definite sample Grams and a bounded normalized inverse, with probability
tending to one. -/
theorem threshold_sample_gram_regular {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) {Γ : Set ℝ} (hΓ : IsCompact Γ)
    (hPos : ∀ t ∈ Γ, (Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q t)).PosDef) :
    let D (n : ℕ) (ξ : Ξ) (t : ℝ) := thresholdDesign (n := n)
      (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) t
    ∃ C ≥ 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Γ, ¬(((D n ξ t)ᵀ * D n ξ t).PosDef ∧
        ‖(((n : ℝ)⁻¹ • ((D n ξ t)ᵀ * D n ξ t))⁻¹)‖ ≤ C)}) atTop (𝓝 0) := by
  let D (n : ℕ) (ξ : Ξ) (t : ℝ) := thresholdDesign (n := n)
    (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) t
  let G (t : ℝ) := Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q t)
  have hG := threshold_population_gram_continuous x₁ x₂ q hq hNoAtom
    (threshold_euclidean_coordinate_memLp hx₁ (h₁.mono_exponent (by norm_num)))
    (threshold_euclidean_coordinate_memLp hx₂ (h₂.mono_exponent (by norm_num)))
  obtain ⟨d, hd, C, hM⟩ := thresholdGram_compact_invertible (hΓ.image hG)
    (fun Q hQ => by obtain ⟨t, ht, rfl⟩ := hQ; exact hPos t ht)
  obtain ⟨a, b, hI⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨hΓ.bddBelow, hΓ.bddAbove⟩
  have hW := threshold_sample_gram_uniform_wlln X hind hid hLaw x₁ x₂ q
    hx₁ hx₂ hq h₁ h₂ hNoAtom a b d hd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro ξ ⟨t, ht, hBad⟩
  refine ⟨t, hI ht, ?_⟩
  apply le_of_not_gt
  intro hdist
  let S := (n : ℝ)⁻¹ • ((D n ξ t)ᵀ * D n ξ t)
  have hDist : dist S (G t) < d := by
    rw [dist_eq_norm]
    exact hdist
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hG₀ : ((D n ξ t)ᵀ * D n ξ t).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (D n ξ t)
  have hS₀ : S.PosSemidef := hG₀.smul (inv_nonneg.mpr hn'.le)
  obtain ⟨hSP, hInv⟩ := hM (G t) (mem_image_of_mem G ht) S hDist hS₀
  apply hBad
  refine ⟨?_, hInv.trans (le_max_left _ _)⟩
  have hP := hSP.smul hn'
  change ((n : ℝ) • ((n : ℝ)⁻¹ • ((D n ξ t)ᵀ * D n ξ t))).PosDef at hP
  rwa [smul_smul, mul_inv_cancel₀ hn'.ne', one_smul] at hP

end Hansen_METRICS.Ch23
