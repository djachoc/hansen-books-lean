import Hansen_METRICS.Ch23.ThresholdGlobalProfile
import Hansen_METRICS.Ch23.ThresholdGramNeighborhood
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem thresholdGramScoreGain_stable_compact {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    {K : Set (Matrix κ κ ℝ × (κ → ℝ))} (hK : IsCompact K)
    (hPos : ∀ p ∈ K, p.1.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ r : Matrix κ κ ℝ × (κ → ℝ), dist r p < δ →
      |thresholdGramScoreGain r.1 r.2 - thresholdGramScoreGain p.1 p.2| < ε := by
  let U : Set (Matrix κ κ ℝ × (κ → ℝ)) := {p | p.1.det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_fst.matrix_det) continuous_const
  have hSub : K ⊆ U := fun p hp => (Matrix.isUnit_iff_isUnit_det _).mp (hPos p hp).isUnit |>.ne_zero
  obtain ⟨a, ha, hUsub⟩ := hK.exists_cthickening_subset_open hU hSub
  let C := Metric.cthickening a K
  have hC : IsCompact C := hK.cthickening
  let gain := fun p : Matrix κ κ ℝ × (κ → ℝ) => thresholdGramScoreGain p.1 p.2
  have hc : ContinuousOn gain C := fun p hp =>
    (continuousAt_thresholdGramScoreGain (isUnit_iff_ne_zero.2 (hUsub hp)) p.2).continuousWithinAt
  obtain ⟨d, hd, hStable⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min a d, lt_min ha hd, fun p hp r hr => ?_⟩
  have hrC : r ∈ C := Metric.thickening_subset_cthickening _ _
    (Metric.mem_thickening_iff.mpr ⟨p, hp, hr.trans_le (min_le_left _ _)⟩)
  have hpC : p ∈ C := Metric.self_subset_cthickening _ hp
  exact hStable r hrC p hpC (hr.trans_le (min_le_right _ _))

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Uniform convergence of the Gram and the rescaled score, together with
population identification, yields consistency of the fitted threshold. -/
theorem profiledThresholdLoss_consistency_of_uniform_moments {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q : ℕ → Ξ → ℝ)
    (y w : ℕ → ℕ → Ξ → ℝ) (a : E[k₁]) (δ : ℕ → ℝ) (hδ : ∀ n > 0, δ n ≠ 0)
    (hy : ∀ n > 0, ∀ i ξ, y n i ξ = inner ℝ a (x₁ i ξ) + δ n * w n i ξ)
    {γ₀ : ℝ} {Γ : Set ℝ} (hΓ : IsCompact Γ) (hγ₀ : γ₀ ∈ Γ)
    (G : ℝ → Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ)
    (u : ℝ → (Fin k₁ ⊕ Fin k₂ → ℝ))
    (hG : ContinuousOn G Γ) (hu : ContinuousOn u Γ) (hPos : ∀ t ∈ Γ, (G t).PosDef)
    (hSep : ∀ ε > 0, ∃ c > 0, ∀ t ∈ Γ, ε ≤ |t - γ₀| →
      c ≤ thresholdGramScoreGain (G γ₀) (u γ₀) - thresholdGramScoreGain (G t) (u t))
    (hSampleG : ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Γ, ε ≤
      ‖thresholdNormalizedSampleGram (n := n) (fun j => x₁ j ξ) (fun j => x₂ j ξ)
        (fun j => q j ξ) t - G t‖}) atTop (𝓝 0))
    (hSampleu : ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Γ, ε ≤
      ‖thresholdNormalizedSampleCrossMoment (n := n) (fun j => x₁ j ξ) (fun j => x₂ j ξ)
        (fun j => q j ξ) (fun j => w n j ξ) t - u t‖}) atTop (𝓝 0))
    (γhat : ℕ → Ξ → ℝ)
    (hFit : ∀ n, ∀ᵐ ξ ∂μ, γhat n ξ ∈ Γ ∧
      IsMinOn (profiledThresholdLoss n (fun j => x₁ j ξ) (fun j => x₂ j ξ)
        (fun j => q j ξ) (fun j => y n j ξ)) Γ (γhat n ξ)) :
    TendstoInMeasure μ γhat atTop (fun _ => γ₀) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  obtain ⟨c, hc, hGap⟩ := hSep ε hε
  have hDet := thresholdGram_compact_invertible (hΓ.image_of_continuousOn hG)
    (fun Q hQ => by
      obtain ⟨t, ht, rfl⟩ := hQ
      exact hPos t ht)
  obtain ⟨dG, hdG, _, hInv⟩ := hDet
  have hK : IsCompact ((fun t => (G t, u t)) '' Γ) :=
    hΓ.image_of_continuousOn (hG.prodMk hu)
  obtain ⟨du, hdu, hGain⟩ := thresholdGramScoreGain_stable_compact hK
    (fun p hp => by obtain ⟨t, ht, rfl⟩ := hp; exact hPos t ht)
    (show 0 < c / 2 by positivity)
  let d := min dG du
  have hd : 0 < d := lt_min hdG hdu
  let badG (n : ℕ) := {ξ | ∃ t ∈ Γ, d ≤
    ‖thresholdNormalizedSampleGram (n := n) (fun j => x₁ j ξ) (fun j => x₂ j ξ)
      (fun j => q j ξ) t - G t‖}
  let badu (n : ℕ) := {ξ | ∃ t ∈ Γ, d ≤
    ‖thresholdNormalizedSampleCrossMoment (n := n) (fun j => x₁ j ξ) (fun j => x₂ j ξ)
      (fun j => q j ξ) (fun j => w n j ξ) t - u t‖}
  have hLim := (hSampleG d hd).add (hSampleu d hd)
  rw [add_zero] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let E := {ξ | ¬(γhat n ξ ∈ Γ ∧
    IsMinOn (profiledThresholdLoss n (fun j => x₁ j ξ) (fun j => x₂ j ξ)
      (fun j => q j ξ) (fun j => y n j ξ)) Γ (γhat n ξ))}
  have hE : μ.real E = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (ae_iff.mp (hFit n))
  have hSub : {ξ | ε ≤ dist (γhat n ξ) γ₀} ⊆ E ∪ (badG n ∪ badu n) := by
    rintro ξ hξ
    by_contra hbad
    have hOut : ξ ∉ badG n ∪ badu n := fun h => hbad (Or.inr h)
    have hMin : γhat n ξ ∈ Γ ∧
        IsMinOn (profiledThresholdLoss n (fun j => x₁ j ξ) (fun j => x₂ j ξ)
          (fun j => q j ξ) (fun j => y n j ξ)) Γ (γhat n ξ) := by
      by_contra h
      exact hbad (Or.inl h)
    let X (t : ℝ) := thresholdDesign (n := n) (fun j => x₁ j ξ) (fun j => x₂ j ξ) (fun j => q j ξ) t
    let S (t : ℝ) := thresholdNormalizedSampleGram (n := n) (fun j => x₁ j ξ) (fun j => x₂ j ξ)
      (fun j => q j ξ) t
    let v (t : ℝ) := thresholdNormalizedSampleCrossMoment (n := n) (fun j => x₁ j ξ)
      (fun j => x₂ j ξ) (fun j => q j ξ) (fun j => w n j ξ) t
    have hnearG (t : ℝ) (ht : t ∈ Γ) : dist (S t) (G t) < d := by
      rw [dist_eq_norm]
      exact lt_of_not_ge fun h => hOut (Or.inl ⟨t, ht, h⟩)
    have hnearu (t : ℝ) (ht : t ∈ Γ) : dist (v t) (u t) < d := by
      rw [dist_eq_norm]
      exact lt_of_not_ge fun h => hOut (Or.inr ⟨t, ht, h⟩)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hPD (t : ℝ) (ht : t ∈ Γ) : ((X t)ᵀ * X t).PosDef := by
      have hPs : ((X t)ᵀ * X t).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (X t)
      have hp := (hInv (G t) (mem_image_of_mem _ ht) (S t)
        ((hnearG t ht).trans_le (min_le_left _ _)) (hPs.smul (inv_nonneg.mpr hn'.le))).1
      have hm := hp.smul hn'
      change ((n : ℝ) • ((n : ℝ)⁻¹ • ((X t)ᵀ * X t))).PosDef at hm
      rwa [smul_smul, mul_inv_cancel₀ hn'.ne', one_smul] at hm
    have hClose (t : ℝ) (ht : t ∈ Γ) :
        |thresholdGramScoreGain (S t) (v t) - thresholdGramScoreGain (G t) (u t)| < c/2 := by
      refine hGain (G t, u t) (mem_image_of_mem _ ht) (S t, v t) ?_
      rw [Prod.dist_eq]
      exact max_lt ((hnearG t ht).trans_le (min_le_right _ _))
        ((hnearu t ht).trans_le (min_le_right _ _))
    have hδpos : 0 < (δ n)^2 := sq_pos_of_ne_zero (hδ n hn)
    have hOrder :
        profiledThresholdLoss n (fun j => x₁ j ξ) (fun j => x₂ j ξ)
            (fun j => q j ξ) (fun j => y n j ξ) (γhat n ξ) ≤
          profiledThresholdLoss n (fun j => x₁ j ξ) (fun j => x₂ j ξ)
            (fun j => q j ξ) (fun j => y n j ξ) γ₀ :=
      hMin.2 hγ₀
    have hLoss := profiledThresholdLoss_global_difference hn (fun j => x₁ j ξ) (fun j => x₂ j ξ)
      (fun j => q j ξ) (fun j => y n j ξ) (fun j => w n j ξ) γ₀ (γhat n ξ) a (δ n)
      (fun j => hy n hn j ξ) (hPD γ₀ hγ₀) (hPD _ hMin.1)
    have hgain : thresholdGramScoreGain (S γ₀) (v γ₀) ≤
        thresholdGramScoreGain (S (γhat n ξ)) (v (γhat n ξ)) := by
      have hv := sub_nonpos.mpr hOrder
      rw [hLoss] at hv
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hv hδpos)
    change ε ≤ dist (γhat n ξ) γ₀ at hξ
    rw [Real.dist_eq] at hξ
    have hp := hGap (γhat n ξ) hMin.1 hξ
    have hl := abs_lt.mp (hClose γ₀ hγ₀)
    have hr := abs_lt.mp (hClose _ hMin.1)
    linarith only [hp, hl.1, hr.2, hgain]
  have hBound := (measureReal_mono hSub (measure_ne_top μ _)).trans (measureReal_union_le E (badG n ∪ badu n))
  rw [hE, zero_add] at hBound
  exact hBound.trans (measureReal_union_le _ _)

end Hansen_METRICS.Ch23
