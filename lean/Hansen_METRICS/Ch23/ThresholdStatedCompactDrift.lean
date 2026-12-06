import Hansen_METRICS.Ch23.ThresholdLocalUniformDrift
import Hansen_METRICS.Ch23.NLLSLocalScore

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The conditional signal moment assumption of Result 23.7 gives uniform convergence of
the cumulative sample drift on every fixed compact local interval. -/
theorem threshold_stated_compact_signal_drift {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (h₁ : MemLp (x₁ 0) 4 μ) (h₂ : MemLp (x₂ 0) 4 μ) (c : E[k₂])
    {γ : ℝ} {Γ : Set ℝ} (hγ : γ ∈ interior Γ)
    (hC : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
      μ[fun ξ => (‖x₁ 0 ξ‖+‖x₂ 0 ξ‖)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K)
    {f D : ℝ → ℝ} (hfm : Measurable f) (hfc : ContinuousAt f γ) (hfp : 0 ≤ f γ)
    (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hDc : ContinuousAt D γ)
    (hD : μ[fun ξ => (inner ℝ c (x₂ 0 ξ))^2 | MeasurableSpace.comap (q 0) inferInstance]
      =ᵐ[μ] fun ξ => D (q 0 ξ))
    (lo hi : ℝ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ)*h n) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n : ℕ => μ.real {ξ | ∃ t ∈ Icc lo hi, ε ≤
      |((n : ℝ)*h n)⁻¹ * ∑ i : Fin n,
        (thresholdLocalBin (fun i : Fin n => q i.val ξ) γ (h n) lo t).indicator
          (fun i => (inner ℝ c (x₂ i.val ξ))^2) i - (t-lo)*f γ*D γ|}) atTop (𝓝 0) := by
  let Ω := E[k₁] × E[k₂] × ℝ × ℝ
  let X (i : ℕ) (ξ : Ξ) : Ω := (x₁ i ξ,x₂ i ξ,q i ξ,e i ξ)
  let P := μ.map (X 0)
  let τ (ω : Ω) := ω.2.2.1
  let Z (ω : Ω) := (inner ℝ c ω.2.1)^2
  let d (ξ : Ξ) := inner ℝ c (x₂ 0 ξ)
  let w (ξ : Ξ) := (d ξ)^2
  let H := MeasurableSpace.comap (q 0) inferInstance
  let _ : MeasurableSpace Ξ := mΞ
  have hX (i : ℕ) : Measurable (X i) :=
    (hx₁ i).prodMk ((hx₂ i).prodMk ((hq i).prodMk (he i)))
  have hLaw : HasLaw (X 0) P μ := ⟨(hX 0).aemeasurable,rfl⟩
  have hτ : Measurable τ := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hZ : Measurable Z :=
    (((innerSL ℝ c).continuous.measurable.comp (measurable_fst.comp measurable_snd)).pow_const _)
  have hd₄ : MemLp d 4 μ := (innerSL ℝ c).comp_memLp' h₂
  let _ := nlls_holder_four_four_two
  have hw₂ : MemLp w 2 μ := by
    have hp : MemLp (d*d) 2 μ := hd₄.mul hd₄
    convert hp using 1
    funext ξ
    exact pow_two _
  have hZ₂ : MemLp Z 2 P := (memLp_map_measure_iff hZ.aestronglyMeasurable (hX 0).aemeasurable).2 hw₂
  let V (ξ : Ξ) := ‖x₁ 0 ξ‖+‖x₂ 0 ξ‖
  have hV₄ : MemLp V 4 μ := h₁.norm.add h₂.norm
  have hVint : Integrable (fun ξ => (V ξ)^4) μ := by
    have hv (ξ : Ξ) : |V ξ| = V ξ := abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    simpa only [Real.norm_eq_abs, hv] using hV₄.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hBound (ξ : Ξ) : (w ξ)^2 ≤ ‖c‖^4*(V ξ)^4 := by
    have hd (ξ : Ξ) : |d ξ| ≤ ‖c‖ * V ξ := by
      refine (by simpa only [d, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) c (x₂ 0 ξ) :
        |d ξ| ≤ ‖c‖ * ‖x₂ 0 ξ‖).trans ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
    calc
      (w ξ)^2 = |d ξ|^4 := by rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, sq_abs]
      _ ≤ (‖c‖ * V ξ)^4 := pow_le_pow_left₀ (abs_nonneg _) (hd ξ) 4
      _ = _ := by rw [mul_pow]
  obtain ⟨K,hK⟩ := hC
  let C := ‖c‖^4 * max K 0
  have hC₀ : 0 ≤ C := mul_nonneg (pow_nonneg (norm_nonneg _) _) (le_max_right _ _)
  have hLoc : ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ → μ[fun ξ => (w ξ)^2 | H] ξ ≤ C := by
    have h := condExp_mono (m := H) hw₂.integrable_sq (hVint.const_mul (‖c‖^4)) (ae_of_all _ hBound)
    have hCE := condExp_smul (μ := μ) (‖c‖^4) (fun ξ => (V ξ)^4) H
    filter_upwards [h,hCE,hK] with ξ hξ hc hk hΓ
    exact hξ.trans (hc.le.trans (mul_le_mul_of_nonneg_left
      ((hk hΓ).trans (le_max_left _ _)) (pow_nonneg (norm_nonneg _) _)))
  let F (n : ℕ) (t : ℝ) := (thresholdLocalBin τ γ (h n) lo t).indicator Z
  let F₀ (n : ℕ) (t : ℝ) := (thresholdLocalBin (q 0) γ (h n) lo t).indicator w
  have hF (n : ℕ) (t : ℝ) : F n t ∘ X 0 = F₀ n t := by
    funext ξ
    by_cases hξ : ξ ∈ thresholdLocalBin (q 0) γ (h n) lo t
    · have h' : X 0 ξ ∈ thresholdLocalBin τ γ (h n) lo t := hξ
      simp [F,F₀,hξ,h',Z,w,d,Function.comp_apply,X]
    · have h' : X 0 ξ ∉ thresholdLocalBin τ γ (h n) lo t := hξ
      simp [F,F₀,hξ,h',Function.comp_apply]
  have hAll (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ => μ.real {ξ | ∃ t ∈ Icc lo hi, ε ≤
      |Ch19.normalizedKernelSum X h (fun n => F n t) n ξ - (t-lo)*f γ*D γ|}) atTop (𝓝 0) := by
    refine threshold_monotone_uniform_in_measure ?_ ?_ ?_ ε hε
    · intro n ξ s _ t _ hst
      unfold Ch19.normalizedKernelSum
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (hh n).le))
      refine Finset.sum_le_sum fun i _ => ?_
      have hSub : thresholdLocalBin τ γ (h n) lo s ⊆ thresholdLocalBin τ γ (h n) lo t :=
        fun ω hω => ⟨hω.1,hω.2.trans_le hst⟩
      exact indicator_le_indicator_of_subset hSub (fun ω => sq_nonneg _) (X i.val ξ)
    · exact (show Continuous (fun t : ℝ => (t-lo)*f γ*D γ) by fun_prop).continuousOn
    · intro t ht
      have hFm (n : ℕ) : Measurable (F n t) := hZ.indicator (thresholdLocalBin_measurableSet hτ _ _ _ _)
      have hFm₂ (n : ℕ) : MemLp (F n t) 2 P := hZ₂.indicator (thresholdLocalBin_measurableSet hτ _ _ _ _)
      have hPop₀ := threshold_local_conditional_mark_limit (hq 0) (hw₂.integrable (by norm_num))
        hfm hDensity hD ht.1 hfc hfp hDc hh h0
      have hPop : Tendsto (fun n => (h n)⁻¹ * ∫ ξ, F n t (X 0 ξ) ∂μ)
          atTop (𝓝 ((t-lo)*f γ*D γ)) := by
        refine hPop₀.congr fun n => ?_
        rw [← integral_indicator (thresholdLocalBin_measurableSet (hq 0) _ _ _ _)]
        change (h n)⁻¹ * (∫ ξ, F₀ n t ξ ∂μ) = (h n)⁻¹ * (∫ ξ, (F n t ∘ X 0) ξ ∂μ)
        rw [hF n t]
      obtain ⟨B, _, hB⟩ := threshold_local_conditional_mark_bound (hq 0) hw₂.integrable_sq hfm
        hDensity ht.1 hfc hfp (mem_interior_iff_mem_nhds.1 hγ) hC₀ hLoc hh h0
      have hSecond : ∃ B : ℝ, ∀ᶠ n in atTop, (∫ ξ, (F n t (X 0 ξ))^2 ∂μ) ≤ B*h n := by
        refine ⟨B,?_⟩
        filter_upwards [hB] with n hn
        have hE : (fun ξ => F n t (X 0 ξ)^2) =
            (thresholdLocalBin (q 0) γ (h n) lo t).indicator (fun ξ => (w ξ)^2) := by
          have heq := congrArg (fun g : Ξ → ℝ => fun ξ => g ξ ^ 2) (hF n t)
          change (fun ξ => ((F n t ∘ X 0) ξ)^2) = _
          rw [heq]
          funext ξ
          by_cases hξ : ξ ∈ thresholdLocalBin (q 0) γ (h n) lo t <;> simp [F₀,hξ]
        rw [hE,integral_indicator (thresholdLocalBin_measurableSet (hq 0) _ _ _ _)]
        exact hn
      exact Ch19.normalizedKernelSum_tendsto hind hid hh hnh hFm
        (fun n => hLaw.memLp_comp (hFm₂ n)) hPop hSecond
  intro ε hε
  refine (hAll ε hε).congr fun n => ?_
  apply congrArg μ.real
  ext ξ
  simp only [mem_ofPred_eq]
  have heq (t : ℝ) : Ch19.normalizedKernelSum X h (fun n => F n t) n ξ =
      ((n : ℝ)*h n)⁻¹ * ∑ i : Fin n,
        (thresholdLocalBin (fun i : Fin n => q i.val ξ) γ (h n) lo t).indicator
          (fun i => (inner ℝ c (x₂ i.val ξ))^2) i := by
    rfl
  simp only [heq]

end Hansen_METRICS.Ch23
