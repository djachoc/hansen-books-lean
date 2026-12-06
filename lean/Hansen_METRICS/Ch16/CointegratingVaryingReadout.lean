import Hansen_METRICS.Ch16.OuterContinuousReadout

noncomputable section

open Set Filter MeasureTheory AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.19. Outer weak convergence passes through measurable sample
readouts when the sequence of readouts preserves convergence to almost every limit input. -/
theorem outer_weakConverges_varying_readout {Ω D E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [PseudoMetricSpace D] [PseudoMetricSpace E] [OpensMeasurableSpace D] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → D} (hX : WeakConvergesOuter (fun _ => P) X ν)
    {g : D → E} (hg : AEMeasurable g ν) {G : ℕ → D → E} {Y : ℕ → Ω → E}
    (hY : ∀ n, Measurable (Y n))
    (hSample : ∀ᶠ n in atTop, Y n =ᵐ[P] G n ∘ X n)
    (hGc : ∀ᵐ x ∂ν, ∀ (n : ℕ → ℕ) (z : ℕ → D), Tendsto n atTop atTop →
      Tendsto z atTop (𝓝 x) → Tendsto (fun k => G (n k) (z k)) atTop (𝓝 (g x))) :
    WeakConvergesOuter (fun _ => P) Y (ν.map g) := by
  let ρ (n : ℕ) : ProbabilityMeasure E :=
    ⟨P.map (Y n), (Measure.isProbabilityMeasure_map_iff (hY n).aemeasurable).2 inferInstance⟩
  let ρ₀ : ProbabilityMeasure E :=
    ⟨ν.map g, (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance⟩
  apply (weakConvergesOuter_of_measurable hY).2
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto ρ atTop (𝓝 ρ₀) from ?_)
  apply tendsto_of_forall_isClosed_limsup_le'
  intro K hK
  let C (N : ℕ) := closure {x : D | ∃ n : ℕ, N ≤ n ∧ G n x ∈ K}
  have hC (N : ℕ) : IsClosed (C N) := isClosed_closure
  have hAnti : Antitone C := fun _ _ h => closure_mono (fun _ ⟨n, hn, hx⟩ => ⟨n,h.trans hn,hx⟩)
  have hEvent (N : ℕ) : ∀ᶠ n : ℕ in atTop, (ρ n : Measure E) K ≤ P.outerMeasureStar (X n ⁻¹' C N) := by
    filter_upwards [eventually_ge_atTop N,hSample] with n hn he
    change P.map (Y n) K ≤ _
    rw [Measure.map_apply (hY n) hK.measurableSet]
    apply (measure_mono_ae ?_).trans (measure_le_outerMeasureStar _ _)
    filter_upwards [he] with ω hω
    intro hωK
    change Y n ω ∈ K at hωK
    exact subset_closure ⟨n,hn,(hω ▸ hωK : (G n ∘ X n) ω ∈ K)⟩
  have hBound (N : ℕ) : limsup (fun n => (ρ n : Measure E) K) atTop ≤ ν (C N) :=
    (limsup_le_limsup (hEvent N)).trans (limsup_outerMeasureStar_preimage_isClosed_le hX (hC N))
  have hInter : ν (⋂ N, C N) ≤ ν (g ⁻¹' K) := by
    apply measure_mono_ae
    filter_upwards [hGc] with x hx hxC
    have hApprox (N : ℕ) : ∃ z : D, ∃ n : ℕ, N ≤ n ∧ G n z ∈ K ∧
        dist x z < 1 / ((N : ℝ) + 1) := by
      obtain ⟨z, ⟨n, hn, hz⟩, hd⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hxC N)
        (1 / ((N : ℝ) + 1)) (by positivity)
      exact ⟨z,n,hn,hz,hd⟩
    choose z n hn hZn hd using hApprox
    have hn' : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun i => hn i) tendsto_id
    have hz : Tendsto z atTop (𝓝 x) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      have hδ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hε)
      obtain ⟨N,hN⟩ := eventually_atTop.1 hδ
      exact ⟨N, fun i hi => (dist_comm x _ ▸ hd i).trans (hN i hi)⟩
    exact hK.mem_of_tendsto (hx n z hn' hz) (Eventually.of_forall hZn)
  calc
    _ ≤ ⨅ N, ν (C N) := le_iInf hBound
    _ = ν (⋂ N, C N) := (hAnti.measure_iInter (fun N => (hC N).nullMeasurableSet) ⟨0,measure_ne_top ν _⟩).symm
    _ ≤ ν (g ⁻¹' K) := hInter
    _ = _ := (Measure.map_apply_of_aemeasurable hg hK.measurableSet).symm

end Hansen_METRICS.Ch16
