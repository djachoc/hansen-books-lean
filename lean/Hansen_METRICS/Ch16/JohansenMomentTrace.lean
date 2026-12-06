import Hansen_METRICS.Ch16.JohansenFitInProbability
import Hansen_METRICS.Ch16.JohansenSampleRootAssembly
import Hansen_METRICS.Ch16.JohansenMomentReciprocal

/-! The selected likelihood-ratio trace follows from convergence of the
normalized residualized sample moment blocks. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_measurableSet_orderedUnitRoots (k : ℕ) :
    MeasurableSet (orderedUnitRoots k) := by
  have he : orderedUnitRoots k =
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≤ j), {u | u i ≤ u j}) ∩
        (⋂ j : Fin k, {u | u j ∈ Set.Icc (0:ℝ) 1}) := by
    ext u
    simp [orderedUnitRoots,Monotone]
  rw [he]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j))

/-- ECON Theorem 16.22. The trace of the integrated-regressor inverse Gram times the limiting
Schur numerator. -/
def johansenMomentSchurTrace {m r d : ℕ} (z : JohansenMomentBlocks r d m) : ℝ :=
  let A := z.1.2.1*z.2⁻¹*z.1.2.1ᵀ
  let B := z.1.2.1*z.2⁻¹*z.1.2.2ᵀ
  let C := z.1.2.2*z.2⁻¹*z.1.2.1ᵀ
  let D := z.1.2.2*z.2⁻¹*z.1.2.2ᵀ
  (z.1.1.2⁻¹*(D-C*A⁻¹*B)).trace

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.22. Joint convergence of the normalized residual moment blocks yields the
Johansen likelihood-ratio limit on the ordered integrated tail. -/
theorem johansen_trace_of_joint_moment_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r d : ℕ}
    {ν : Measure (JohansenMomentBlocks r d m)} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → JohansenMomentBlocks r d m) (hMeas : ∀ n, Measurable (X n))
    (hLim : WeakConvergesOuter (fun _ => P) X ν)
    (hPos : ∀ᵐ z ∂ν, z.2.PosDef ∧ z.1.1.2.PosDef ∧ IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ))
    (lam : ℕ → Ω → Fin (r+d) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω =>
      Antitone (lam n ω) ∧ (∀ j, 0 ≤ lam n ω j) ∧
      ∃ V : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ,
        let G := johansenUnbalancedGram (X n ω)
        let Q := johansenUnbalancedNumerator (X n ω) (Real.sqrt (n:ℝ))⁻¹
        Vᵀ*G*V = 1 ∧ Q*V = G*V*diagonal (lam n ω ∘ finSumFinEquiv))) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin d, Real.log (1 - lam n ω (Fin.natAdd r j)))
      (ν.map johansenMomentSchurTrace) := by
  let S := JohansenMomentBlocks r d m
  let K := Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ
  let ε (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  let A (n : ℕ) (ω : Ω) : K := johansenMomentReciprocal (ε n) (X n ω)
  let g₀ (z : S) : K := johansenMomentReciprocal 0 z
  have hG₀ : Measurable g₀ := johansen_measurable_moment_reciprocal_fixed 0
  let _ : IsProbabilityMeasure (ν.map g₀) :=
    (Measure.isProbabilityMeasure_map_iff hG₀.aemeasurable).2 inferInstance
  have hUnit : ∀ᵐ z ∂ν, IsUnit z.2 ∧ IsUnit (johansenMomentNumerator z+johansenMomentGram 0 z) := by
    filter_upwards [hPos] with z hz
    exact ⟨hz.1.isUnit,(johansen_moment_reciprocal_limit_roots z hz.1 hz.2.1 hz.2.2).1⟩
  have hLimA : WeakConvergesOuter (fun _ => P) A (ν.map g₀) :=
    johansen_moment_reciprocal_outer_limit hLim hMeas hUnit
  have hMeasA (n : ℕ) : Measurable (A n) :=
    (johansen_measurable_moment_reciprocal_fixed (ε n)).comp (hMeas n)
  have hDetA : JohansenFitInProbability P (fun n ω =>
      Antitone (lam n ω) ∧ (∀ j, 0 ≤ lam n ω j) ∧
      matrixDetSamples (r+d) (A n ω) = rootDetSamples (fun j => (1+(n:ℝ)*lam n ω j)⁻¹)) := by
    apply hFit.mono
    filter_upwards [eventually_gt_atTop 0] with n hn'
    exact ae_of_all _ fun ω hω => by
      obtain ⟨V,hN,hE⟩ := hω.2.2
      exact ⟨hω.1,hω.2.1,johansen_moment_reciprocal_sample_roots n hn' (X n ω) V _ hω.2.1 hN hE⟩
  let s : Finset (Fin (r+d)) := univ.map (Fin.natAddEmb r)
  have hSupport : ∀ᵐ z ∂ν.map g₀, ∃ u ∈ orderedUnitRoots (r+d),
      matrixDetSamples (r+d) z = rootDetSamples u ∧ ∀ j ∈ s, 0 < u j := by
    obtain ⟨read,hRead⟩ := exists_continuous_orderedRootReadout (r+d)
    let f (z : K) := read (matrixDetSamples (r+d) z)
    have hf : Continuous f := read.continuous.comp (continuous_matrixDetSamples (r+d))
    have ht : MeasurableSet {z : K | ∀ j : Fin d, 0 < f z (Fin.natAdd r j)} := by
      have he : {z : K | ∀ j : Fin d, 0 < f z (Fin.natAdd r j)} =
          ⋂ j : Fin d, {z : K | 0 < f z (Fin.natAdd r j)} := by ext z; simp
      rw [he]
      exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
        ((continuous_apply (Fin.natAdd r j)).comp hf).measurable
    have hm : MeasurableSet {z : K | f z ∈ orderedUnitRoots (r+d) ∧
        matrixDetSamples (r+d) z = rootDetSamples (f z) ∧
        ∀ j : Fin d, 0 < f z (Fin.natAdd r j)} :=
      ((johansen_measurableSet_orderedUnitRoots (r+d)).preimage hf.measurable).inter
        ((measurableSet_eq_fun (continuous_matrixDetSamples (r+d)).measurable
          ((continuous_rootDetSamples (r+d)).comp hf).measurable).inter ht)
    have hSub : ∀ᵐ z ∂ν, f (g₀ z) ∈ orderedUnitRoots (r+d) ∧
        matrixDetSamples (r+d) (g₀ z) = rootDetSamples (f (g₀ z)) ∧
        ∀ j : Fin d, 0 < f (g₀ z) (Fin.natAdd r j) := by
      filter_upwards [hPos] with z hz
      obtain ⟨_,u,hu,hd,hp,_⟩ := johansen_moment_reciprocal_limit_roots z hz.1 hz.2.1 hz.2.2
      have he : f (g₀ z) = u := by
        change read (matrixDetSamples (r+d) (johansenMomentReciprocal 0 z)) = u
        rw [hd,hRead u hu]
      rw [he]
      exact ⟨hu,hd,hp⟩
    filter_upwards [(ae_map_iff hG₀.aemeasurable hm).2 hSub] with z hz
    refine ⟨f z,hz.1,hz.2.1,fun j hj => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact hz.2.2 i
  obtain ⟨g,hg,hgVal,hWeak⟩ :=
    johansen_log_trace_of_reciprocal_limit s lam A hMeasA hLimA hDetA hSupport
  have hVal : g ∘ g₀ =ᵐ[ν] johansenMomentSchurTrace := by
    filter_upwards [hPos] with z hz
    obtain ⟨_,u,hu,hd,_,ht⟩ := johansen_moment_reciprocal_limit_roots z hz.1 hz.2.1 hz.2.2
    change g (g₀ z) = johansenMomentSchurTrace z
    rw [hgVal (g₀ z) u hu hd]
    simpa only [s,Finset.sum_map,Fin.natAddEmb_apply,johansenMomentSchurTrace] using ht
  rw [Measure.map_map hg hG₀,Measure.map_congr hVal] at hWeak
  simpa only [s,Finset.sum_map,Fin.natAddEmb_apply] using hWeak

end Hansen_METRICS.Ch16
