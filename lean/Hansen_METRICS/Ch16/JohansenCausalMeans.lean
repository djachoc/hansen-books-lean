import Hansen_METRICS.Ch16.JohansenStationaryMoments

/-! Mean-centering for causal histories and predictable innovation columns. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_history_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} (e : VectorSeries Ω m) (he : ∀ t, Measurable (e t))
    (hErg : Ergodic seriesTimeShift (timeSeriesLaw P e))
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hphi : Measurable phi) :
    Hansen_METRICS.Ch14.ErgodicProcess P (fun t ω => (phi (fun k : ℕ => e (t-k) ω)).ofLp) := by
  let x (t : ℤ) (ω : Ω) := (e t ω).ofLp
  have hx : ∀ t, Measurable (x t) := fun t => (PiLp.continuous_ofLp 2 _).measurable.comp (he t)
  let F (z : ℕ → Fin m → ℝ) := fun k => WithLp.toLp 2 (z k)
  have hF : Measurable F := measurable_pi_iff.mpr fun k =>
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply k)
  let G (z : ℕ → Fin m → ℝ) := (phi (F z)).ofLp
  have hG : Measurable G :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (hphi.comp hF)
  simpa only [G,F,x,WithLp.toLp_ofLp] using Hansen_METRICS.Ch14.theorem_14_5 hx hErg hG

/-- ECON Theorem 16.22. Stationary causal history sample means converge under first moments. -/
theorem johansen_causal_sample_mean_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} (e : VectorSeries Ω m)
    (he : ∀ t, Measurable (e t)) (hErg : Ergodic seriesTimeShift (timeSeriesLaw P e))
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hphi : Measurable phi)
    (h₁ : Integrable (fun ω => phi (fun k : ℕ => e (-(k:ℤ)) ω)) P) :
    let S (t : ℤ) (ω : Ω) := phi (fun k : ℕ => e (t-k) ω)
    ∀ i : Fin d, TendstoInMeasure P (fun (n : ℕ) ω =>
      (n:ℝ)⁻¹ * ∑ t : Fin n, (S (t.val:ℤ) ω).ofLp i)
      atTop (fun _ => ∫ ω, (S 0 ω).ofLp i ∂P) := by
  intro S i
  have hY (t : ℤ) : Measurable (fun ω => (S t ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp
      (hphi.comp (measurable_pi_iff.mpr fun k => he (t-k)))
  have hY₁ : Integrable (fun ω => (S 0 ω).ofLp) P := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap.integrable_comp
    simpa only [S,zero_sub] using h₁
  have hG : Hansen_METRICS.Ch14.ErgodicProcess P (fun t ω => (S t ω).ofLp) :=
    johansen_history_ergodic e he hErg phi hphi
  have h := (Hansen_METRICS.Ch14.theorem_14_9 hY hG hY₁).2
  let f (x : Fin d → ℝ) := x i
  have hf : Continuous f := continuous_apply i
  have h₀ := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt h
  have hMean : f (∫ ω, (S 0 ω).ofLp ∂P) = ∫ ω, (S 0 ω).ofLp i ∂P :=
    ((ContinuousLinearMap.proj (R:=ℝ) i).integral_comp_comm hY₁).symm
  change TendstoInMeasure P (fun (n : ℕ) ω => f ((n:ℝ)⁻¹ • ∑ t ∈ range n, (S (t:ℤ) ω).ofLp)) atTop
    (fun _ => f (∫ ω, (S 0 ω).ofLp ∂P)) at h₀
  rw [hMean] at h₀
  refine h₀.congr_left ?_
  intro n
  apply ae_of_all
  intro ω
  simp only [f,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => (S (t:ℤ) ω).ofLp i)]

/-- ECON Theorem 16.22. A stationary Beveridge-Nelson state driven by centered innovations
has zero mean. This holds directly under square integrability of the
history correction. -/
theorem johansen_bn_history_centered {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (V : VectorSeries Ω d)
    (hV₂ : ∀ t, MemLp (V t) 2 P)
    (hStat : ∀ t, IdentDistrib (V t) (V 0) P P)
    (K : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℤ) :
    (∫ ω, K (e t ω) + V t ω - V (t-1) ω ∂P) = 0 := by
  have he : Integrable (e t) P := (hM.square_integrable t).integrable (by norm_num)
  have h0 : (∫ ω, e t ω ∂P) = 0 := by
    rw [← integral_condExp (F.le (t-1)),integral_congr_ae (hM.zero_conditional_mean t)]
    simp
  have hV₁ (s : ℤ) : Integrable (V s) P := (hV₂ s).integrable (by norm_num)
  rw [integral_sub (f := fun ω => K (e t ω) + V t ω) ((K.integrable_comp he).add (hV₁ t)) (hV₁ (t-1)),
    integral_add (K.integrable_comp he) (hV₁ t),K.integral_comp_comm he,
    h0,map_zero,zero_add,(hStat t).integral_eq,(hStat (t-1)).integral_eq,sub_self]

end Hansen_METRICS.Ch16
