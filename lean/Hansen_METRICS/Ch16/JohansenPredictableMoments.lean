import Hansen_METRICS.Ch14.ErgodicAverages
import Hansen_METRICS.Ch16.ADFLagMoments

/-! Sample innovation cross moments of predictable histories. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem johansen_predictable_innovation_integral_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    {t : ℤ} {u : Ω → ℝ} (hu : StronglyMeasurable[F (t-1)] u)
    (hu₂ : MemLp u 2 P) (j : Fin m) :
    (∫ ω, u ω * (e t ω).ofLp j ∂P) = 0 := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
  let v (ω : Ω) := L (e t ω)
  have hv₂ : MemLp v 2 P := L.comp_memLp' (hM.square_integrable t)
  have hce : P[v | F (t-1)] =ᵐ[P] 0 := by
    have h := (L.comp_condExp_comm (m := F (t-1))
      ((hM.square_integrable t).integrable (by norm_num))).symm
    refine h.trans ?_
    filter_upwards [hM.zero_conditional_mean t] with ω hw
    change L (P[e t | F (t-1)] ω) = 0
    rw [hw,Pi.zero_apply,map_zero]
  have hp := condExp_mul_of_stronglyMeasurable_left hu (hu₂.integrable_mul hv₂)
    (hv₂.integrable (by norm_num))
  have hZero : P[u * v | F (t-1)] =ᵐ[P] (0 : Ω → ℝ) := hp.trans (by
    filter_upwards [hce] with ω hw
    change u ω * (P[v | F (t-1)] ω) = 0
    rw [hw,Pi.zero_apply,mul_zero])
  change (∫ ω, (u*v) ω ∂P) = 0
  rw [← integral_condExp (μ := P) (f := u*v) (F.le (t-1)),integral_congr_ae hZero]
  exact integral_zero _ _

/-- ECON Theorem 16.22. The average cross moment between a square-integrable measurable
function of the past and the current innovation tends to zero in
probability under the stationary ergodic MDS assumptions. -/
theorem johansen_predictable_history_cross_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hm : Measurable phi)
    (h₂ : MemLp (fun ω => phi (fun k : ℕ => e (-1-(k:ℤ)) ω)) 2 P) :
    let S (t : ℤ) (ω : Ω) := phi (fun k : ℕ => e (t-1-(k:ℤ)) ω)
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) i j => (n:ℝ)⁻¹ * ∑ k ∈ range n, (S (k:ℤ) ω).ofLp i *
        (e (k:ℤ) ω).ofLp j : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ)
      atTop (fun _ => 0) := by
  intro S
  let U (i : Fin d) (j : Fin m) (t : ℤ) (ω : Ω) := (S t ω).ofLp i * (e t ω).ofLp j
  have hS (t : ℤ) : Measurable (S t) :=
    hm.comp (measurable_pi_iff.mpr fun k => hM.measurable (t-1-k))
  have hUF (i : Fin d) : StronglyMeasurable[F (0-1)] (fun ω => (S 0 ω).ofLp i) := by
    have hPast (k : ℕ) : Measurable[F (0-1)] (e (0-1-(k:ℤ))) :=
      (hM.adapted (0-1-(k:ℤ))).mono (F.mono (by omega)) le_rfl
    let _ : MeasurableSpace Ω := F (0-1)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (hm.comp (measurable_pi_iff.mpr hPast))).stronglyMeasurable
  have hUm (i : Fin d) (j : Fin m) (t : ℤ) : Measurable (U i j t) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hS t)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hM.measurable t))
  have hU₂ (i : Fin d) : MemLp (fun ω => (S 0 ω).ofLp i) 2 P := by
    have hS₂ : MemLp (S 0) 2 P := by simpa only [S,zero_sub] using h₂
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hS₂
  have hUer (i : Fin d) (j : Fin m) : Hansen_METRICS.Ch14.ErgodicProcess P (U i j) := by
    let x (t : ℤ) (ω : Ω) := (e t ω).ofLp
    have hx (t : ℤ) : Measurable (x t) :=
      (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t)
    have hErg : Hansen_METRICS.Ch14.ErgodicProcess P x := hM.ergodic
    let G (z : ℕ → Fin m → ℝ) :=
      (phi (fun k : ℕ => WithLp.toLp 2 (z (k+1)))).ofLp i * z 0 j
    have hG : Measurable G := by
      have hm₁ : Measurable (fun z : ℕ → Fin m → ℝ => (phi (fun k : ℕ =>
          WithLp.toLp 2 (z (k+1)))).ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
          (hm.comp (measurable_pi_iff.mpr fun k =>
            (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply (k+1))))
      have hm₂ : Measurable (fun z : ℕ → Fin m → ℝ => z 0 j) := by fun_prop
      exact hm₁.mul hm₂
    have h := Hansen_METRICS.Ch14.theorem_14_5 hx hErg hG
    convert h using 1
    funext t ω
    change (S t ω).ofLp i * (e t ω).ofLp j = _
    have hHist : (fun k : ℕ => e (t-1-(k:ℤ)) ω) =
        (fun k : ℕ => e (t-((k+1:ℕ):ℤ)) ω) := by
      funext k
      rw [show t-1-(k:ℤ) = t-((k+1:ℕ):ℤ) by omega]
    simp only [G,x,WithLp.toLp_ofLp,Nat.cast_zero,sub_zero,S,hHist]
  have hEach (i : Fin d) (j : Fin m) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ range n, U i j (k:ℤ) ω) atTop (𝓝 0) := by
    have hI := (hU₂ i).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hM.square_integrable 0))
    have h := Hansen_METRICS.Ch14.ergodicSampleMean_ae (hUm i j) (hUer i j) hI
    have hMean : (∫ ω, U i j 0 ω ∂P) = 0 := johansen_predictable_innovation_integral_zero
      hM (hUF i) (hU₂ i) j
    rwa [hMean] at h
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Measurable.aestronglyMeasurable
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    change Measurable (fun ω => (n:ℝ)⁻¹ * ∑ k ∈ range n, U i j (k:ℤ) ω)
    exact (Finset.measurable_fun_sum (range n) fun k _ => hUm i j (k:ℤ)).const_mul _
  · filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hEach i j] with ω hω
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j

end Hansen_METRICS.Ch16
