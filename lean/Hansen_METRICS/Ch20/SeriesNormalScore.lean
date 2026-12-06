import Hansen_METRICS.Ch20.SeriesSampling
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch20

private theorem conditional_tail_weight_bound
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → S} {e : Ω → ℝ}
    (hX : Measurable X) (he : Measurable e) {w : S → ℝ} (hw : Measurable w)
    (B t : ℝ)
    (h : ∀ᵐ x ∂(P.map X), (∫⁻ y, (if B < y^2 then ENNReal.ofReal (y^2) else 0)
      ∂condDistrib e X P x) ≤ ENNReal.ofReal t) :
    (∫⁻ ω, ENNReal.ofReal (w (X ω)^2) *
      (if B < e ω^2 then ENNReal.ofReal (e ω^2) else 0) ∂P) ≤
      (∫⁻ x, ENNReal.ofReal ((w x)^2) ∂P.map X) * ENNReal.ofReal t := by
  let a := fun x : S => ENNReal.ofReal ((w x)^2)
  let b := fun y : ℝ => if B < y^2 then ENNReal.ofReal (y^2) else 0
  have ha : Measurable a := (hw.pow_const 2).ennreal_ofReal
  have hb : Measurable b :=
    (measurable_id.pow_const (2 : ℕ)).ennreal_ofReal.piecewise
      (measurableSet_lt measurable_const (measurable_id.pow_const (2 : ℕ))) measurable_const
  change (∫⁻ ω, a (X ω) * b (e ω) ∂P) ≤ _
  have hab : Measurable (fun z : S × ℝ => a z.1 * b z.2) :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  rw [← lintegral_map hab (hX.prodMk he), ← compProd_map_condDistrib hX.aemeasurable he.aemeasurable,
    Measure.lintegral_compProd hab]
  simp_rw [lintegral_const_mul _ hb]
  have hLe : (∫⁻ a', a a' * ∫⁻ b', b b' ∂condDistrib e X P a' ∂P.map X) ≤
      ∫⁻ x, a x * ENNReal.ofReal t ∂P.map X :=
    lintegral_mono_ae (by filter_upwards [h] with x hx; gcongr)
  exact hLe.trans_eq (lintegral_mul_const _ ha)

/-- ECON Theorem 20.8. Uniform conditional square tails yield the triangular
Lindeberg condition for any row of weights with bounded mean square and
pointwise envelope of order smaller than the square root of the sample size. -/
theorem series_weighted_lindeberg
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → S} {e : Ω → ℝ}
    (hX : Measurable X) (he : Measurable e)
    {k : ℕ → ℕ} {ζ δ : ℕ → ℝ} (hTail : Assumption20_2 P e X k ζ δ)
    (w : ℕ → S → ℝ) (hw : ∀ n, Measurable (w n))
    (A : ℕ → ℝ) (hA : ∀ᶠ n in atTop, 0 ≤ A n ∧ ∀ x, |w n x| ≤ A n)
    (hRate : Tendsto (fun n => A n / Real.sqrt n) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hSecond : ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal (w n x ^ 2) ∂P.map X) ≤ ENNReal.ofReal C)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) => ∫⁻ ω in {ω | ε * Real.sqrt n < |w n (X ω) * e ω|},
      ENNReal.ofReal ((w n (X ω) * e ω)^2) ∂P) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun tol htol => ?_
  by_cases htop : tol = ∞
  · simp [htop]
  have ht : 0 < tol.toReal := ENNReal.toReal_pos (ne_of_gt htol) htop
  let t := tol.toReal / (C+1)
  have ht' : 0 < t := div_pos ht (by positivity)
  obtain ⟨B, hB, hCond⟩ := hTail.uniformTails t ht'
  have hRate' : Tendsto (fun n => (A n / Real.sqrt n) * (Real.sqrt B+1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hRate.mul_const (Real.sqrt B+1)
  have hRateε := hRate'.eventually (Iio_mem_nhds hε)
  filter_upwards [hA, hSecond, hRateε, eventually_ge_atTop (1 : ℕ)] with n hnA hnC hnε hn
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Nat.succ_le_iff.mp hn))
  have hcut : A n * Real.sqrt B ≤ ε * Real.sqrt n := by
    change A n / Real.sqrt n * (Real.sqrt B+1) < ε at hnε
    have hh : A n * (Real.sqrt B+1) < ε * Real.sqrt n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hn'] at hnε
      exact hnε
    linarith only [hnA.1, hh]
  let E : Set Ω := {ω | ε * Real.sqrt n < |w n (X ω) * e ω|}
  have hMeas : MeasurableSet E := measurableSet_lt measurable_const (((hw n).comp hX).mul he).abs
  change (∫⁻ ω in E, ENNReal.ofReal ((w n (X ω) * e ω)^2) ∂P) ≤ _
  rw [← lintegral_indicator hMeas]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (w n (X ω)^2) *
        (if B < e ω^2 then ENNReal.ofReal (e ω^2) else 0) ∂P := by
      apply lintegral_mono
      intro ω
      by_cases hω : ε * Real.sqrt n < |w n (X ω) * e ω|
      · have htω : B < e ω^2 := by
          by_contra! hle
          have hAbs : |e ω| ≤ Real.sqrt B := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
          rw [abs_mul] at hω
          have hProd : |w n (X ω)| * |e ω| ≤ A n * Real.sqrt B :=
            mul_le_mul (hnA.2 _) hAbs (abs_nonneg _) hnA.1
          exact (not_lt_of_ge (hProd.trans hcut)) hω
        have hω' : ω ∈ E := hω
        rw [indicator_of_mem hω']
        change ENNReal.ofReal ((w n (X ω) * e ω)^2) ≤
          ENNReal.ofReal (w n (X ω)^2) * (if B < e ω^2 then ENNReal.ofReal (e ω^2) else 0)
        rw [ite_eq_left htω, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      · have hω' : ω ∉ E := hω
        rw [indicator_of_notMem hω']
        exact zero_le
    _ ≤ (∫⁻ x, ENNReal.ofReal (w n x ^ 2) ∂P.map X) * ENNReal.ofReal t := by
      exact conditional_tail_weight_bound P hX he (hw n) B t hCond
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal t := by gcongr
    _ = ENNReal.ofReal (C*t) := (ENNReal.ofReal_mul hC).symm
    _ ≤ tol := by
      rw [← ENNReal.ofReal_toReal htop]
      apply ENNReal.ofReal_le_ofReal
      dsimp [t]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < C+1)]
      nlinarith only [ht]

/-- ECON Theorem 20.8. The normalized weighted structural score converges
to a standard Gaussian law under the verified conditional-tail criterion. -/
theorem series_weighted_score_clt
    {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (W : ℕ → Ξ → Ω) (hW : ∀ i, Measurable (W i))
    (hInd : iIndepFun W μ) (hLaw : ∀ i, μ.map (W i) = P)
    {X : Ω → S} {e : Ω → ℝ} (hX : Measurable X) (he : Measurable e)
    {k : ℕ → ℕ} {ζ δ : ℕ → ℝ} (hTails : Assumption20_2 P e X k ζ δ)
    (w : ℕ → S → ℝ) (hw : ∀ n, Measurable (w n))
    (A : ℕ → ℝ) (hA : ∀ᶠ n in atTop, 0 ≤ A n ∧ ∀ x, |w n x| ≤ A n)
    (hRate : Tendsto (fun n => A n / Real.sqrt n) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hSecond : ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal (w n x ^ 2) ∂P.map X) ≤ ENNReal.ofReal C)
    (hMom : ∀ n, MemLp (fun ω => w n (X ω) * e ω) 2 P)
    (hMean : ∀ n, (∫ ω, w n (X ω) * e ω ∂P) = 0)
    (hVar : Tendsto (fun n => ∫ ω, (w n (X ω) * e ω)^2 ∂P) atTop (𝓝 1)) :
    TendstoInDistribution (fun (n : ℕ) ξ => (Real.sqrt n)⁻¹ *
        ∑ i : Fin n, w n (X (W i ξ)) * e (W i ξ))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  let g (n : ℕ) (ω : Ω) := w n (X ω) * e ω
  have hg (n : ℕ) : Measurable (g n) := ((hw n).comp hX).mul he
  have hSame (i : ℕ) : IdentDistrib (W i) (W 0) μ μ :=
    ⟨(hW i).aemeasurable, (hW 0).aemeasurable, (hLaw i).trans (hLaw 0).symm⟩
  have hcenter (n : ℕ) (ω : Ω) :
      AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P g n ω = g n ω := by
    simp only [AsymptoticStatistics.EmpiricalProcess.centeredScalarRow, show (∫ z, g n z ∂P) = 0 from hMean n,
      sub_zero]
  have hv : Tendsto (fun n => ∫ ω, (AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P g n ω)^2 ∂P)
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [hcenter] using hVar
  have hL := AsymptoticStatistics.EmpiricalProcess.tendstoInDistribution_triangular_iid_lindeberg_real
    P μ W hW hInd hSame (hLaw 0) g hg hMom hv ?_
  · simpa only [g, hMean, sub_zero, smul_eq_mul, Real.toNNReal_one] using hL
  · intro ε hε
    simpa only [hcenter] using
      series_weighted_lindeberg P hX he hTails w hw A hA hRate hC hSecond ε hε

end Hansen_METRICS.Ch20
