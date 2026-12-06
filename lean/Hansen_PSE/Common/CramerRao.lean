import Hansen_PSE.Common.MultivariateGaussian
import StatLean.AsymptoticStatistics.ParametricFamily.Defs
import StatLean.AsymptoticStatistics.ForMathlib.PiWithDensity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Shared Piece: Cramér-Rao Lower Bound and Score Regularity.

Provides reusable score, Fisher-information, and Cramér-Rao lower bound infrastructure
for dominated parametric families `AsymptoticStatistics.ParametricFamily`:
* `obsScore`, `sampleScoreTuple`, `fisherInfo`: single-observation score, `n`-sample score, and
  single-observation Fisher information matrix.
* `integrable_and_integral_obsScore_eq_zero`: zero-mean score identity (PSE Theorem 10.4).
* `memLp_obsScore_two_of_posDef`: positive definiteness of `fisherInfo` + `L¹` score implies
  `MemLp (obsScore f θ₀) 2 Q`.
* `sampleScoreTuple_moments`: `L²` integrability, zero mean, and covariance `(n : ℝ) • I` of the
  `n`-observation sample score under `P_{θ₀}^⊗n`.
* `cramer_rao_transformed` (PSE Theorem 10.7) and `cramer_rao` (PSE Theorem 10.6): proved via
  the `L²` projection residual `R(x) = β̃(x) - n⁻¹ Hᵀ I⁻¹ S_n(x)` and `covMatrix_posSemidef`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Common

open AsymptoticStatistics

/-- Single-observation log-likelihood score `∇_θ log f(θ, x)` in `ℝ^m`. -/
def obsScore {𝒳 : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : 𝒳) : EuclideanSpace ℝ (Fin m) :=
  gradient (fun u => Real.log (f u x)) θ

/-- `n`-observation sample score `S_n(θ)(x) = ∑_{i : Fin n} ∇_θ log f(θ, x_i)` on `Fin n → 𝒳`. -/
def sampleScoreTuple {𝒳 : Type*} {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : Fin n → 𝒳) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin n, obsScore f θ (x i)

/-- Single-observation Fisher information matrix `I(θ) = E_Q[s(θ, X) s(θ, X)ᵀ]`. -/
def fisherInfo {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (Q : Measure 𝒳) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => ∫ x, obsScore f θ x a * obsScore f θ x b ∂Q

/-- Probability-measure instance for `μ.withDensity (ENNReal.ofReal ∘ M.density θ)` when `IsPDFOf M μ`. -/
theorem isProbabilityMeasure_withDensity_parametric
    {𝒳 Θ : Type*} [MeasurableSpace 𝒳]
    (M : ParametricFamily 𝒳 Θ) (μ : Measure 𝒳) (hPDF : IsPDFOf M μ) (θ : Θ) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (M.density θ x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hPDF.density_integrable θ)
      (Eventually.of_forall (M.density_nonneg θ)),
    hPDF.density_integral_eq_one θ, ENNReal.ofReal_one]

/-- A Fréchet derivative `f' x : ℝ^m →L[ℝ] F` of `u ↦ g u x` at `θ₀` is `μ`-a.e. strongly
measurable whenever `u ↦ g u ·` is a.e.-measurable on `ball θ₀ r` (`r > 0`) and `HasFDerivAt` holds
`μ`-a.e. -/
lemma aestronglyMeasurable_fderiv_of_hasFDerivAt
    {𝒳 F : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {m : ℕ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {g : EuclideanSpace ℝ (Fin m) → 𝒳 → F}
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hg_meas : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (g θ) μ)
    {g' : 𝒳 → EuclideanSpace ℝ (Fin m) →L[ℝ] F}
    (hg_diff : ∀ᵐ x ∂μ, HasFDerivAt (fun u => g u x) (g' x) θ₀) :
    AEStronglyMeasurable g' μ := by
  obtain ⟨K, hK⟩ := exists_nat_gt r⁻¹
  have hstep_lt : ∀ k : ℕ, (((k + K : ℕ) : ℝ) + 1)⁻¹ < r := by
    intro k
    rw [inv_lt_comm₀ (by positivity) hr]
    calc r⁻¹ < (K : ℝ) := hK
      _ ≤ ((k + K : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.le_add_left K k).trans (Nat.le_succ _)
  have hseq_zero : Tendsto (fun k : ℕ => (((k + K : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => inv_ne_zero (by positivity)⟩
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h1.comp (tendsto_add_atTop_nat K)
  have hcoord : ∀ j : Fin m,
      AEStronglyMeasurable (fun x => g' x (EuclideanSpace.single j 1)) μ := by
    intro j
    let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
    let dq : ℕ → 𝒳 → F := fun k x =>
      (((k + K : ℕ) : ℝ) + 1) •
        (g (θ₀ + (((k + K : ℕ) : ℝ) + 1)⁻¹ • ej) x - g θ₀ x)
    have hdq_aem : ∀ k, AEStronglyMeasurable (dq k) μ := by
      intro k
      have hmem1 : θ₀ + (((k + K : ℕ) : ℝ) + 1)⁻¹ • ej ∈ Metric.ball θ₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have hej : ‖ej‖ ≤ 1 := by simp [ej]
        calc (((k + K : ℕ) : ℝ) + 1)⁻¹ * ‖ej‖
            ≤ (((k + K : ℕ) : ℝ) + 1)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hej (by positivity)
          _ < r := by simpa using hstep_lt k
      have hmem0 : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
      exact (((hg_meas _ hmem1).aestronglyMeasurable.sub
        (hg_meas _ hmem0).aestronglyMeasurable).const_smul _)
    have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun k => dq k x) atTop (𝓝 (g' x ej)) := by
      filter_upwards [hg_diff] with x hx
      have hline : HasDerivAt (fun t : ℝ => θ₀ + t • ej) ej 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add θ₀
      have hx' : HasFDerivAt (fun u => g u x) (g' x) (θ₀ + (0 : ℝ) • ej) := by
        simpa using hx
      have h1d : HasDerivAt (fun t : ℝ => g (θ₀ + t • ej) x) (g' x ej) 0 := by
        simpa [Function.comp_def] using hx'.comp_hasDerivAt 0 hline
      have hslope := h1d.tendsto_slope_zero.comp hseq_zero
      refine hslope.congr fun k => ?_
      simp [dq]
    exact aestronglyMeasurable_of_tendsto_ae atTop hdq_aem hae_lim
  have hdecomp : g' = fun x => ∑ j : Fin m,
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).smulRight
        (g' x (EuclideanSpace.single j 1)) := by
    ext x v
    have hv : v = ∑ j : Fin m, v j • EuclideanSpace.single j 1 := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hdecomp]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
  let buildCLM : F →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) F
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  exact buildCLM.continuous.comp_aestronglyMeasurable (hcoord j)

/-- Zero-mean score identity (core of Theorem 10.4): under dominated differentiability of
`θ ↦ M.density θ x` on `ball θ₀ r` (`r > 0`) and strict positivity `0 < M.density θ x`, the
single-observation score at `θ₀` is integrable and has mean zero under `P_{θ₀}`. -/
theorem integrable_and_integral_obsScore_eq_zero
    {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝒳)
    (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x) :
    let Q := μ.withDensity (fun x => ENNReal.ofReal (M.density θ₀ x))
    Integrable (obsScore M.density θ₀) Q ∧
      (∫ x, obsScore M.density θ₀ x ∂Q) = 0 := by
  intro Q
  have hball_nhds : Metric.ball θ₀ r ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hr
  have hf'_aesm : AEStronglyMeasurable (f' θ₀) μ :=
    aestronglyMeasurable_fderiv_of_hasFDerivAt hr
      (fun θ _ => (M.density_meas θ).aemeasurable)
      (hf_diff.mono fun x hx => hx θ₀ (Metric.mem_ball_self hr))
  have hderiv_int : HasFDerivAt (fun θ => ∫ x, M.density θ x ∂μ) (∫ x, f' θ₀ x ∂μ) θ₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hball_nhds
      (Eventually.of_forall fun θ => (M.density_meas θ).aestronglyMeasurable)
      (hPDF.density_integrable θ₀) hf'_aesm hf_bound hF_int hf_diff
  have hconst_int : HasFDerivAt (fun θ => ∫ x, M.density θ x ∂μ)
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) θ₀ := by
    have heq : (fun θ => ∫ x, M.density θ x ∂μ) =ᶠ[𝓝 θ₀] fun _ => (1 : ℝ) :=
      Eventually.of_forall fun θ => hPDF.density_integral_eq_one θ
    exact (hasFDerivAt_const (1 : ℝ) θ₀).congr_of_eventuallyEq heq
  have hint_f'_zero : (∫ x, f' θ₀ x ∂μ) = 0 := hderiv_int.unique hconst_int
  have hf'_int : Integrable (f' θ₀) μ := by
    refine hF_int.mono' hf'_aesm ?_
    filter_upwards [hf_bound] with x hx
    exact hx θ₀ (Metric.mem_ball_self hr)
  let D : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toLinearIsometry.toContinuousLinearMap
  have hsmul_eq : (fun x => (ENNReal.ofReal (M.density θ₀ x)).toReal • obsScore M.density θ₀ x)
      =ᵐ[μ] fun x => D (f' θ₀ x) := by
    filter_upwards [hf_diff] with x hx
    have hpos : 0 < M.density θ₀ x := hf_pos θ₀ x
    have hlog : HasFDerivAt (fun u => Real.log (M.density u x))
        ((M.density θ₀ x)⁻¹ • f' θ₀ x) θ₀ :=
      (hx θ₀ (Metric.mem_ball_self hr)).log hpos.ne'
    dsimp [obsScore, D]
    rw [ENNReal.toReal_ofReal hpos.le, gradient, hlog.fderiv, map_smul,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hDsymm_int : Integrable (fun x => D (f' θ₀ x)) μ := D.integrable_comp hf'_int
  have hdens_meas : Measurable (fun x => ENNReal.ofReal (M.density θ₀ x)) :=
    (M.density_meas θ₀).ennreal_ofReal
  have hdens_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (M.density θ₀ x) < ∞ :=
    ae_of_all μ fun _ => ENNReal.ofReal_lt_top
  have hs_int : Integrable (obsScore M.density θ₀) Q :=
    (integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt_top).mpr
      (hDsymm_int.congr hsmul_eq.symm)
  have hs_zero : (∫ x, obsScore M.density θ₀ x ∂Q) = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top,
      integral_congr_ae hsmul_eq,
      D.integral_comp_comm hf'_int,
      hint_f'_zero, map_zero]
  exact ⟨hs_int, hs_zero⟩

/-- Positive definiteness of `fisherInfo f θ₀ Q` together with `L¹` integrability of `obsScore`
implies square-integrability `MemLp (obsScore f θ₀) 2 Q` (since non-integrable coordinates would
have zero Bochner integral on the diagonal, contradicting `PosDef`). -/
lemma memLp_obsScore_two_of_posDef
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (hs_int : Integrable (obsScore f θ₀) Q)
    (hI : (fisherInfo f θ₀ Q).PosDef) :
    MemLp (obsScore f θ₀) 2 Q := by
  have hcoord : ∀ a : Fin m, MemLp (fun x => (obsScore f θ₀ x).ofLp a) 2 Q := by
    intro a
    have ha_int : Integrable (fun x => (obsScore f θ₀ x).ofLp a) Q :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp hs_int
    have hdiag_pos : 0 < fisherInfo f θ₀ Q a a := by
      have hne : (Pi.single a (1 : ℝ) : Fin m → ℝ) ≠ 0 := fun h0 => by
        simpa using congrFun h0 a
      have hpos := hI.dotProduct_mulVec_pos hne
      simpa [dotProduct, mulVec, Pi.single_apply] using hpos
    have hsq_int : Integrable (fun x => ((obsScore f θ₀ x).ofLp a) ^ 2) Q := by
      have hmul_int : Integrable (fun x => (obsScore f θ₀ x).ofLp a * (obsScore f θ₀ x).ofLp a) Q := by
        by_contra hnot
        dsimp [fisherInfo] at hdiag_pos
        rw [integral_undef hnot] at hdiag_pos
        exact lt_irrefl 0 hdiag_pos
      simpa [sq] using hmul_int
    exact (memLp_two_iff_integrable_sq ha_int.aestronglyMeasurable).mpr hsq_int
  let emb : Fin m → ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    fun a => (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single a (1 : ℝ))
  have hdecomp : obsScore f θ₀ = fun x =>
      ∑ a : Fin m, emb a ((obsScore f θ₀ x).ofLp a) := by
    ext x b
    simp [emb, Pi.single_apply]
  rw [hdecomp]
  exact memLp_finsetSum Finset.univ fun a _ =>
    ContinuousLinearMap.comp_memLp' (emb a) (hcoord a)

/-- Lift a `μ`-a.e. property to all `n` coordinates simultaneously under `Measure.pi (fun _ => μ)`
for any `SigmaFinite` measure `μ`. -/
lemma ae_pi_forall_of_ae {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {n : ℕ} {p : 𝒳 → Prop} (hp : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ i : Fin n, p (x i) := by
  rw [ae_all_iff]
  intro i
  obtain ⟨N, hsub, _hN_meas, hN_null⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hp)
  let R_i : Set (Fin n → 𝒳) := Set.univ.pi (fun j : Fin n => if j = i then N else Set.univ)
  have hR_sub : {x : Fin n → 𝒳 | ¬ p (x i)} ⊆ R_i := by
    intro x hx j _
    by_cases hji : j = i
    · subst hji; simp [hsub hx]
    · simp [hji]
  have hR_null : (Measure.pi fun _ : Fin n => μ) R_i = 0 := by
    dsimp [R_i]
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hN_null])
  exact mem_ae_iff.mpr (measure_mono_null hR_sub hR_null)

/-- Mean, `L²` integrability, and covariance `(n : ℝ) • I` of the `n`-observation sample score
under `P₀^⊗n`. -/
lemma sampleScoreTuple_moments
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure 𝒳} [IsProbabilityMeasure P₀]
    {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (hs_L2 : MemLp (obsScore f θ₀) 2 P₀)
    (hs_zero : (∫ y, obsScore f θ₀ y ∂P₀) = 0) :
    let P₀n := Measure.pi (fun _ : Fin n => P₀)
    MemLp (sampleScoreTuple f θ₀) 2 P₀n ∧
      (∀ b : Fin m, (∫ x, sampleScoreTuple f θ₀ x b ∂P₀n) = 0) ∧
      (∀ b₁ b₂ : Fin m,
        cov[fun x => sampleScoreTuple f θ₀ x b₁,
            fun x => sampleScoreTuple f θ₀ x b₂; P₀n] =
          (n : ℝ) * fisherInfo f θ₀ P₀ b₁ b₂) := by
  intro P₀n
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i) P₀n P₀ :=
    fun i => measurePreserving_eval (fun _ : Fin n => P₀) i
  have hterm_L2 : ∀ i : Fin n, MemLp (fun x : Fin n → 𝒳 => obsScore f θ₀ (x i)) 2 P₀n :=
    fun i => hs_L2.comp_measurePreserving (hmp i)
  have hSn_L2 : MemLp (sampleScoreTuple f θ₀) 2 P₀n :=
    memLp_finsetSum Finset.univ fun i _ => hterm_L2 i
  have hcoord_L2 : ∀ (i : Fin n) (b : Fin m),
      MemLp (fun x : Fin n → 𝒳 => (obsScore f θ₀ (x i)).ofLp b) 2 P₀n :=
    fun i b => (hterm_L2 i).eval_piLp b
  have hcoord_zero : ∀ b : Fin m, (∫ y, (obsScore f θ₀ y).ofLp b ∂P₀) = 0 := by
    intro b
    have hcomm := (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
      (hs_L2.integrable one_le_two)
    simpa [hs_zero] using hcomm
  have heval_int : ∀ (i : Fin n) {g : 𝒳 → ℝ}, AEStronglyMeasurable g P₀ →
      (∫ x : Fin n → 𝒳, g (x i) ∂P₀n) = ∫ y, g y ∂P₀ := by
    intro i g hg
    have hmap : P₀n.map (Function.eval i) = P₀ := (hmp i).map_eq
    have haesm : AEStronglyMeasurable g (P₀n.map (Function.eval i)) := by
      rwa [hmap]
    exact (integral_map (measurable_pi_apply i).aemeasurable haesm).symm.trans (by rw [hmap])
  have hSn_zero : ∀ b : Fin m, (∫ x, (sampleScoreTuple f θ₀ x).ofLp b ∂P₀n) = 0 := by
    intro b
    have hfn : (fun x : Fin n → 𝒳 => (sampleScoreTuple f θ₀ x).ofLp b) =
        fun x => ∑ i : Fin n, (obsScore f θ₀ (x i)).ofLp b := by
      ext x; simp [sampleScoreTuple]
    rw [hfn, integral_finsetSum Finset.univ fun i _ => (hcoord_L2 i b).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (heval_int i (((hs_L2.eval_piLp b).integrable one_le_two).aestronglyMeasurable)).trans
      (hcoord_zero b)
  let s_mk : 𝒳 → EuclideanSpace ℝ (Fin m) := hs_L2.aestronglyMeasurable.mk (obsScore f θ₀)
  have hs_mk_meas : StronglyMeasurable s_mk := hs_L2.aestronglyMeasurable.stronglyMeasurable_mk
  have hs_mk_ae : obsScore f θ₀ =ᵐ[P₀] s_mk := hs_L2.aestronglyMeasurable.ae_eq_mk
  have hindep_mk : iIndepFun (fun (i : Fin n) (x : Fin n → 𝒳) => s_mk (x i)) P₀n :=
    iIndepFun_pi fun _ => hs_mk_meas.measurable.aemeasurable
  refine ⟨hSn_L2, hSn_zero, fun b₁ b₂ => ?_⟩
  have hfn1 : (fun x : Fin n → 𝒳 => (sampleScoreTuple f θ₀ x).ofLp b₁) =
      ∑ i : Fin n, fun x : Fin n → 𝒳 => (obsScore f θ₀ (x i)).ofLp b₁ := by
    ext x; simp [sampleScoreTuple]
  have hfn2 : (fun x : Fin n → 𝒳 => (sampleScoreTuple f θ₀ x).ofLp b₂) =
      ∑ j : Fin n, fun x : Fin n → 𝒳 => (obsScore f θ₀ (x j)).ofLp b₂ := by
    ext x; simp [sampleScoreTuple]
  rw [hfn1, hfn2, covariance_sum_sum (fun i => hcoord_L2 i b₁) (fun j => hcoord_L2 j b₂)]
  have hinner_sum : ∀ i : Fin n,
      (∑ j : Fin n, cov[fun x : Fin n → 𝒳 => (obsScore f θ₀ (x i)).ofLp b₁,
                        fun x : Fin n → 𝒳 => (obsScore f θ₀ (x j)).ofLp b₂; P₀n]) =
        fisherInfo f θ₀ P₀ b₁ b₂ := by
    intro i
    rw [Finset.sum_eq_single i]
    · have hc := covariance_eq_sub (hcoord_L2 i b₁) (hcoord_L2 i b₂)
      have hi_zero : (∫ x : Fin n → 𝒳, (obsScore f θ₀ (x i)).ofLp b₁ ∂P₀n) = 0 :=
        (heval_int i (((hs_L2.eval_piLp b₁).integrable one_le_two).aestronglyMeasurable)).trans
          (hcoord_zero b₁)
      change cov[fun x : Fin n → 𝒳 => (obsScore f θ₀ (x i)).ofLp b₁,
        fun x : Fin n → 𝒳 => (obsScore f θ₀ (x i)).ofLp b₂; P₀n] = _ at hc ⊢
      rw [hc]
      change (∫ x : Fin n → 𝒳, (obsScore f θ₀ (x i)).ofLp b₁ *
          (obsScore f θ₀ (x i)).ofLp b₂ ∂P₀n) -
        (∫ x : Fin n → 𝒳, (obsScore f θ₀ (x i)).ofLp b₁ ∂P₀n) *
          (∫ x : Fin n → 𝒳, (obsScore f θ₀ (x i)).ofLp b₂ ∂P₀n) = _
      rw [hi_zero, zero_mul, sub_zero]
      have hprod_int : Integrable (fun y => (obsScore f θ₀ y).ofLp b₁ * (obsScore f θ₀ y).ofLp b₂) P₀ :=
        (hs_L2.eval_piLp b₁).integrable_mul (hs_L2.eval_piLp b₂)
      exact heval_int i (g := fun y => (obsScore f θ₀ y).ofLp b₁ * (obsScore f θ₀ y).ofLp b₂)
        hprod_int.aestronglyMeasurable
    · intro j _ hji
      have hind_vec : IndepFun (fun x : Fin n → 𝒳 => s_mk (x i))
          (fun x : Fin n → 𝒳 => s_mk (x j)) P₀n := hindep_mk.indepFun hji.symm
      have hind_c : IndepFun (fun x : Fin n → 𝒳 => (s_mk (x i)).ofLp b₁)
          (fun x : Fin n → 𝒳 => (s_mk (x j)).ofLp b₂) P₀n :=
        hind_vec.comp (PiLp.continuous_apply 2 _ b₁).measurable
          (PiLp.continuous_apply 2 _ b₂).measurable
      have hae_i : (fun x : Fin n → 𝒳 => (s_mk (x i)).ofLp b₁) =ᵐ[P₀n]
          fun x => (obsScore f θ₀ (x i)).ofLp b₁ :=
        ((hmp i).quasiMeasurePreserving.ae_eq_comp hs_mk_ae.symm).mono fun _ h =>
          congrArg (fun v => v.ofLp b₁) h
      have hae_j : (fun x : Fin n → 𝒳 => (s_mk (x j)).ofLp b₂) =ᵐ[P₀n]
          fun x => (obsScore f θ₀ (x j)).ofLp b₂ :=
        ((hmp j).quasiMeasurePreserving.ae_eq_comp hs_mk_ae.symm).mono fun _ h =>
          congrArg (fun v => v.ofLp b₂) h
      exact (IndepFun.congr hind_c hae_i hae_j).covariance_eq_zero (hcoord_L2 i b₁) (hcoord_L2 j b₂)
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Master Cramér-Rao Lower Bound for parameter transformations (PSE Theorem 10.7):
Let `M` be a regular positive parametric density family wrt `σ`-finite `μ`, with `I = fisherInfo`
positive definite at `θ₀`. If `β_tilde : (Fin n → 𝒳) → ℝ^k` is locally unbiased for `h(θ)` on
`ball θ₀ r` (`r > 0`), `HasFDerivAt h Hd θ₀`, `MemLp β_tilde 2 (P_{θ₀}^⊗n)`, and
`‖β_tilde x‖ * ‖∇_θ ∏_i f(θ, x_i)‖ ≤ G x` `μ^⊗n`-a.e. with `G` `μ^⊗n`-integrable, then
`(covMatrix β_tilde (P_{θ₀}^⊗n) - n⁻¹ • (Hᵀ I⁻¹ H)).PosSemidef` where `H = (clmToMatrix Hd)ᵀ`. -/
theorem cramer_rao_transformed
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m k n : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x)
    (hI : (fisherInfo M.density θ₀
      (μ.withDensity fun y => ENNReal.ofReal (M.density θ₀ y))).PosDef)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {Hd : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h Hd θ₀)
    {β_tilde : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin k)}
    (hβ_meas : Measurable β_tilde)
    (hunbiased : ∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, β_tilde x ∂Measure.pi
        (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ y))) = h θ)
    (hβ_L2 : MemLp β_tilde 2
      (Measure.pi (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ₀ y))))
    {G : (Fin n → 𝒳) → ℝ}
    (hG_int : Integrable G (Measure.pi (fun _ : Fin n => μ)))
    (hdom : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ θ ∈ Metric.ball θ₀ r,
      ‖β_tilde x‖ * ‖gradient (fun u => ∏ i : Fin n, M.density u (x i)) θ‖ ≤ G x) :
    let P₀ := μ.withDensity (fun y => ENNReal.ofReal (M.density θ₀ y))
    let I := fisherInfo M.density θ₀ P₀
    let H := (clmToMatrix Hd)ᵀ
    (covMatrix β_tilde (Measure.pi (fun _ : Fin n => P₀)) -
      (n : ℝ)⁻¹ • (Hᵀ * I⁻¹ * H)).PosSemidef := by
  intro P₀ I H
  have : ∀ θ, IsProbabilityMeasure (μ.withDensity fun y => ENNReal.ofReal (M.density θ y)) :=
    isProbabilityMeasure_withDensity_parametric M μ hPDF
  have : IsProbabilityMeasure P₀ := this θ₀
  set P₀n : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P₀)
  set μn : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => μ)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using covMatrix_posSemidef hβ_L2
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  obtain ⟨hs_int, hs_zero⟩ :=
    integrable_and_integral_obsScore_eq_zero M μ hPDF hr hf_pos hf_diff hF_int hf_bound
  have hs_L2 : MemLp (obsScore M.density θ₀) 2 P₀ := memLp_obsScore_two_of_posDef hs_int hI
  obtain ⟨hSn_L2, hSn_zero, hSn_cov⟩ := sampleScoreTuple_moments hs_L2 hs_zero (n := n)
  let F_prod : EuclideanSpace ℝ (Fin m) → (Fin n → 𝒳) → ℝ :=
    fun θ x => ∏ i : Fin n, M.density θ (x i)
  have hF_prod_pos : ∀ θ x, 0 < F_prod θ x := fun θ x =>
    Finset.prod_pos fun i _ => hf_pos θ (x i)
  have hF_prod_meas : ∀ θ, Measurable (F_prod θ) := fun θ =>
    Finset.measurable_prod Finset.univ fun i _ => (M.density_meas θ).comp (measurable_pi_apply i)
  have hpi_eq : ∀ θ,
      Measure.pi (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ y)) =
        μn.withDensity (fun x => ENNReal.ofReal (F_prod θ x)) := by
    intro θ
    have h1 := MeasureTheory.pi_withDensity_prod
      (μ := fun _ : Fin n => μ)
      (f := fun _ y => ENNReal.ofReal (M.density θ y))
      (fun _ => (M.density_meas θ).ennreal_ofReal)
    rw [← h1]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    dsimp [F_prod]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (hf_pos θ (x i)).le).symm
  let D_prod : EuclideanSpace ℝ (Fin m) → (Fin n → 𝒳) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun θ x => ∑ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, M.density θ (x j)) • f' θ (x i)
  have hae_diff_pi : ∀ᵐ x ∂μn, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => F_prod u x) (D_prod θ x) θ := by
    filter_upwards [ae_pi_forall_of_ae (n := n) hf_diff] with x hx θ hθ
    exact HasFDerivAt.finsetProd fun i _ => hx i θ hθ
  let K_deriv : EuclideanSpace ℝ (Fin m) → (Fin n → 𝒳) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    fun θ x => (D_prod θ x).smulRight (β_tilde x)
  have hae_K_diff : ∀ᵐ x ∂μn, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => F_prod u x • β_tilde x) (K_deriv θ x) θ := by
    filter_upwards [hae_diff_pi] with x hx θ hθ
    exact (hx θ hθ).smul_const (β_tilde x)
  have hae_K_bound : ∀ᵐ x ∂μn, ∀ θ ∈ Metric.ball θ₀ r, ‖K_deriv θ x‖ ≤ G x := by
    filter_upwards [hae_diff_pi, hdom] with x hx hdom_x θ hθ
    dsimp [K_deriv]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hgrad_norm : ‖D_prod θ x‖ = ‖gradient (fun u => F_prod u x) θ‖ := by
      rw [gradient, (hx θ hθ).fderiv, LinearIsometryEquiv.norm_map]
    rw [mul_comm, hgrad_norm]
    exact hdom_x θ hθ
  have hK0_aesm : AEStronglyMeasurable (K_deriv θ₀) μn :=
    aestronglyMeasurable_fderiv_of_hasFDerivAt hr
      (fun θ _ => ((hF_prod_meas θ).smul hβ_meas).aemeasurable)
      (hae_K_diff.mono fun x hx => hx θ₀ (Metric.mem_ball_self hr))
  have hF0_int : Integrable (fun x => F_prod θ₀ x • β_tilde x) μn := by
    have h1 : Integrable β_tilde (μn.withDensity fun x => ENNReal.ofReal (F_prod θ₀ x)) := by
      rw [← hpi_eq θ₀]; exact hβ_L2.integrable one_le_two
    have hm : Measurable (fun x => ENNReal.ofReal (F_prod θ₀ x)) :=
      (hF_prod_meas θ₀).ennreal_ofReal
    have hlt : ∀ᵐ x ∂μn, ENNReal.ofReal (F_prod θ₀ x) < ∞ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have h2 := (integrable_withDensity_iff_integrable_smul' hm hlt).mp h1
    refine h2.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hF_prod_pos θ₀ x).le]
  have hderiv_rhs : HasFDerivAt (fun θ => ∫ x, F_prod θ x • β_tilde x ∂μn)
      (∫ x, K_deriv θ₀ x ∂μn) θ₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds θ₀ hr)
      (Eventually.of_forall fun θ => ((hF_prod_meas θ).smul hβ_meas).aestronglyMeasurable)
      hF0_int hK0_aesm hae_K_bound hG_int hae_K_diff
  have hK0_int : Integrable (K_deriv θ₀) μn :=
    hG_int.mono' hK0_aesm (hae_K_bound.mono fun x hx => hx θ₀ (Metric.mem_ball_self hr))
  have hlhs_eq : (fun θ => ∫ x, F_prod θ x • β_tilde x ∂μn) =ᶠ[𝓝 θ₀] h := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hr] with θ hθ
    have hm : Measurable (fun x => ENNReal.ofReal (F_prod θ x)) :=
      (hF_prod_meas θ).ennreal_ofReal
    have hlt : ∀ᵐ x ∂μn, ENNReal.ofReal (F_prod θ x) < ∞ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [← hunbiased θ hθ, hpi_eq θ, integral_withDensity_eq_integral_toReal_smul hm hlt]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hF_prod_pos θ x).le]
  have hHd_eq : Hd = ∫ x, K_deriv θ₀ x ∂μn :=
    (hh_deriv.congr_of_eventuallyEq hlhs_eq).unique hderiv_rhs
  have hcov_cross : ∀ (a : Fin k) (b : Fin m),
      cov[fun x => (β_tilde x).ofLp a, fun x => (sampleScoreTuple M.density θ₀ x).ofLp b; P₀n] =
        clmToMatrix Hd a b := by
    intro a b
    let eb : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single b 1
    let eval_ab : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) eb)
    have hab_lhs : clmToMatrix Hd a b = ∫ x, eval_ab (K_deriv θ₀ x) ∂μn := by
      rw [clmToMatrix_apply, hHd_eq]
      exact (eval_ab.integral_comp_comm hK0_int).symm
    have hae_pt : (fun x => eval_ab (K_deriv θ₀ x)) =ᵐ[μn]
        fun x => (ENNReal.ofReal (F_prod θ₀ x)).toReal •
          ((β_tilde x).ofLp a * (sampleScoreTuple M.density θ₀ x).ofLp b) := by
      filter_upwards [ae_pi_forall_of_ae (n := n) hf_diff] with x hx
      rw [ENNReal.toReal_ofReal (hF_prod_pos θ₀ x).le, smul_eq_mul]
      have hsum_eb : (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M.density θ₀ (x j)) *
          (f' θ₀ (x i) eb)) =
          F_prod θ₀ x * ∑ i : Fin n, (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpos_i : 0 < M.density θ₀ (x i) := hf_pos θ₀ (x i)
        have herase : (∏ j ∈ Finset.univ.erase i, M.density θ₀ (x j)) =
            F_prod θ₀ x * (M.density θ₀ (x i))⁻¹ := by
          dsimp [F_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => M.density θ₀ (x j)) (Finset.mem_univ i)]
          field_simp [hpos_i.ne']
        have hlog_i : HasFDerivAt (fun u => Real.log (M.density u (x i)))
            ((M.density θ₀ (x i))⁻¹ • f' θ₀ (x i)) θ₀ :=
          (hx i θ₀ (Metric.mem_ball_self hr)).log hpos_i.ne'
        have hgb : (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b =
            (M.density θ₀ (x i))⁻¹ * f' θ₀ (x i) eb := by
          have hinner : ⟪gradient (fun u => Real.log (M.density u (x i))) θ₀, eb⟫ =
              ((M.density θ₀ (x i))⁻¹ • f' θ₀ (x i)) eb := by
            rw [gradient, hlog_i.fderiv, InnerProductSpace.toDual_symm_apply]
          have heb : ⟪gradient (fun u => Real.log (M.density u (x i))) θ₀, eb⟫ =
              (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b := by
            rw [PiLp.inner_apply]; simp [eb]
          simpa [heb] using hinner
        rw [herase, hgb]
        ring
      have hLHS : eval_ab (K_deriv θ₀ x) =
          (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M.density θ₀ (x j)) * (f' θ₀ (x i) eb)) *
            (β_tilde x).ofLp a := by
        simp [eval_ab, K_deriv, D_prod]
      have hSn_b : (sampleScoreTuple M.density θ₀ x).ofLp b =
          ∑ i : Fin n, (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b := by
        simp [sampleScoreTuple, obsScore]
      rw [hLHS, hsum_eb, hSn_b]
      ring
    have hint_P0n : clmToMatrix Hd a b =
        ∫ x, (β_tilde x).ofLp a * (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n := by
      rw [hab_lhs, integral_congr_ae hae_pt]
      have hm : Measurable (fun x => ENNReal.ofReal (F_prod θ₀ x)) :=
        (hF_prod_meas θ₀).ennreal_ofReal
      have hlt : ∀ᵐ x ∂μn, ENNReal.ofReal (F_prod θ₀ x) < ∞ :=
        ae_of_all _ fun _ => ENNReal.ofReal_lt_top
      rw [← integral_withDensity_eq_integral_toReal_smul hm hlt, ← hpi_eq θ₀]
    have hc := covariance_eq_sub (hβ_L2.eval_piLp a) (hSn_L2.eval_piLp b)
    have hzero_b : (∫ x, (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n) = 0 := hSn_zero b
    change cov[fun x => (β_tilde x).ofLp a,
        fun x => (sampleScoreTuple M.density θ₀ x).ofLp b; P₀n] =
      (∫ x, (β_tilde x).ofLp a * (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n) -
        (∫ x, (β_tilde x).ofLp a ∂P₀n) *
          (∫ x, (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n) at hc
    rw [hc, hzero_b, mul_zero, sub_zero, hint_P0n]
  -- Zero-block-matrix projection residual `R(x) := β_tilde x - A (S_n x)`:
  set J_mat : Matrix (Fin k) (Fin m) ℝ := clmToMatrix Hd
  have hHT_eq : Hᵀ = J_mat := by dsimp [H]; rw [transpose_transpose]
  have hH_eq : H = J_matᵀ := rfl
  have hIinv_sym : (I⁻¹)ᵀ = I⁻¹ := by
    have hh := hI.inv.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
  have hIdet_unit : IsUnit I.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
  have hI_inv_mul : I⁻¹ * I = 1 := Matrix.nonsing_inv_mul I hIdet_unit
  let A : Matrix (Fin k) (Fin m) ℝ := (n : ℝ)⁻¹ • (J_mat * I⁻¹)
  let R : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin k) :=
    fun x => β_tilde x - ProbabilityTheory.matrixToEuclideanCLMRect A (sampleScoreTuple M.density θ₀ x)
  have hASn_L2 : MemLp (fun x => ProbabilityTheory.matrixToEuclideanCLMRect A
      (sampleScoreTuple M.density θ₀ x)) 2 P₀n :=
    ContinuousLinearMap.comp_memLp' (ProbabilityTheory.matrixToEuclideanCLMRect A) hSn_L2
  have hR_L2 : MemLp R 2 P₀n := hβ_L2.sub hASn_L2
  have hR_psd : (covMatrix R P₀n).PosSemidef := covMatrix_posSemidef hR_L2
  suffices hcov_eq : covMatrix R P₀n =
      covMatrix β_tilde P₀n - (n : ℝ)⁻¹ • (Hᵀ * I⁻¹ * H) by
    rwa [← hcov_eq]
  ext a₁ a₂
  rw [hHT_eq, hH_eq]
  simp only [covMatrix, of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hRa : ∀ (a : Fin k), (fun x => (R x).ofLp a) =
      (fun x => (β_tilde x).ofLp a) - ∑ b : Fin m, fun x => A a b * (sampleScoreTuple M.density θ₀ x).ofLp b := by
    intro a
    ext x
    simp [R, mulVec, dotProduct]
  have hsum_L2 : ∀ a : Fin k,
      MemLp (∑ b : Fin m, fun x => A a b * (sampleScoreTuple M.density θ₀ x).ofLp b) 2 P₀n := by
    intro a
    have hfn : (∑ b : Fin m, fun x : Fin n → 𝒳 => A a b * (sampleScoreTuple M.density θ₀ x).ofLp b) =
        fun x : Fin n → 𝒳 => ∑ b : Fin m, A a b * (sampleScoreTuple M.density θ₀ x).ofLp b := by
      ext x; simp
    rw [hfn]
    exact memLp_finsetSum Finset.univ fun b _ => (hSn_L2.eval_piLp b).const_mul (A a b)
  change cov[fun x => (R x).ofLp a₁, fun x => (R x).ofLp a₂; P₀n] = _
  rw [hRa a₁, hRa a₂,
    covariance_sub_left (hβ_L2.eval_piLp a₁) (hsum_L2 a₁)
      ((hβ_L2.eval_piLp a₂).sub (hsum_L2 a₂)),
    covariance_sub_right (hβ_L2.eval_piLp a₁) (hβ_L2.eval_piLp a₂) (hsum_L2 a₂),
    covariance_sub_right (hsum_L2 a₁) (hβ_L2.eval_piLp a₂) (hsum_L2 a₂)]
  have hterm1 : cov[fun x => (β_tilde x).ofLp a₁,
      ∑ b : Fin m, fun x => A a₂ b * (sampleScoreTuple M.density θ₀ x).ofLp b; P₀n] =
      (J_mat * Aᵀ) a₁ a₂ := by
    rw [covariance_sum_right (fun b => (hSn_L2.eval_piLp b).const_mul (A a₂ b))
      (hβ_L2.eval_piLp a₁)]
    simp only [Matrix.mul_apply, transpose_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [covariance_const_mul_right, hcov_cross a₁ b, mul_comm]
  have hterm2 : cov[∑ b : Fin m, fun x => A a₁ b * (sampleScoreTuple M.density θ₀ x).ofLp b,
      fun x => (β_tilde x).ofLp a₂; P₀n] = (A * J_matᵀ) a₁ a₂ := by
    rw [covariance_comm,
      covariance_sum_right (fun b => (hSn_L2.eval_piLp b).const_mul (A a₁ b))
        (hβ_L2.eval_piLp a₂)]
    simp only [Matrix.mul_apply, transpose_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [covariance_const_mul_right, hcov_cross a₂ b]
  have hterm3 : cov[∑ b₁ : Fin m, fun x => A a₁ b₁ * (sampleScoreTuple M.density θ₀ x).ofLp b₁,
      ∑ b₂ : Fin m, fun x => A a₂ b₂ * (sampleScoreTuple M.density θ₀ x).ofLp b₂; P₀n] =
      (n : ℝ) * (A * I * Aᵀ) a₁ a₂ := by
    rw [covariance_sum_sum (fun b₁ => (hSn_L2.eval_piLp b₁).const_mul (A a₁ b₁))
      (fun b₂ => (hSn_L2.eval_piLp b₂).const_mul (A a₂ b₂))]
    have hmat_expand : (A * I * Aᵀ) a₁ a₂ =
        ∑ b₁ : Fin m, ∑ b₂ : Fin m, A a₁ b₁ * A a₂ b₂ * I b₁ b₂ := by
      simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      ring
    rw [hmat_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hSn_cov b₁ b₂]
    ring
  have hAT : Aᵀ = (n : ℝ)⁻¹ • (I⁻¹ * J_matᵀ) := by
    change ((n : ℝ)⁻¹ • (J_mat * I⁻¹))ᵀ = _
    rw [transpose_smul, transpose_mul, hIinv_sym]
  have hJA : J_mat * Aᵀ = (n : ℝ)⁻¹ • (J_mat * I⁻¹ * J_matᵀ) := by
    rw [hAT, Matrix.mul_smul, Matrix.mul_assoc]
  have hAJ : A * J_matᵀ = (n : ℝ)⁻¹ • (J_mat * I⁻¹ * J_matᵀ) := by
    dsimp [A]
    rw [Matrix.smul_mul]
  have hAIA : (n : ℝ) • (A * I * Aᵀ) = (n : ℝ)⁻¹ • (J_mat * I⁻¹ * J_matᵀ) := by
    rw [hAT]
    dsimp [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
    have hscalar : (n : ℝ) * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
      field_simp [hn_real_pos.ne']
    have hmat : J_mat * I⁻¹ * I * (I⁻¹ * J_matᵀ) = J_mat * I⁻¹ * J_matᵀ := by
      rw [Matrix.mul_assoc J_mat I⁻¹ I, hI_inv_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hscalar, hmat]
  have h1 : (J_mat * Aᵀ) a₁ a₂ = (n : ℝ)⁻¹ * (J_mat * I⁻¹ * J_matᵀ) a₁ a₂ := by
    rw [hJA]; rfl
  have h2 : (A * J_matᵀ) a₁ a₂ = (n : ℝ)⁻¹ * (J_mat * I⁻¹ * J_matᵀ) a₁ a₂ := by
    rw [hAJ]; rfl
  have h3 : (n : ℝ) * (A * I * Aᵀ) a₁ a₂ = (n : ℝ)⁻¹ * (J_mat * I⁻¹ * J_matᵀ) a₁ a₂ := by
    change ((n : ℝ) • (A * I * Aᵀ)) a₁ a₂ = _
    rw [hAIA]; rfl
  rw [hterm1, hterm2, hterm3, h1, h2, h3]
  ring

/-- Untransformed Cramér-Rao Lower Bound (PSE Theorem 10.6): special case `h = id` of
`cramer_rao_transformed`, yielding `(covMatrix θ_tilde (P_{θ₀}^⊗n) - ((n : ℝ) • I)⁻¹).PosSemidef`. -/
theorem cramer_rao
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m n : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x)
    (hI : (fisherInfo M.density θ₀
      (μ.withDensity fun y => ENNReal.ofReal (M.density θ₀ y))).PosDef)
    {θ_tilde : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m)}
    (hθ_meas : Measurable θ_tilde)
    (hunbiased : ∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, θ_tilde x ∂Measure.pi
        (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ y))) = θ)
    (hθ_L2 : MemLp θ_tilde 2
      (Measure.pi (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ₀ y))))
    {G : (Fin n → 𝒳) → ℝ}
    (hG_int : Integrable G (Measure.pi (fun _ : Fin n => μ)))
    (hdom : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ θ ∈ Metric.ball θ₀ r,
      ‖θ_tilde x‖ * ‖gradient (fun u => ∏ i : Fin n, M.density u (x i)) θ‖ ≤ G x) :
    let P₀ := μ.withDensity (fun y => ENNReal.ofReal (M.density θ₀ y))
    let I := fisherInfo M.density θ₀ P₀
    (covMatrix θ_tilde (Measure.pi (fun _ : Fin n => P₀)) - ((n : ℝ) • I)⁻¹).PosSemidef := by
  intro P₀ I
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : IsProbabilityMeasure P₀ := isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
    simpa using covMatrix_posSemidef hθ_L2
  have hcr := cramer_rao_transformed M hPDF hr hf_pos hf_diff hF_int hf_bound hI
    (hasFDerivAt_id θ₀) hθ_meas hunbiased hθ_L2 hG_int hdom
  have hid_mat : clmToMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) = 1 := by
    rw [← clmToMatrix_matrixToEuclideanCLMRect 1]
    congr 1
    ext x i
    have hmat := ProbabilityTheory.ofLp_matrixToEuclideanCLMRect (1 : Matrix (Fin m) (Fin m) ℝ) x
    exact (congrFun (hmat.trans (Matrix.one_mulVec x.ofLp)) i).symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hIdet : IsUnit I.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
  have hinv_nsmul : ((n : ℝ) • I)⁻¹ = (n : ℝ)⁻¹ • I⁻¹ := by
    let _ : Invertible (n : ℝ) := invertibleOfNonzero hn_ne
    simpa [invOf_eq_inv] using Matrix.inv_smul I (n : ℝ) hIdet
  dsimp only at hcr
  rwa [hid_mat, transpose_one, transpose_one, Matrix.one_mul, Matrix.mul_one, ← hinv_nsmul] at hcr

end Hansen_PSE.Common
