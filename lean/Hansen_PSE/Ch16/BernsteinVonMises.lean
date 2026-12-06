/-
Hansen (2022), *Probability and Statistics for Economists*, Chapter 16:
Theorem 16.2 (Pointwise Bernstein-von Mises Posterior Density Asymptotics) and
Theorem 16.3 (Asymptotic Equivalence and Normality of the Posterior Mean).
-/
import Hansen_PSE.Ch16.BernsteinVonMisesCore
import Hansen_PSE.Common.UniformLLN
import Hansen_PSE.Common.TendstoInMeasure
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.StochasticOrder
import Hansen_PSE.Ch08.CLTAndContinuousMapping
import Hansen_PSE.Ch08.StochasticOrders
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace Hansen_PSE.Ch16

open Hansen_PSE.Common Hansen_PSE.Ch08

/-! ### 1. Extended-Norm Uniform Hessian Discrepancy -/

/-- PSE Theorem 16.2. Extended-norm uniform discrepancy
`sup_{θ ∈ U} ‖n⁻¹ ∂²ℓ_n(θ) + H(θ)‖ₑ` of the normalized sample log-likelihood Hessian. -/
def hessianSupEnorm {k : ℕ} {𝒳 Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin k))) (f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ)
    (H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ)
    (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ θ ∈ U, ‖(n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) θ + H θ‖ₑ

/-- PSE Theorem 16.2. Vanishing tail probability of `hessianSupEnorm` implies convergence in
measure of its clamped real truncation `(min 1 (hessianSupEnorm U f H X n ω)).toReal` to `0`. -/
lemma tendstoInMeasure_clamp_hessianSupEnorm {k : ℕ} {𝒳 Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ}
    {H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    {X : ℕ → Ω → 𝒳}
    (hH_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ hessianSupEnorm U f H X n ω}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω => (min 1 (hessianSupEnorm U f H X n ω)).toReal) atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  by_cases hε1 : 1 < ε
  · have hempty : ∀ n : ℕ,
        {ω : Ω | ε ≤ ‖(min 1 (hessianSupEnorm U f H X n ω)).toReal - (0 : ℝ)‖} = ∅ := by
      intro n
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Set.mem_empty_iff_false, iff_false, not_le]
      have hle1 : (min 1 (hessianSupEnorm U f H X n ω)).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left _ _)
      exact hle1.trans_lt hε1
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  · have hε_le1 : ε ≤ 1 := not_lt.mp hε1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hH_unif ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hω ⊢
    have h1 : ENNReal.ofReal ε ≤ min 1 (hessianSupEnorm U f H X n ω) := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))]
      exact ENNReal.ofReal_le_ofReal hω
    exact h1.trans (min_le_right _ _)

/-- PSE Theorem 16.2. Whenever `(min 1 (hessianSupEnorm U f H X n ω)).toReal < 1`, the operator
norm `‖n⁻¹ ∂²ℓ_n(θ) + H(θ)‖` is uniformly bounded by that clamped truncation across `θ ∈ U`. -/
lemma hessianMatrix_bound_of_clamp_lt_one {k : ℕ} {𝒳 Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ}
    {H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    {X : ℕ → Ω → 𝒳} {n : ℕ} {ω : Ω}
    (hlt : (min 1 (hessianSupEnorm U f H X n ω)).toReal < 1) :
    ∀ θ ∈ U, ‖(n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) θ + H θ‖ ≤
      (min 1 (hessianSupEnorm U f H X n ω)).toReal := by
  intro θ hθ
  have hsup_lt_one : hessianSupEnorm U f H X n ω < 1 := by
    by_contra hge
    have hge1 : (1 : ℝ≥0∞) ≤ hessianSupEnorm U f H X n ω := not_lt.mp hge
    rw [min_eq_left hge1, ENNReal.toReal_one] at hlt
    exact lt_irrefl 1 hlt
  have hmin_eq : min 1 (hessianSupEnorm U f H X n ω) = hessianSupEnorm U f H X n ω :=
    min_eq_right hsup_lt_one.le
  have hle_sup : ‖(n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) θ + H θ‖ₑ ≤
      min 1 (hessianSupEnorm U f H X n ω) := by
    rw [hmin_eq]
    exact le_biSup
      (fun u => ‖(n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) u + H u‖ₑ) hθ
  have htop : min 1 (hessianSupEnorm U f H X n ω) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have htr := ENNReal.toReal_mono htop hle_sup
  rwa [toReal_enorm] at htr

/-! ### 2. Measurability of Recentered Posterior Density and Posterior Mean -/

/-- PSE Theorem 16.2. Almost-everywhere strong measurability of the recentered posterior density,
the posterior mean vector, and `√n (θ̄_n - θ̂_n)`. -/
lemma aestronglyMeasurable_posterior_quantities {k : ℕ} {𝒳 Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_meas : MeasurableSet Θ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {prior : EuclideanSpace ℝ (Fin k) → ℝ} (hprior_meas : Measurable prior)
    {X : ℕ → Ω → 𝒳} (hX_aem : ∀ i, AEMeasurable (X i) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hθ_aem : ∀ n, AEMeasurable (θ_hat n) P)
    (n : ℕ) :
    (∀ ζ : EuclideanSpace ℝ (Fin k),
      AEStronglyMeasurable (fun ω => recenteredPosteriorDensity Θ f prior X θ_hat n ω ζ) P) ∧
    AEStronglyMeasurable (fun ω => posteriorMeanVec Θ f prior X n ω) P ∧
    AEStronglyMeasurable
      (fun ω => Real.sqrt n • (posteriorMeanVec Θ f prior X n ω - θ_hat n ω)) P := by
  let X' : ℕ → Ω → 𝒳 := fun i => (hX_aem i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hX_aem i).measurable_mk
  have hX'_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, X' i ω = X i ω :=
    ae_all_iff.mpr fun i => (hX_aem i).ae_eq_mk.symm
  let θ' : Ω → EuclideanSpace ℝ (Fin k) := (hθ_aem n).mk (θ_hat n)
  have hθ'_meas : Measurable θ' := (hθ_aem n).measurable_mk
  have hθ'_ae : ∀ᵐ ω ∂P, θ' ω = θ_hat n ω := (hθ_aem n).ae_eq_mk.symm
  -- Joint measurability on `Ω × EuclideanSpace ℝ (Fin k)`:
  have hprod_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin k) =>
      sampleLikelihood f X' n p.1 p.2 * prior p.2) := by
    refine (Finset.measurable_prod _ fun i _ => ?_).mul (hprior_meas.comp measurable_snd)
    exact hf_meas.comp (measurable_snd.prodMk ((hX'_meas i).comp measurable_fst))
  have hind_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin k) =>
      Θ.indicator (fun θ => sampleLikelihood f X' n p.1 θ * prior θ) p.2) := by
    have hset : MeasurableSet ((Prod.snd : Ω × EuclideanSpace ℝ (Fin k) → _) ⁻¹' Θ) :=
      measurable_snd hΘ_meas
    have heq : (fun p : Ω × EuclideanSpace ℝ (Fin k) =>
        Θ.indicator (fun θ => sampleLikelihood f X' n p.1 θ * prior θ) p.2) =
        ((Prod.snd : Ω × EuclideanSpace ℝ (Fin k) → _) ⁻¹' Θ).indicator
          (fun p => sampleLikelihood f X' n p.1 p.2 * prior p.2) := by
      ext ⟨ω, θ⟩; by_cases hθ : θ ∈ Θ <;> simp [hθ]
    rw [heq]
    exact hprod_meas.indicator hset
  have hm'_sm : StronglyMeasurable (fun ω => marginalLikelihood Θ f prior X' n ω) := by
    have heq : (fun ω => marginalLikelihood Θ f prior X' n ω) =
        fun ω => ∫ θ, Θ.indicator (fun u => sampleLikelihood f X' n ω u * prior u) θ := by
      ext ω; rw [marginalLikelihood, integral_indicator hΘ_meas]
    rw [heq]
    exact hind_meas.stronglyMeasurable.integral_prod_right
  have hm'_meas : Measurable (fun ω => marginalLikelihood Θ f prior X' n ω) := hm'_sm.measurable
  have hpost'_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin k) =>
      posteriorDensity Θ f prior X' n p.1 p.2) := by
    have hset : MeasurableSet ((Prod.snd : Ω × EuclideanSpace ℝ (Fin k) → _) ⁻¹' Θ) :=
      measurable_snd hΘ_meas
    have heq : (fun p : Ω × EuclideanSpace ℝ (Fin k) =>
        posteriorDensity Θ f prior X' n p.1 p.2) =
        ((Prod.snd : Ω × EuclideanSpace ℝ (Fin k) → _) ⁻¹' Θ).indicator
          (fun p => sampleLikelihood f X' n p.1 p.2 * prior p.2 /
            marginalLikelihood Θ f prior X' n p.1) := by
      ext ⟨ω, θ⟩; by_cases hθ : θ ∈ Θ <;> simp [posteriorDensity, hθ]
    rw [heq]
    exact (hprod_meas.div (hm'_meas.comp measurable_fst)).indicator hset
  have hmean'_sm : StronglyMeasurable (fun ω => posteriorMeanVec Θ f prior X' n ω) :=
    (hpost'_meas.smul measurable_snd).stronglyMeasurable.integral_prod_right
  have hmean_aesm : AEStronglyMeasurable (fun ω => posteriorMeanVec Θ f prior X n ω) P := by
    refine hmean'_sm.aestronglyMeasurable.congr ?_
    filter_upwards [hX'_ae] with ω hω
    have hL_eq : sampleLikelihood f X' n ω = sampleLikelihood f X n ω := by
      ext θ; simp [sampleLikelihood, hω]
    simp [posteriorMeanVec, posteriorDensity, marginalLikelihood, hL_eq]
  have hdiff_aesm : AEStronglyMeasurable
      (fun ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ_hat n ω)) P :=
    (hmean_aesm.sub (hθ_aem n).aestronglyMeasurable).const_smul (Real.sqrt (n : ℝ))
  refine ⟨fun ζ => ?_, hmean_aesm, hdiff_aesm⟩
  have hrec'_meas : Measurable (fun ω =>
      (n : ℝ) ^ (-(k : ℝ) / 2) *
        posteriorDensity Θ f prior X' n ω (θ' ω - (Real.sqrt (n : ℝ))⁻¹ • ζ)) :=
    measurable_const.mul
      (hpost'_meas.comp (measurable_id.prodMk (hθ'_meas.sub_const ((Real.sqrt (n : ℝ))⁻¹ • ζ))))
  refine hrec'_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hX'_ae, hθ'_ae] with ω hω hθω
  have hL_eq : sampleLikelihood f X' n ω = sampleLikelihood f X n ω := by
    ext θ; simp [sampleLikelihood, hω]
  simp [recenteredPosteriorDensity, posteriorDensity, marginalLikelihood, hL_eq, hθω]

/-! ### 3. Almost-Sure MLE Consistency, Outer Exponential Decay, and Vanishing Score -/

/-- PSE Theorem 16.2. Under compact parameter space `Θ`, interior `θ₀`, dominated log-likelihood
envelope, and strict identification `E[log f(X, θ)] < E[log f(X, θ₀)]` for `θ ≠ θ₀`, any sequence
of eventual global maximizers `θ̂_n` is almost surely consistent, eventually interior with
`fderiv ℝ ℓ_n (θ̂_n) = 0`, and satisfies uniform outer log-likelihood decay outside balls around `θ₀`. -/
lemma mle_as_consistent_and_outer_decay {k : ℕ} {𝒳 Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_compact : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin k)} {δ : ℝ} (hδ : 0 < δ)
    (hB_sub : Metric.ball θ₀ (2 * δ) ⊆ Θ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {G : 𝒳 → ℝ} (hG_int : Integrable (fun ω => G (X 0 ω)) P)
    (hG_bd : ∀ᵐ x ∂(P.map (X 0)), ∀ θ ∈ Θ, |Real.log (f θ x)| ≤ G x)
    (hlog_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (fun θ => Real.log (f θ x)) Θ)
    (hidentif : ∀ θ ∈ Θ, θ ≠ θ₀ →
      (∫ ω, Real.log (f θ (X 0 ω)) ∂P) < ∫ ω, Real.log (f θ₀ (X 0 ω)) ∂P)
    {θ_mle : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h_mle_mem : ∀ n ω, θ_mle n ω ∈ Θ)
    (h_mle_max : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsMaxOn (sampleLogLikelihood f X n ω) Θ (θ_mle n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => θ_mle n ω) atTop (𝓝 θ₀) ∧
      (∀ᶠ n in atTop, fderiv ℝ (sampleLogLikelihood f X n ω) (θ_mle n ω) = 0) ∧
      (∀ r > 0, ∃ c > 0, ∀ᶠ n in atTop,
        ∀ θ ∈ Θ \ Metric.ball θ₀ r,
          sampleLogLikelihood f X n ω θ - sampleLogLikelihood f X n ω (θ_mle n ω) ≤ -c * (n : ℝ)) := by
  have hθ₀_in_B : θ₀ ∈ Metric.ball θ₀ (2 * δ) := Metric.mem_ball_self (by positivity)
  have hθ₀_in_Θ : θ₀ ∈ Θ := hB_sub hθ₀_in_B
  have hΘ_ne : Θ.Nonempty := ⟨θ₀, hθ₀_in_Θ⟩
  have : Nonempty Θ := hΘ_ne.to_subtype
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  let m : 𝒳 → EuclideanSpace ℝ (Fin k) → ℝ := fun x θ => Real.log (f θ x)
  have hm_meas : ∀ θ ∈ Θ, Measurable (fun x => m x θ) := fun θ _ =>
    Real.measurable_log.comp (hf_meas.comp (measurable_const.prodMk measurable_id))
  have hbd_all := ae_forall_iid_of_ae_map hident hG_bd
  have hct_all := ae_forall_iid_of_ae_map hident hlog_cont
  have hm_bound : ∀ i, ∀ᵐ ω ∂P, ∀ θ ∈ Θ, ‖m (X i ω) θ‖ ≤ G (X i ω) := fun i => by
    filter_upwards [hbd_all] with ω hω θ hθ
    rw [Real.norm_eq_abs]
    exact hω i θ hθ
  have hm_cont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (fun θ => m (X i ω) θ) Θ := fun i =>
    hct_all.mono fun ω hω => hω i
  set ℓ₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun θ => ∫ ω, m (X 0 ω) θ ∂P
  have hℓ₀_cont : ContinuousOn ℓ₀ Θ :=
    continuousOn_expected_moment hX0_aem hm_meas hG_int (hm_bound 0) (hm_cont 0)
  have hm_int : ∀ θ ∈ Θ, Integrable (fun ω => m (X 0 ω) θ) P := fun θ hθ =>
    hG_int.mono' (((hm_meas θ hθ).comp_aemeasurable hX0_aem).aestronglyMeasurable)
      ((hm_bound 0).mono fun ω hω => hω θ hθ)
  have hℓ₀_bdd : ∀ θ ∈ Θ, |ℓ₀ θ| ≤ ∫ ω, G (X 0 ω) ∂P := fun θ hθ => by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hm_int θ hθ).norm hG_int ((hm_bound 0).mono fun ω hω => hω θ hθ))
  obtain ⟨_, hU_as⟩ := uniform_slln_compact_core hindep hident hΘ_compact hm_meas hG_int
    hm_bound hm_cont
  filter_upwards [hU_as, hbd_all, hct_all, h_mle_max] with ω hU_ω hbd_ω hct_ω hmax_ω
  -- Pointwise supremum bound for `ω`:
  have hpt_unif : ∀ (n : ℕ) (θ : EuclideanSpace ℝ (Fin k)), θ ∈ Θ →
      |(n : ℝ)⁻¹ * sampleLogLikelihood f X n ω θ - ℓ₀ θ| ≤
        ⨆ u : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) u.1 - ℓ₀ u.1‖ := by
    intro n θ hθ
    have hbdd_n : BddAbove (Set.range fun u : Θ =>
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) u.1 - ℓ₀ u.1‖) := by
      refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (G (X i ω)) 0) +
          |∫ ω', G (X 0 ω') ∂P|, ?_⟩
      rintro _ ⟨u, rfl⟩
      have h1 := norm_sub_le ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) u.1) (ℓ₀ u.1)
      rw [norm_smul, Real.norm_eq_abs ((n : ℝ)⁻¹), Real.norm_eq_abs (ℓ₀ u.1)] at h1
      have h2 : ‖∑ i ∈ Finset.range n, m (X i ω) u.1‖ ≤
          ∑ i ∈ Finset.range n, max (G (X i ω)) 0 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact (hbd_ω i u.1 u.2).trans (le_max_left _ _))
      have h3 : |ℓ₀ u.1| ≤ |∫ ω', G (X 0 ω') ∂P| :=
        (hℓ₀_bdd u.1 u.2).trans (le_abs_self _)
      have h4 : |(n : ℝ)⁻¹| * ‖∑ i ∈ Finset.range n, m (X i ω) u.1‖ ≤
          |(n : ℝ)⁻¹| * ∑ i ∈ Finset.range n, max (G (X i ω)) 0 :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      dsimp only
      linarith
    have hle := le_ciSup hbdd_n ⟨θ, hθ⟩
    simpa [sampleLogLikelihood, m, smul_eq_mul, Real.norm_eq_abs] using hle
  -- First prove outer exponential decay for all `r > 0`:
  have houter : ∀ r > 0, ∃ c > 0, ∀ᶠ n in atTop,
      ∀ θ ∈ Θ \ Metric.ball θ₀ r,
        sampleLogLikelihood f X n ω θ - sampleLogLikelihood f X n ω (θ_mle n ω) ≤
          -c * (n : ℝ) := by
    intro r hr
    let K : Set (EuclideanSpace ℝ (Fin k)) := Θ \ Metric.ball θ₀ r
    have hK_comp : IsCompact K := by
      have heq : K = Θ ∩ (Metric.ball θ₀ r)ᶜ := rfl
      rw [heq]
      exact hΘ_compact.inter_right Metric.isOpen_ball.isClosed_compl
    rcases Set.eq_empty_or_nonempty K with hK_emp | hK_ne
    · refine ⟨1, zero_lt_one, Eventually.of_forall fun n θ hθ => ?_⟩
      change θ ∈ K at hθ
      rw [hK_emp] at hθ
      exact False.elim hθ
    · obtain ⟨θ_star, hθ_star_K, hθ_star_max⟩ :=
        hK_comp.exists_isMaxOn hK_ne (hℓ₀_cont.mono Set.sdiff_subset)
      have hθ_star_ne : θ_star ≠ θ₀ := by
        intro heq
        subst heq
        exact hθ_star_K.2 (Metric.mem_ball_self hr)
      have hgap : ℓ₀ θ_star < ℓ₀ θ₀ := hidentif θ_star hθ_star_K.1 hθ_star_ne
      set c : ℝ := (ℓ₀ θ₀ - ℓ₀ θ_star) / 2
      have hc_pos : 0 < c := by dsimp [c]; linarith
      refine ⟨c, hc_pos, ?_⟩
      have hev_U : ∀ᶠ (n : ℕ) in atTop,
          (⨆ u : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) u.1 - ℓ₀ u.1‖) < c / 2 := by
        have hlt := hU_ω.eventually (Metric.ball_mem_nhds 0 (half_pos hc_pos))
        filter_upwards [hlt] with n hn
        rw [Real.dist_eq, sub_zero] at hn
        exact (le_abs_self _).trans_lt hn
      filter_upwards [hev_U, hmax_ω, eventually_ge_atTop (1 : ℕ)] with n hUn hmax_n hn1
      intro θ hθ
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 : (n : ℝ)⁻¹ * sampleLogLikelihood f X n ω θ < ℓ₀ θ_star + c / 2 := by
        have habs := (abs_le.mp (hpt_unif n θ hθ.1)).2
        have hmax_K : ℓ₀ θ ≤ ℓ₀ θ_star := hθ_star_max hθ
        linarith
      have h2 : ℓ₀ θ₀ - c / 2 < (n : ℝ)⁻¹ * sampleLogLikelihood f X n ω (θ_mle n ω) := by
        have habs := (abs_le.mp (hpt_unif n θ₀ hθ₀_in_Θ)).1
        have hmle_ge : sampleLogLikelihood f X n ω θ₀ ≤
            sampleLogLikelihood f X n ω (θ_mle n ω) := hmax_n hθ₀_in_Θ
        have hmle_div : (n : ℝ)⁻¹ * sampleLogLikelihood f X n ω θ₀ ≤
            (n : ℝ)⁻¹ * sampleLogLikelihood f X n ω (θ_mle n ω) :=
          mul_le_mul_of_nonneg_left hmle_ge (inv_nonneg.mpr hn_pos.le)
        linarith
      have hdiff_lt :
          (n : ℝ)⁻¹ * (sampleLogLikelihood f X n ω θ - sampleLogLikelihood f X n ω (θ_mle n ω)) <
            -c := by
        have hlin : (ℓ₀ θ_star + c / 2) - (ℓ₀ θ₀ - c / 2) = -c := by dsimp [c]; ring
        linarith
      have hmul := mul_lt_mul_of_pos_right hdiff_lt hn_pos
      have hlhs : ((n : ℝ)⁻¹ *
          (sampleLogLikelihood f X n ω θ - sampleLogLikelihood f X n ω (θ_mle n ω))) * (n : ℝ) =
          sampleLogLikelihood f X n ω θ - sampleLogLikelihood f X n ω (θ_mle n ω) := by
        field_simp [hn_pos.ne']
      rw [hlhs] at hmul
      exact hmul.le
  -- Deduce `θ_mle n ω → θ₀` directly from `houter`:
  have hconsist : Tendsto (fun n => θ_mle n ω) atTop (𝓝 θ₀) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨c, hc_pos, hev_c⟩ := houter r hr
    filter_upwards [hev_c, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    by_contra hnot_lt
    have hnot_ball : θ_mle n ω ∉ Metric.ball θ₀ r := hnot_lt
    have hle := hn (θ_mle n ω) ⟨h_mle_mem n ω, hnot_ball⟩
    rw [sub_self] at hle
    have hneg : -c * (n : ℝ) < 0 := by nlinarith
    linarith
  -- Deduce eventual `fderiv = 0` from `IsMaxOn` + `θ_mle n ω ∈ Metric.ball θ₀ (2 * δ) ⊆ Θ`:
  have hev_crit : ∀ᶠ n in atTop,
      fderiv ℝ (sampleLogLikelihood f X n ω) (θ_mle n ω) = 0 := by
    have hev_in_B : ∀ᶠ n in atTop, θ_mle n ω ∈ Metric.ball θ₀ (2 * δ) :=
      hconsist.eventually (Metric.ball_mem_nhds θ₀ (by positivity))
    filter_upwards [hev_in_B, hmax_ω] with n hin hmax_n
    have hnhds : Θ ∈ 𝓝 (θ_mle n ω) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hin) hB_sub
    exact (hmax_n.isLocalMax hnhds).fderiv_eq_zero
  exact ⟨hconsist, hev_crit, houter⟩

/-! ### 4. Measurability of Single-Observation Score and Asymptotic Normality of `θ_mle` -/

private lemma aemeasurable_obs_score {k : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ𝒳 : Measure 𝒳} {θ₀ : EuclideanSpace ℝ (Fin k)} {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hC2 : ∀ᵐ x ∂μ𝒳, ContDiffOn ℝ 2 (fun θ => Real.log (f θ x)) (Metric.ball θ₀ (2 * δ))) :
    AEMeasurable (fun x => gradient (fun θ => Real.log (f θ x)) θ₀) μ𝒳 := by
  have hcoord : ∀ j : Fin k,
      AEMeasurable (fun x => (gradient (fun θ => Real.log (f θ x)) θ₀) j) μ𝒳 := by
    intro j
    let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1
    let dq : ℕ → 𝒳 → ℝ := fun m x =>
      ((m : ℝ) + 1) * (Real.log (f (θ₀ + ((m : ℝ) + 1)⁻¹ • ej) x) - Real.log (f θ₀ x))
    have hdq_meas : ∀ m, Measurable (dq m) := fun m => by
      have hf1 : Measurable (fun x => Real.log (f (θ₀ + ((m : ℝ) + 1)⁻¹ • ej) x)) :=
        Real.measurable_log.comp (hf_meas.comp (measurable_const.prodMk measurable_id))
      have hf0 : Measurable (fun x => Real.log (f θ₀ x)) :=
        Real.measurable_log.comp (hf_meas.comp (measurable_const.prodMk measurable_id))
      exact measurable_const.mul (hf1.sub hf0)
    have hseq_zero : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m => inv_ne_zero (by positivity)⟩
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hae_lim : ∀ᵐ x ∂μ𝒳,
        Tendsto (fun m => dq m x) atTop (𝓝 ((gradient (fun θ => Real.log (f θ x)) θ₀) j)) := by
      filter_upwards [hC2] with x hx
      have hcd : ContDiffAt ℝ 2 (fun θ => Real.log (f θ x)) θ₀ :=
        hx.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
      have hdf : DifferentiableAt ℝ (fun θ => Real.log (f θ x)) θ₀ :=
        hcd.differentiableAt (by norm_num)
      have hline : HasDerivAt (fun t : ℝ => θ₀ + t • ej) ej 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add θ₀
      have hdf' : HasFDerivAt (fun θ => Real.log (f θ x))
          (fderiv ℝ (fun θ => Real.log (f θ x)) θ₀) (θ₀ + (0 : ℝ) • ej) := by
        simpa using hdf.hasFDerivAt
      have h1d : HasDerivAt (fun t : ℝ => Real.log (f (θ₀ + t • ej) x))
          (fderiv ℝ (fun θ => Real.log (f θ x)) θ₀ ej) 0 := by
        simpa [Function.comp_def] using hdf'.comp_hasDerivAt 0 hline
      have hslope := h1d.tendsto_slope_zero.comp hseq_zero
      have hgj : (gradient (fun θ => Real.log (f θ x)) θ₀) j =
          fderiv ℝ (fun θ => Real.log (f θ x)) θ₀ ej := by
        have hinner : ⟪gradient (fun θ => Real.log (f θ x)) θ₀, ej⟫ =
            fderiv ℝ (fun θ => Real.log (f θ x)) θ₀ ej := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        have hej : ⟪gradient (fun θ => Real.log (f θ x)) θ₀, ej⟫ =
            (gradient (fun θ => Real.log (f θ x)) θ₀) j := by
          rw [PiLp.inner_apply]
          simp [ej]
        linarith
      rw [hgj]
      refine hslope.congr fun m => ?_
      dsimp [Function.comp_def, dq]
      simp
    exact aemeasurable_of_tendsto_metrizable_ae atTop
      (fun m => (hdq_meas m).aemeasurable) hae_lim
  -- Lift coordinatewise `AEMeasurable` to `EuclideanSpace ℝ (Fin k)`:
  have hpi : AEMeasurable (fun x (j : Fin k) => (gradient (fun θ => Real.log (f θ x)) θ₀) j) μ𝒳 :=
    aemeasurable_pi_iff.mpr hcoord
  exact (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp_aemeasurable hpi

private lemma clmToMatrix_toEuclideanCLM {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    clmToMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A := by
  ext i j
  rw [clmToMatrix_apply]
  have hinner := Matrix.inner_toEuclideanCLM A
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hlhs : ⟪EuclideanSpace.single i (1 : ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j 1)⟫ =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j 1)) i := by
    rw [PiLp.inner_apply]
    simp
  have hrhs : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp = A i j := by
    simp [mulVec, dotProduct]
  linarith

/-- PSE Theorem 16.3. Asymptotic normality `√n (θ̂_n - θ₀) ⇝ N(0, I⁻¹)` of any consistent
critical-point estimator under i.i.d. local `C²` regularity, mean-zero `L²` score with covariance
`I`, and uniform local Hessian convergence in probability. -/
theorem mle_asymptotic_normality {k : ℕ} {𝒳 Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {θ₀ : EuclideanSpace ℝ (Fin k)} {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hC2 : ∀ᵐ x ∂(P.map (X 0)),
      ContDiffOn ℝ 2 (fun θ => Real.log (f θ x)) (Metric.ball θ₀ (2 * δ)))
    (hs_L2 : MemLp (fun ω => gradient (fun θ => Real.log (f θ (X 0 ω))) θ₀) 2 P)
    (hs_zero : (∫ ω, gradient (fun θ => Real.log (f θ (X 0 ω))) θ₀ ∂P) = 0)
    {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef)
    (hI_cov : covMatrix (fun ω => gradient (fun θ => Real.log (f θ (X 0 ω))) θ₀) P = I)
    {H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hH_cont : ContinuousAt H θ₀) (hH_θ₀ : H θ₀ = I)
    (hH_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤
        hessianSupEnorm (Metric.ball θ₀ (2 * δ)) f H X n ω}) atTop (𝓝 0))
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hθ_aem : ∀ n, AEMeasurable (θ_hat n) P)
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ₀))
    (hθ_crit : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) = 0)
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : HasLaw Z (multivariateGaussian 0 I⁻¹) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀)) atTop Z (fun _ => P) P' := by
  -- 1. Build Borel-measurable version `s_mk` of the single-observation score:
  let s₀ : 𝒳 → EuclideanSpace ℝ (Fin k) := fun x => gradient (fun θ => Real.log (f θ x)) θ₀
  have hs₀_aem : AEMeasurable s₀ (P.map (X 0)) := aemeasurable_obs_score hδ hf_meas hC2
  let s_mk : 𝒳 → EuclideanSpace ℝ (Fin k) := hs₀_aem.mk s₀
  have hs_mk_meas : Measurable s_mk := hs₀_aem.measurable_mk
  have hs_mk_ae_all : ∀ᵐ ω ∂P, ∀ i : ℕ, s_mk (X i ω) = s₀ (X i ω) :=
    ae_forall_iid_of_ae_map hident hs₀_aem.ae_eq_mk.symm
  have hs_mk_ae0 : (fun ω => s_mk (X 0 ω)) =ᵐ[P] fun ω => s₀ (X 0 ω) :=
    hs_mk_ae_all.mono fun ω hω => hω 0
  have hC2_all : ∀ᵐ ω ∂P, ∀ i : ℕ,
      ContDiffOn ℝ 2 (fun θ => Real.log (f θ (X i ω))) (Metric.ball θ₀ (2 * δ)) :=
    ae_forall_iid_of_ae_map hident hC2
  -- 2. Score CLT via `theorem_8_5` and linear pushforward `I⁻¹` via `theorem_8_6`:
  let Y_obs : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun i ω => s_mk (X i ω)
  have hY_indep : iIndepFun Y_obs P := hindep.comp (fun _ => s_mk) (fun _ => hs_mk_meas)
  have hY_ident : ∀ i, IdentDistrib (Y_obs i) (Y_obs 0) P P :=
    fun i => (hident i).comp hs_mk_meas
  have hY_L2 : MemLp (Y_obs 0) 2 P := hs_L2.ae_eq hs_mk_ae0.symm
  have hY_mean : P[Y_obs 0] = 0 := by
    rw [integral_congr_ae hs_mk_ae0]
    exact hs_zero
  have hY_cov : covMatrix (Y_obs 0) P = I := by
    rw [← hI_cov, covMatrix_eq_integral_outer, covMatrix_eq_integral_outer]
    ext a b
    simp only [of_apply]
    have ha : (∫ ω', Y_obs 0 ω' a ∂P) = ∫ ω', s₀ (X 0 ω') a ∂P :=
      integral_congr_ae (hs_mk_ae0.mono fun _ h => congrArg (fun v => v a) h)
    have hb : (∫ ω', Y_obs 0 ω' b ∂P) = ∫ ω', s₀ (X 0 ω') b ∂P :=
      integral_congr_ae (hs_mk_ae0.mono fun _ h => congrArg (fun v => v b) h)
    rw [ha, hb]
    refine integral_congr_ae (hs_mk_ae0.mono fun ω h => ?_)
    dsimp only
    have ha_ω : Y_obs 0 ω a = s₀ (X 0 ω) a := congrArg (fun v => v a) h
    have hb_ω : Y_obs 0 ω b = s₀ (X 0 ω) b := congrArg (fun v => v b) h
    rw [ha_ω, hb_ω]
  let P_score : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 I
  have hS_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      P_score P_score := ⟨aemeasurable_id, Measure.map_id⟩
  have hS_law' : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (multivariateGaussian 0 (covMatrix (Y_obs 0) P)) P_score := by
    rwa [hY_cov]
  let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y_obs i ω
  have hS_clt : TendstoInDistribution S_n atTop id (fun _ => P) P_score := by
    have hraw := theorem_8_5 hY_indep hY_ident hY_L2 hS_law'
    refine hraw.congr (fun n => ae_of_all P fun ω => ?_) (EventuallyEq.refl _ _)
    simp [S_n, hY_mean]
  have hS_Op1 : BoundedInProbability (fun _ => P) S_n atTop 1 :=
    result_8_14_distributional_convergence_implies hS_clt
  let L_inv : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) I⁻¹
  have hI_sym : Iᵀ = I := by
    have hh := hI.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
  have hIinv_sym : (I⁻¹)ᵀ = I⁻¹ := by
    have hh := hI.inv.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
  have hIdet_unit : IsUnit I.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
  have hI_inv_mul : I⁻¹ * I = 1 := Matrix.nonsing_inv_mul I hIdet_unit
  have hmap_Iinv : P_score.map L_inv = multivariateGaussian 0 I⁻¹ := by
    dsimp [P_score]
    rw [multivariateGaussian_map_clm L_inv 0 hI.posSemidef, map_zero,
      clmToMatrix_toEuclideanCLM I⁻¹, hI_inv_mul,
      one_mul, hIinv_sym]
  have hIinvS_clt_aux : TendstoInDistribution (fun n ω => L_inv (S_n n ω)) atTop
      (fun u => L_inv u) (fun _ => P) P_score :=
    theorem_8_6 hS_clt L_inv.measurable (ae_of_all _ fun _ => L_inv.continuous.continuousAt)
  -- Transfer target reference random variable from `(P_score, L_inv)` to `(P', Z)`:
  have hSn_aem : ∀ n, AEMeasurable (S_n n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      hs_mk_meas.comp_aemeasurable (hident i).aemeasurable_fst).const_smul (Real.sqrt (n : ℝ))⁻¹
  have hIinvS_aem : ∀ n, AEMeasurable (fun ω => L_inv (S_n n ω)) P :=
    fun n => L_inv.measurable.comp_aemeasurable (hSn_aem n)
  have hIinvS_clt : TendstoInDistribution (fun n ω => L_inv (S_n n ω)) atTop Z (fun _ => P) P' := by
    rw [tendstoInDistribution_iff_weakConverges hIinvS_aem hZ.aemeasurable]
    have hwc := (tendstoInDistribution_iff_weakConverges hIinvS_aem
      L_inv.measurable.aemeasurable).mp hIinvS_clt_aux
    rwa [hmap_Iinv, ← hZ.map_eq] at hwc
  -- 3. Show `√n • (θ_hat n - θ₀) - L_inv (S_n n) →_p 0` via `score_mvt_bound_at_critical`:
  set W_n : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀)
  have hW_aem : ∀ n, AEMeasurable (W_n n) P :=
    fun n => ((hθ_aem n).sub_const θ₀).const_smul (Real.sqrt (n : ℝ))
  set Δ_n : ℕ → Ω → ℝ := fun n ω =>
    (min 1 (hessianSupEnorm (Metric.ball θ₀ (2 * δ)) f H X n ω)).toReal
  have hΔ_inm : TendstoInMeasure P Δ_n atTop (fun _ => 0) :=
    tendstoInMeasure_clamp_hessianSupEnorm hH_unif
  -- Key deterministic score linearization bound whenever `η ∈ (0, 2)`:
  have h_lin_bound : ∀ {η : ℝ}, 0 < η → η < 2 →
      ∃ r_η > 0, r_η ≤ 2 * δ ∧
        (∀ θ ∈ Metric.ball θ₀ r_η, ‖H θ - I‖ ≤ η / 2) ∧
        ∀ (n : ℕ) (ω : Ω),
          1 ≤ n →
          (∀ i : ℕ, ContDiffOn ℝ 2 (fun θ => Real.log (f θ (X i ω))) (Metric.ball θ₀ (2 * δ))) →
          (∀ i : ℕ, s_mk (X i ω) = s₀ (X i ω)) →
          fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) = 0 →
          dist (θ_hat n ω) θ₀ < r_η →
          Δ_n n ω < η / 2 →
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I (W_n n ω) - S_n n ω‖ ≤ η * ‖W_n n ω‖ := by
    intro η hη hη2
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hH_cont (η / 2) (half_pos hη)
    set r_η : ℝ := min (2 * δ) r₀
    have hr_η_pos : 0 < r_η := lt_min (by positivity) hr₀_pos
    refine ⟨r_η, hr_η_pos, min_le_left _ _, fun θ hθ => ?_, ?_⟩
    · have hlt : dist θ θ₀ < r₀ := (Metric.mem_ball.mp hθ).trans_le (min_le_right _ _)
      have hd := hr₀ hlt
      rw [hH_θ₀, dist_eq_norm] at hd
      exact hd.le
    · intro n ω hn1 hC2_ω hsmk_ω hcrit_ω hdist_ω hΔ_ω
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hΔ_lt1 : Δ_n n ω < 1 := by linarith
      have hH_bd := hessianMatrix_bound_of_clamp_lt_one hΔ_lt1
      have hℓ_C2 : ContDiffOn ℝ 2 (sampleLogLikelihood f X n ω) (Metric.ball θ₀ (2 * δ)) :=
        ContDiffOn.sum fun i _ => hC2_ω i
      set d : EuclideanSpace ℝ (Fin k) := θ_hat n ω - θ₀
      have hseg_r : ∀ t ∈ Icc (0 : ℝ) 1, θ₀ + t • d ∈ Metric.ball θ₀ r_η := by
        intro t ht
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : θ₀ + t • d - θ₀ = t • d := by abel
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
        have hd_lt : ‖d‖ < r_η := by simpa [d, dist_eq_norm] using hdist_ω
        calc
          t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
          _ = ‖d‖ := one_mul _
          _ < r_η := hd_lt
      have hseg_B : ∀ t ∈ Icc (0 : ℝ) 1, θ₀ + t • d ∈ Metric.ball θ₀ (2 * δ) :=
        fun t ht => Metric.ball_subset_ball (min_le_left _ _) (hseg_r t ht)
      have hcrit' : fderiv ℝ (sampleLogLikelihood f X n ω) (θ₀ + d) = 0 := by
        have hadd : θ₀ + d = θ_hat n ω := by simp [d]
        rwa [hadd]
      have hnI_sym : ((n : ℝ) • I)ᵀ = (n : ℝ) • I := by rw [transpose_smul, hI_sym]
      have hmvt := score_mvt_bound_at_critical Metric.isOpen_ball hℓ_C2 hseg_B hcrit'
        hnI_sym (η := (n : ℝ) * η) (by positivity) (fun t ht => ?_)
      · -- Express `gradient (sampleLogLikelihood f X n ω) θ₀` as `∑ i, Y_obs i ω`:
        have hgrad_sum : gradient (sampleLogLikelihood f X n ω) θ₀ =
            ∑ i ∈ Finset.range n, Y_obs i ω := by
          have hfd_sum : HasFDerivAt (sampleLogLikelihood f X n ω)
              (∑ i ∈ Finset.range n, fderiv ℝ (fun θ => Real.log (f θ (X i ω))) θ₀) θ₀ := by
            refine HasFDerivAt.fun_sum fun i _ => ?_
            exact ((hC2_ω i).contDiffAt
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).differentiableAt
              (by norm_num) |>.hasFDerivAt
          rw [gradient, hfd_sum.fderiv, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [Y_obs]
          rw [hsmk_ω i]
          rfl
        rw [hgrad_sum] at hmvt
        -- Divide `hmvt` by `Real.sqrt n`:
        have hscale_lhs :
            (Real.sqrt n)⁻¹ •
              (Matrix.toEuclideanCLM (𝕜 := ℝ) ((n : ℝ) • I) d -
                ∑ i ∈ Finset.range n, Y_obs i ω) =
              Matrix.toEuclideanCLM (𝕜 := ℝ) I (W_n n ω) - S_n n ω := by
          rw [smul_sub]
          congr 1
          ext j
          change (Real.sqrt n)⁻¹ * ((((n : ℝ) • I) *ᵥ d.ofLp) j) =
            ((I *ᵥ (Real.sqrt n • d).ofLp) j)
          rw [Matrix.smul_mulVec, show (Real.sqrt n • d).ofLp = Real.sqrt n • d.ofLp from rfl,
            Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            ← mul_assoc]
          congr 1
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          calc
            (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)
              = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
                  congr 1; exact hsq.symm
            _ = ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by ring
            _ = Real.sqrt (n : ℝ) := by rw [inv_mul_cancel₀ hsq_pos.ne', one_mul]
        have hmul_inv := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hsq_pos.le)
        rw [← Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le), ← norm_smul, hscale_lhs] at hmul_inv
        refine hmul_inv.trans_eq ?_
        dsimp [W_n, d]
        rw [abs_of_pos (inv_pos.mpr hsq_pos), norm_smul, Real.norm_of_nonneg hsq_pos.le]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        calc
          (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * η * ‖θ_hat n ω - θ₀‖)
            = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) *
                (η * ‖θ_hat n ω - θ₀‖) := by rw [hsq]; ring
          _ = η * (Real.sqrt (n : ℝ) * ‖θ_hat n ω - θ₀‖) := by
                rw [inv_mul_cancel_left₀ hsq_pos.ne']; ring
      · set θ_t := θ₀ + t • d
        have hθ_r : θ_t ∈ Metric.ball θ₀ r_η := hseg_r t ht
        have hθ_B : θ_t ∈ Metric.ball θ₀ (2 * δ) := hseg_B t ht
        have hlt : dist θ_t θ₀ < r₀ := (Metric.mem_ball.mp hθ_r).trans_le (min_le_right _ _)
        have hHI : ‖H θ_t - I‖ ≤ η / 2 := by
          have hd := hr₀ hlt
          rw [hH_θ₀, dist_eq_norm] at hd
          exact hd.le
        have hmat : hessianMatrix (sampleLogLikelihood f X n ω) θ_t + (n : ℝ) • I =
            (n : ℝ) • ((n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) θ_t + I) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
        rw [hmat, norm_smul, Real.norm_of_nonneg hn_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
        have hsplit : (n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) θ_t + I =
            ((n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) θ_t + H θ_t) - (H θ_t - I) := by
          abel
        rw [hsplit]
        have h1 := norm_sub_le
          ((n : ℝ)⁻¹ • hessianMatrix (sampleLogLikelihood f X n ω) θ_t + H θ_t) (H θ_t - I)
        have h2 := hH_bd θ_t hθ_B
        linarith
  -- Rayleigh coercivity `c_I * ‖u‖ ≤ ‖I u‖`:
  obtain ⟨c_I, hc_I_pos, hc_I_ray⟩ := posDef_rayleigh_lower_bound hI
  have hI_coercive : ∀ u : EuclideanSpace ℝ (Fin k),
      c_I * ‖u‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I u‖ := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : c_I * ‖u‖ ^ 2 ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I u‖ := by
        calc
          c_I * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ I *ᵥ u.ofLp := hc_I_ray u
          _ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) I u⟫ := (Matrix.inner_toEuclideanCLM I u u).symm
          _ ≤ |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) I u⟫| := le_abs_self _
          _ ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I u‖ := abs_real_inner_le_norm _ _
      have h2 : (c_I * ‖u‖) * ‖u‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I u‖ * ‖u‖ := by
        linarith
      exact le_of_mul_le_mul_right h2 hu_pos
  -- Prove `W_n - L_inv (S_n) →_p 0`:
  have hsub_inm : TendstoInMeasure P
      (W_n - fun n ω => L_inv (S_n n ω)) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ_prob hδ_prob
    -- Note `∀ᵐ ω, ∀ᶠ n in atTop, fderiv = 0` + `θ_hat →_p θ₀` implies `P {ω | fderiv ≠ 0} → 0`:
    have hcrit_prob : Tendsto
        (fun n => P {ω | fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0})
        atTop (𝓝 0) := by
      have hcrit_on_ball_aem : ∀ n : ℕ,
          NullMeasurableSet {ω | dist (θ_hat n ω) θ₀ < δ ∧
            fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0} P := by
        intro n
        let X' : ℕ → Ω → 𝒳 := fun i => ((hident i).aemeasurable_fst).mk (X i)
        have hX'_m : ∀ i, Measurable (X' i) := fun i => ((hident i).aemeasurable_fst).measurable_mk
        have hX'_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, X' i ω = X i ω :=
          ae_all_iff.mpr fun i => ((hident i).aemeasurable_fst).ae_eq_mk.symm
        let θ' : Ω → EuclideanSpace ℝ (Fin k) := (hθ_aem n).mk (θ_hat n)
        have hθ'_m : Measurable θ' := (hθ_aem n).measurable_mk
        have hθ'_ae : ∀ᵐ ω ∂P, θ' ω = θ_hat n ω := (hθ_aem n).ae_eq_mk.symm
        have hpartial_aem : ∀ j : Fin k, AEMeasurable
            (fun ω => if dist (θ' ω) θ₀ < δ then
              fderiv ℝ (sampleLogLikelihood f X' n ω) (θ' ω) (EuclideanSpace.single j 1)
            else 0) P := by
          intro j
          let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1
          let dq : ℕ → Ω → ℝ := fun m ω =>
            if dist (θ' ω) θ₀ < δ then
              ((m : ℝ) + 1) * (sampleLogLikelihood f X' n ω (θ' ω + ((m : ℝ) + 1)⁻¹ • ej) -
                sampleLogLikelihood f X' n ω (θ' ω))
            else 0
          have hdq_m : ∀ m, Measurable (dq m) := fun m => by
            refine Measurable.ite
              (measurableSet_lt (hθ'_m.dist measurable_const) measurable_const) ?_ measurable_const
            have hℓ_m : ∀ g_θ : Ω → EuclideanSpace ℝ (Fin k), Measurable g_θ →
                Measurable (fun ω => sampleLogLikelihood f X' n ω (g_θ ω)) := fun g_θ hg =>
              Finset.measurable_sum _ fun i _ =>
                Real.measurable_log.comp (hf_meas.comp (hg.prodMk (hX'_m i)))
            exact measurable_const.mul
              ((hℓ_m _ (hθ'_m.add_const (((m : ℝ) + 1)⁻¹ • ej))).sub (hℓ_m _ hθ'_m))
          have hseq_zero : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun m => inv_ne_zero (by positivity)⟩
            simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine aemeasurable_of_tendsto_metrizable_ae atTop
            (fun m => (hdq_m m).aemeasurable) ?_
          filter_upwards [hC2_all, hX'_ae] with ω hC2_ω hX'_ω
          by_cases hd : dist (θ' ω) θ₀ < δ
          · simp only [dq, hd, ite_true]
            have hℓ_eq : sampleLogLikelihood f X' n ω = sampleLogLikelihood f X n ω := by
              ext u; simp [sampleLogLikelihood, hX'_ω]
            rw [hℓ_eq]
            have hmem : θ' ω ∈ Metric.ball θ₀ (2 * δ) :=
              Metric.mem_ball.mpr (hd.trans (by linarith))
            have hcd : ContDiffAt ℝ 2 (sampleLogLikelihood f X n ω) (θ' ω) :=
              (ContDiffOn.sum fun i _ => hC2_ω i).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
            have hdf := hcd.differentiableAt (by norm_num)
            have hline : HasDerivAt (fun t : ℝ => θ' ω + t • ej) ej 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add (θ' ω)
            have hdf' : HasFDerivAt (sampleLogLikelihood f X n ω)
                (fderiv ℝ (sampleLogLikelihood f X n ω) (θ' ω)) (θ' ω + (0 : ℝ) • ej) := by
              simpa using hdf.hasFDerivAt
            have h1d : HasDerivAt (fun t : ℝ => sampleLogLikelihood f X n ω (θ' ω + t • ej))
                (fderiv ℝ (sampleLogLikelihood f X n ω) (θ' ω) ej) 0 := by
              simpa [Function.comp_def] using hdf'.comp_hasDerivAt 0 hline
            have hslope := h1d.tendsto_slope_zero.comp hseq_zero
            exact hslope.congr fun m => by dsimp [Function.comp_def]; simp
          · simp only [dq, hd, ite_false]
            exact tendsto_const_nhds
        have hset_ae :
            ({ω | dist (θ_hat n ω) θ₀ < δ ∧
              fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0} : Set Ω) =ᵐ[P]
            ⋃ j : Fin k, {ω | (if dist (θ' ω) θ₀ < δ then
              fderiv ℝ (sampleLogLikelihood f X' n ω) (θ' ω) (EuclideanSpace.single j 1)
            else 0) ≠ 0} := by
          filter_upwards [hX'_ae, hθ'_ae] with ω hX'_ω hθ'_ω
          have hℓ_eq : sampleLogLikelihood f X' n ω = sampleLogLikelihood f X n ω := by
            ext u; simp [sampleLogLikelihood, hX'_ω]
          simp only [eq_iff_iff, Set.mem_ofPred_eq, Set.mem_iUnion, hℓ_eq, hθ'_ω]
          by_cases hd : dist (θ_hat n ω) θ₀ < δ
          · simp only [hd, true_and, ite_true]
            constructor
            · intro hne
              by_contra hall
              push Not at hall
              apply hne
              ext v
              have hv : v = ∑ j : Fin k, v j • EuclideanSpace.single j 1 := by
                ext r; simp [Pi.single_apply]
              rw [hv, map_sum]
              simp [hall]
            · rintro ⟨j, hj⟩ h0
              rw [h0, _root_.zero_apply] at hj
              exact hj rfl
          · simp [hd]
        refine NullMeasurableSet.congr ?_ hset_ae.symm
        exact NullMeasurableSet.iUnion fun j =>
          (hpartial_aem j).nullMeasurable (measurableSet_singleton 0).compl
      have h1 : Tendsto (fun n => P {ω | δ ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) :=
        (tendstoInMeasure_iff_dist.mp hθ_consist) δ hδ
      have h2 : Tendsto (fun n => P {ω | dist (θ_hat n ω) θ₀ < δ ∧
          fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0}) atTop (𝓝 0) := by
        let E_n : ℕ → Set Ω := fun n => {ω | dist (θ_hat n ω) θ₀ < δ ∧
          fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0}
        let F_m : ℕ → Set Ω := fun m => ⋃ j : ℕ, E_n (m + j)
        have hF_nm : ∀ m, NullMeasurableSet (F_m m) P := fun m =>
          NullMeasurableSet.iUnion fun j => hcrit_on_ball_aem (m + j)
        have hF_anti : Antitone F_m := fun m₁ m₂ hm ω hω => by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
          refine Set.mem_iUnion.mpr ⟨(m₂ - m₁) + j, ?_⟩
          have heq : m₁ + (m₂ - m₁ + j) = m₂ + j := by omega
          rwa [heq]
        have hF_inter : P (⋂ m, F_m m) = 0 := by
          refine measure_mono_null (fun ω hω => ?_) (mem_ae_iff.mp hθ_crit)
          change ¬ ∀ᶠ n in atTop, fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) = 0
          rw [eventually_atTop]
          rintro ⟨N, hN⟩
          obtain ⟨j, _, hne⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hω N)
          exact hne (hN (N + j) (Nat.le_add_right N j))
        have hF_lim := tendsto_measure_iInter_atTop hF_nm hF_anti ⟨0, measure_ne_top P _⟩
        rw [hF_inter] at hF_lim
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_lim
          (fun _ => zero_le) fun m => measure_mono fun ω hω =>
            Set.mem_iUnion.mpr ⟨0, hω⟩
      have hsum12 : Tendsto (fun n =>
          P {ω | δ ≤ dist (θ_hat n ω) θ₀} +
            P {ω | dist (θ_hat n ω) θ₀ < δ ∧
              fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0}) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum12
        (fun _ => zero_le) fun n => ?_
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      by_cases hd : δ ≤ dist (θ_hat n ω) θ₀
      · exact Or.inl hd
      · exact Or.inr ⟨not_le.mp hd, hω⟩
    -- Now use `hS_Op1` to pick `M ≥ 1` so `P {M₀ < ‖S_n n‖} ≤ δ_prob / 2` eventually:
    set δ_q : ℝ≥0∞ := min 1 (δ_prob / 4)
    have hδ_q_pos : 0 < δ_q := lt_min zero_lt_one
      (ENNReal.div_pos hδ_prob.ne' (by norm_num))
    have hδ_q_top : δ_q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    have hδ_real_pos : 0 < δ_q.toReal := ENNReal.toReal_pos hδ_q_pos.ne' hδ_q_top
    obtain ⟨M₀, hM₀_nn, hM₀_ls⟩ := hS_Op1 δ_q.toReal hδ_real_pos
    have hM₀_ev : ∀ᶠ (n : ℕ) in atTop,
        P {ω | M₀ * |(1 : ℕ → ℝ) n| < ‖S_n n ω‖} ≤ δ_prob / 2 := by
      have hlt_half : ENNReal.ofReal δ_q.toReal < δ_prob / 2 := by
        rw [ENNReal.ofReal_toReal hδ_q_top]
        by_cases htop : δ_prob = ∞
        · refine (min_le_left 1 (δ_prob / 4)).trans_lt ?_
          rw [htop, ENNReal.top_div_of_ne_top (by norm_num)]
          exact ENNReal.one_lt_top
        · refine (min_le_right 1 (δ_prob / 4)).trans_lt ?_
          have hhalf_pos : 0 < δ_prob / 2 := ENNReal.half_pos hδ_prob.ne'
          have hhalf_top : δ_prob / 2 ≠ ∞ := ENNReal.div_ne_top htop (by norm_num)
          have h4_eq : δ_prob / 4 = (δ_prob / 2) / 2 := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
            congr 1
            rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
          rw [h4_eq]
          exact ENNReal.half_lt_self hhalf_pos.ne' hhalf_top
      exact (eventually_lt_of_limsup_lt (hM₀_ls.trans_lt hlt_half)).mono fun _ h => h.le
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    -- First pick `η₁ := min 1 (c_I / 2)` for coercivity bound `‖W_n‖ ≤ (2 / c_I) * ‖S_n‖`:
    set η₁ : ℝ := min 1 (c_I / 2)
    have hη₁_pos : 0 < η₁ := lt_min zero_lt_one (half_pos hc_I_pos)
    obtain ⟨r₁, hr₁_pos, _, _, hlin₁⟩ := h_lin_bound hη₁_pos (by linarith [min_le_left 1 (c_I / 2)])
    -- Next pick `η₂ ∈ (0, 1)` small enough that `‖L_inv‖ * η₂ * ((2 / c_I) * M) < ε`:
    set K_inv : ℝ := max ‖L_inv‖ 1
    have hK_inv_pos : 0 < K_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set η₂ : ℝ := min 1 ((ε / 2) / (K_inv * ((2 / c_I) * M)))
    have hη₂_pos : 0 < η₂ := lt_min zero_lt_one (by positivity)
    obtain ⟨r₂, hr₂_pos, _, _, hlin₂⟩ := h_lin_bound hη₂_pos (by linarith [min_le_left 1 ((ε / 2) / (K_inv * ((2 / c_I) * M)))])
    set r_min : ℝ := min r₁ r₂
    have hr_min_pos : 0 < r_min := lt_min hr₁_pos hr₂_pos
    set η_min : ℝ := min η₁ η₂
    have hη_min_pos : 0 < η_min := lt_min hη₁_pos hη₂_pos
    -- Tail probabilities all → 0:
    have ht_θ : Tendsto (fun n => P {ω | r_min ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_dist.mp hθ_consist) r_min hr_min_pos
    have ht_Δ : Tendsto (fun n => P {ω | η_min / 2 ≤ ‖Δ_n n ω - 0‖}) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_norm.mp hΔ_inm) (η_min / 2) (half_pos hη_min_pos)
    have ht_sum : Tendsto (fun n =>
        (P {ω | r_min ≤ dist (θ_hat n ω) θ₀} + P {ω | η_min / 2 ≤ ‖Δ_n n ω - 0‖}) +
          P {ω | fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0}) atTop (𝓝 0) := by
      simpa using (ht_θ.add ht_Δ).add hcrit_prob
    have hev_small : ∀ᶠ n in atTop,
        ((P {ω | r_min ≤ dist (θ_hat n ω) θ₀} + P {ω | η_min / 2 ≤ ‖Δ_n n ω - 0‖}) +
          P {ω | fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0}) ≤ δ_prob / 2 :=
      ht_sum.eventually (Iic_mem_nhds (ENNReal.half_pos hδ_prob.ne'))
    have hnull_bad : P {ω | ¬ ((∀ i : ℕ, ContDiffOn ℝ 2 (fun θ => Real.log (f θ (X i ω)))
        (Metric.ball θ₀ (2 * δ))) ∧ (∀ i : ℕ, s_mk (X i ω) = s₀ (X i ω)))} = 0 :=
      mem_ae_iff.mp (hC2_all.and hs_mk_ae_all)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hev_small.and (hM₀_ev.and (eventually_ge_atTop (1 : ℕ))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hsm_n, hM₀_n, hn1⟩ := hN n hn
    -- Bound `{ε ≤ ‖W_n n ω - L_inv (S_n n ω)‖}` by union of the 5 exceptional events:
    have hsub_set :
        {ω : Ω | ε ≤ ‖(W_n - fun n ω => L_inv (S_n n ω)) n ω - 0‖} ⊆
          {ω | ¬ ((∀ i : ℕ, ContDiffOn ℝ 2 (fun θ => Real.log (f θ (X i ω)))
              (Metric.ball θ₀ (2 * δ))) ∧ (∀ i : ℕ, s_mk (X i ω) = s₀ (X i ω)))} ∪
          ({ω | M₀ * |(1 : ℕ → ℝ) n| < ‖S_n n ω‖} ∪
            (({ω | r_min ≤ dist (θ_hat n ω) θ₀} ∪ {ω | η_min / 2 ≤ ‖Δ_n n ω - 0‖}) ∪
              {ω | fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0})) := by
      intro ω hω
      by_contra hnot
      rcases not_or.mp hnot with ⟨hgood_ω, hrest1⟩
      rcases not_or.mp hrest1 with ⟨hS_le, hrest2⟩
      rcases not_or.mp hrest2 with ⟨hrest3, hcrit_eq⟩
      rcases not_or.mp hrest3 with ⟨hdist_lt, hΔ_lt⟩
      simp only [Set.mem_ofPred_eq, not_not] at hgood_ω
      obtain ⟨hC2_ω, hsmk_ω⟩ := hgood_ω
      have hcrit_ω : fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) = 0 := by
        simpa only [Set.mem_ofPred_eq, not_ne_iff] using hcrit_eq
      have hd_rmin : dist (θ_hat n ω) θ₀ < r_min := by
        simpa only [Set.mem_ofPred_eq, not_le] using hdist_lt
      have hΔ_ηmin : Δ_n n ω < η_min / 2 := by
        have h1 : ‖Δ_n n ω - 0‖ < η_min / 2 := by
          simpa only [Set.mem_ofPred_eq, not_le] using hΔ_lt
        rw [sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg] at h1
        exact h1
      have hS_norm_le : ‖S_n n ω‖ ≤ M := by
        have h1 : ‖S_n n ω‖ ≤ M₀ := by
          have h : ‖S_n n ω‖ ≤ M₀ * |(1 : ℕ → ℝ) n| := by
            simpa only [Set.mem_ofPred_eq, not_lt] using hS_le
          simpa using h
        exact h1.trans (le_max_left _ _)
      -- Step 1: Coercivity bound `‖W_n n ω‖ ≤ (2 / c_I) * M`:
      have hb1 := hlin₁ n ω hn1 hC2_ω hsmk_ω hcrit_ω
        (hd_rmin.trans_le (min_le_left _ _))
        (hΔ_ηmin.trans_le (by linarith [min_le_left η₁ η₂]))
      have hW_le : ‖W_n n ω‖ ≤ (2 / c_I) * M := by
        have hco := hI_coercive (W_n n ω)
        have htri : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I (W_n n ω)‖ ≤
            ‖S_n n ω‖ + η₁ * ‖W_n n ω‖ := by
          have h' := norm_le_insert' (Matrix.toEuclideanCLM (𝕜 := ℝ) I (W_n n ω)) (S_n n ω)
          linarith [hb1]
        have hη₁_c : η₁ ≤ c_I / 2 := min_le_right _ _
        have hmul_η : η₁ * ‖W_n n ω‖ ≤ (c_I / 2) * ‖W_n n ω‖ :=
          mul_le_mul_of_nonneg_right hη₁_c (norm_nonneg _)
        have hcW : (c_I / 2) * ‖W_n n ω‖ ≤ M := by linarith
        have h2M : ‖W_n n ω‖ * c_I ≤ 2 * M := by linarith
        calc
          ‖W_n n ω‖ = (‖W_n n ω‖ * c_I) / c_I := by field_simp [hc_I_pos.ne']
          _ ≤ (2 * M) / c_I := div_le_div_of_nonneg_right h2M hc_I_pos.le
          _ = (2 / c_I) * M := by ring
      -- Step 2: Fine bound with `η₂`:
      have hb2 := hlin₂ n ω hn1 hC2_ω hsmk_ω hcrit_ω
        (hd_rmin.trans_le (min_le_right _ _))
        (hΔ_ηmin.trans_le (by linarith [min_le_right η₁ η₂]))
      have hident_inv : W_n n ω - L_inv (S_n n ω) =
          L_inv (Matrix.toEuclideanCLM (𝕜 := ℝ) I (W_n n ω) - S_n n ω) := by
        rw [map_sub]
        congr 1
        ext j
        change (W_n n ω).ofLp j = (I⁻¹ *ᵥ (I *ᵥ (W_n n ω).ofLp)) j
        rw [Matrix.mulVec_mulVec, hI_inv_mul, Matrix.one_mulVec]
      have hdiff_lt_ε : ‖(W_n - fun n ω => L_inv (S_n n ω)) n ω - 0‖ < ε := by
        simp only [Pi.sub_apply, sub_zero]
        rw [hident_inv]
        have hη₂_le : η₂ ≤ (ε / 2) / (K_inv * ((2 / c_I) * M)) := min_le_right _ _
        calc
          ‖L_inv (Matrix.toEuclideanCLM (𝕜 := ℝ) I (W_n n ω) - S_n n ω)‖
            ≤ ‖L_inv‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I (W_n n ω) - S_n n ω‖ :=
              L_inv.le_opNorm _
          _ ≤ K_inv * (η₂ * ‖W_n n ω‖) :=
              mul_le_mul (le_max_left _ _) hb2 (norm_nonneg _) hK_inv_pos.le
          _ ≤ K_inv * (η₂ * ((2 / c_I) * M)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hW_le hη₂_pos.le) hK_inv_pos.le
          _ = η₂ * (K_inv * ((2 / c_I) * M)) := by ring
          _ ≤ ((ε / 2) / (K_inv * ((2 / c_I) * M))) * (K_inv * ((2 / c_I) * M)) :=
              mul_le_mul_of_nonneg_right hη₂_le (by positivity)
          _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
          _ < ε := half_lt_self hε
      exact not_lt_of_ge hω hdiff_lt_ε
    have hM_prob_le : P {ω | M₀ * |(1 : ℕ → ℝ) n| < ‖S_n n ω‖} ≤ δ_prob / 2 := hM₀_n
    calc
      P {ω : Ω | ε ≤ ‖(W_n - fun n ω => L_inv (S_n n ω)) n ω - 0‖}
        ≤ P {ω | ¬ ((∀ i : ℕ, ContDiffOn ℝ 2 (fun θ => Real.log (f θ (X i ω)))
              (Metric.ball θ₀ (2 * δ))) ∧ (∀ i : ℕ, s_mk (X i ω) = s₀ (X i ω)))} +
            (P {ω | M₀ * |(1 : ℕ → ℝ) n| < ‖S_n n ω‖} +
              ((P {ω | r_min ≤ dist (θ_hat n ω) θ₀} + P {ω | η_min / 2 ≤ ‖Δ_n n ω - 0‖}) +
                P {ω | fderiv ℝ (sampleLogLikelihood f X n ω) (θ_hat n ω) ≠ 0})) := by
          refine (measure_mono hsub_set).trans ?_
          refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
          refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
          refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ 0 + (δ_prob / 2 + δ_prob / 2) := by
          rw [hnull_bad]
          exact add_le_add le_rfl (add_le_add hM_prob_le hsm_n)
      _ = δ_prob := by rw [zero_add, ENNReal.add_halves]
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub _ Z hIinvS_clt hsub_inm hW_aem

/-! ### 5. Theorem 16.2 and Theorem 16.3 -/

private lemma bvm_density_and_mean_diff {k : ℕ} {𝒳 Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_compact : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin k)} {δ : ℝ} (hδ : 0 < δ)
    (hB_sub : Metric.ball θ₀ (2 * δ) ⊆ Θ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_pos : ∀ θ ∈ Θ, ∀ x : 𝒳, 0 < f θ x)
    {G : 𝒳 → ℝ} (hG_int : Integrable (fun ω => G (X 0 ω)) P)
    (hG_bd : ∀ᵐ x ∂(P.map (X 0)), ∀ θ ∈ Θ, |Real.log (f θ x)| ≤ G x)
    (hlog_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (fun θ => Real.log (f θ x)) Θ)
    (hidentif : ∀ θ ∈ Θ, θ ≠ θ₀ →
      (∫ ω, Real.log (f θ (X 0 ω)) ∂P) < ∫ ω, Real.log (f θ₀ (X 0 ω)) ∂P)
    (hC2 : ∀ᵐ x ∂(P.map (X 0)),
      ContDiffOn ℝ 2 (fun θ => Real.log (f θ x)) (Metric.ball θ₀ (2 * δ)))
    {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef)
    {H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hH_cont : ContinuousAt H θ₀) (hH_θ₀ : H θ₀ = I)
    (hH_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤
        hessianSupEnorm (Metric.ball θ₀ (2 * δ)) f H X n ω}) atTop (𝓝 0))
    {prior : EuclideanSpace ℝ (Fin k) → ℝ}
    (hprior_meas : Measurable prior)
    (hprior_nn : ∀ θ ∈ Θ, 0 ≤ prior θ)
    (hprior_int : IntegrableOn prior Θ volume)
    (hprior_one : ∫ θ in Θ, prior θ = 1)
    (hprior_cont : ContinuousAt prior θ₀)
    (hprior_pos : 0 < prior θ₀)
    {θ_mle : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h_mle_aem : ∀ n, AEMeasurable (θ_mle n) P)
    (h_mle_mem : ∀ n ω, θ_mle n ω ∈ Θ)
    (h_mle_max : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsMaxOn (sampleLogLikelihood f X n ω) Θ (θ_mle n ω)) :
    (∀ ζ : EuclideanSpace ℝ (Fin k),
      TendstoInMeasure P
        (fun (n : ℕ) ω => recenteredPosteriorDensity Θ f prior X θ_mle n ω ζ)
        atTop
        (fun _ => (2 * Real.pi) ^ (-(k : ℝ) / 2) * I.det ^ ((1 : ℝ) / 2) *
          Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2))) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ_mle n ω))
      atTop (fun _ => 0) := by
  have hΘ_meas : MeasurableSet Θ := hΘ_compact.isClosed.measurableSet
  have hX_aem : ∀ i, AEMeasurable (X i) P := fun i => (hident i).aemeasurable_fst
  have haesm_all : ∀ n : ℕ,
      (∀ ζ, AEStronglyMeasurable (fun ω => recenteredPosteriorDensity Θ f prior X θ_mle n ω ζ) P) ∧
      AEStronglyMeasurable (fun ω => posteriorMeanVec Θ f prior X n ω) P ∧
      AEStronglyMeasurable
        (fun ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ_mle n ω)) P :=
    fun n => aestronglyMeasurable_posterior_quantities hΘ_meas hf_meas hprior_meas
      hX_aem h_mle_aem n
  have hmle_ae := mle_as_consistent_and_outer_decay hindep hident hΘ_compact hδ hB_sub
    hf_meas hG_int hG_bd hlog_cont hidentif h_mle_mem h_mle_max
  have hct_all := ae_forall_iid_of_ae_map hident hlog_cont
  have hC2_all := ae_forall_iid_of_ae_map hident hC2
  set Δ_n : ℕ → Ω → ℝ := fun n ω =>
    (min 1 (hessianSupEnorm (Metric.ball θ₀ (2 * δ)) f H X n ω)).toReal
  have hΔ_inm : TendstoInMeasure P Δ_n atTop (fun _ => 0) :=
    tendstoInMeasure_clamp_hessianSupEnorm hH_unif
  -- Shared subsequence extractor feeding `laplace_deterministic`:
  have h_subseq : ∀ (ns : ℕ → ℕ), StrictMono ns →
      ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
        ∀ᵐ ω ∂P,
          (∀ ζ : EuclideanSpace ℝ (Fin k),
            Tendsto (fun j => recenteredPosteriorDensity Θ f prior X θ_mle (ns (ns' j)) ω ζ)
              atTop
              (𝓝 ((2 * Real.pi) ^ (-(k : ℝ) / 2) * I.det ^ ((1 : ℝ) / 2) *
                Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2)))) ∧
          Tendsto (fun j =>
            Real.sqrt (ns (ns' j) : ℝ) •
              (posteriorMeanVec Θ f prior X (ns (ns' j)) ω - θ_mle (ns (ns' j)) ω))
            atTop (𝓝 0) := by
    intro ns hns
    obtain ⟨ns', hns', hΔ_ae⟩ := (hΔ_inm.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns', hns', ?_⟩
    filter_upwards [hΔ_ae, hmle_ae, hct_all, hC2_all] with
      ω hΔ_ω ⟨hmle_lim, hmle_crit, hmle_outer⟩ hct_ω hC2_ω
    have hns_comp : StrictMono (ns ∘ ns') := hns.comp hns'
    have hΔ_lt1 : ∀ᶠ j in atTop, Δ_n (ns (ns' j)) ω < 1 :=
      hΔ_ω.eventually (Iio_mem_nhds zero_lt_one)
    have hev_reg : ∀ᶠ j in atTop,
        ContinuousOn (sampleLogLikelihood f X (ns (ns' j)) ω) Θ ∧
        ContDiffOn ℝ 2 (sampleLogLikelihood f X (ns (ns' j)) ω) (Metric.ball θ₀ (2 * δ)) ∧
        fderiv ℝ (sampleLogLikelihood f X (ns (ns' j)) ω) (θ_mle (ns (ns' j)) ω) = 0 ∧
        (∀ θ ∈ Metric.ball θ₀ (2 * δ),
          ‖((ns ∘ ns') j : ℝ)⁻¹ •
            hessianMatrix (sampleLogLikelihood f X (ns (ns' j)) ω) θ + H θ‖ ≤
            Δ_n (ns (ns' j)) ω) := by
      filter_upwards [hns_comp.tendsto_atTop.eventually hmle_crit, hΔ_lt1] with j hcrit_j hΔ1_j
      refine ⟨continuousOn_finsetSum _ fun i _ => hct_ω i,
        ContDiffOn.sum fun i _ => hC2_ω i, hcrit_j,
        hessianMatrix_bound_of_clamp_lt_one hΔ1_j⟩
    have houter_sub : ∀ r > 0, ∃ c > 0, ∀ᶠ j in atTop,
        ∀ θ ∈ Θ \ Metric.ball θ₀ r,
          sampleLogLikelihood f X ((ns ∘ ns') j) ω θ -
            sampleLogLikelihood f X ((ns ∘ ns') j) ω (θ_mle ((ns ∘ ns') j) ω) ≤
              -c * ((ns ∘ ns') j : ℝ) := by
      intro r hr
      obtain ⟨c, hc_pos, hev_c⟩ := hmle_outer r hr
      exact ⟨c, hc_pos, hns_comp.tendsto_atTop.eventually hev_c⟩
    exact laplace_deterministic hΘ_compact hprior_meas hprior_nn hprior_int hprior_one
      hprior_cont hprior_pos hI hH_cont hH_θ₀ hδ hB_sub hns_comp
      (L_seq := fun j => sampleLikelihood f X ((ns ∘ ns') j) ω)
      (ℓ_seq := fun j => sampleLogLikelihood f X ((ns ∘ ns') j) ω)
      (a_seq := fun j => θ_mle ((ns ∘ ns') j) ω)
      (Δ_seq := fun j => Δ_n ((ns ∘ ns') j) ω)
      (fun j θ hθ => sampleLikelihood_eq_exp hf_pos X ((ns ∘ ns') j) ω hθ)
      (hmle_lim.comp hns_comp.tendsto_atTop)
      hΔ_ω hev_reg houter_sub
  refine ⟨fun ζ => ?_, ?_⟩
  · rw [exists_seq_tendstoInMeasure_atTop_iff (fun n => (haesm_all n).1 ζ)]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := h_subseq ns hns
    exact ⟨ns', hns', hae.mono fun ω hω => hω.1 ζ⟩
  · rw [exists_seq_tendstoInMeasure_atTop_iff (fun n => (haesm_all n).2.2)]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := h_subseq ns hns
    exact ⟨ns', hns', hae.mono fun ω hω => hω.2⟩

/-- PSE Theorem 16.2. Pointwise Bernstein-von Mises posterior density asymptotics: for i.i.d.
observations from `f(· | θ₀)` on a compact parameter space `Θ ⊂ ℝ^k` with `θ₀ ∈ interior Θ`,
strict identification, local `C²` regularity with uniform Hessian convergence to positive definite
`I`, and a proper prior density `prior` continuous and positive at `θ₀`, for every `ζ ∈ ℝ^k` the
recentered posterior density `n^{-k/2} π(θ̂_n - n^{-1/2} ζ | X_1, …, X_n)` converges in probability
to `(2π)^{-k/2} (det I)^{1/2} exp(-ζ' I ζ / 2)`. -/
theorem theorem_16_2 {k : ℕ} {𝒳 Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_compact : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin k)} {δ : ℝ} (hδ : 0 < δ)
    (hB_sub : Metric.ball θ₀ (2 * δ) ⊆ Θ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_pos : ∀ θ ∈ Θ, ∀ x : 𝒳, 0 < f θ x)
    {G : 𝒳 → ℝ} (hG_int : Integrable (fun ω => G (X 0 ω)) P)
    (hG_bd : ∀ᵐ x ∂(P.map (X 0)), ∀ θ ∈ Θ, |Real.log (f θ x)| ≤ G x)
    (hlog_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (fun θ => Real.log (f θ x)) Θ)
    (hidentif : ∀ θ ∈ Θ, θ ≠ θ₀ →
      (∫ ω, Real.log (f θ (X 0 ω)) ∂P) < ∫ ω, Real.log (f θ₀ (X 0 ω)) ∂P)
    (hC2 : ∀ᵐ x ∂(P.map (X 0)),
      ContDiffOn ℝ 2 (fun θ => Real.log (f θ x)) (Metric.ball θ₀ (2 * δ)))
    {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef)
    {H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hH_cont : ContinuousAt H θ₀) (hH_θ₀ : H θ₀ = I)
    (hH_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤
        hessianSupEnorm (Metric.ball θ₀ (2 * δ)) f H X n ω}) atTop (𝓝 0))
    {prior : EuclideanSpace ℝ (Fin k) → ℝ}
    (hprior_meas : Measurable prior)
    (hprior_nn : ∀ θ ∈ Θ, 0 ≤ prior θ)
    (hprior_int : IntegrableOn prior Θ volume)
    (hprior_one : ∫ θ in Θ, prior θ = 1)
    (hprior_cont : ContinuousAt prior θ₀)
    (hprior_pos : 0 < prior θ₀)
    {θ_mle : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h_mle_aem : ∀ n, AEMeasurable (θ_mle n) P)
    (h_mle_mem : ∀ n ω, θ_mle n ω ∈ Θ)
    (h_mle_max : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsMaxOn (sampleLogLikelihood f X n ω) Θ (θ_mle n ω)) :
    ∀ ζ : EuclideanSpace ℝ (Fin k),
      TendstoInMeasure P
        (fun n ω => recenteredPosteriorDensity Θ f prior X θ_mle n ω ζ)
        atTop
        (fun _ => (2 * Real.pi) ^ (-(k : ℝ) / 2) * I.det ^ ((1 : ℝ) / 2) *
          Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2)) :=
  (bvm_density_and_mean_diff hindep hident hΘ_compact hδ hB_sub hf_meas hf_pos hG_int hG_bd
    hlog_cont hidentif hC2 hI hH_cont hH_θ₀ hH_unif hprior_meas hprior_nn hprior_int
    hprior_one hprior_cont hprior_pos h_mle_aem h_mle_mem h_mle_max).1

/-- PSE Theorem 16.3. Asymptotic equivalence and normality of the posterior mean: under the
Bernstein-von Mises regularity conditions together with mean-zero `L²` score of covariance `I`,
`√n (θ̄_n - θ̂_n) →p 0` and `√n (θ̄_n - θ₀) ⇝ N(0, I⁻¹)`. -/
theorem theorem_16_3 {k : ℕ} {𝒳 Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_compact : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin k)} {δ : ℝ} (hδ : 0 < δ)
    (hB_sub : Metric.ball θ₀ (2 * δ) ⊆ Θ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_pos : ∀ θ ∈ Θ, ∀ x : 𝒳, 0 < f θ x)
    {G : 𝒳 → ℝ} (hG_int : Integrable (fun ω => G (X 0 ω)) P)
    (hG_bd : ∀ᵐ x ∂(P.map (X 0)), ∀ θ ∈ Θ, |Real.log (f θ x)| ≤ G x)
    (hlog_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (fun θ => Real.log (f θ x)) Θ)
    (hidentif : ∀ θ ∈ Θ, θ ≠ θ₀ →
      (∫ ω, Real.log (f θ (X 0 ω)) ∂P) < ∫ ω, Real.log (f θ₀ (X 0 ω)) ∂P)
    (hC2 : ∀ᵐ x ∂(P.map (X 0)),
      ContDiffOn ℝ 2 (fun θ => Real.log (f θ x)) (Metric.ball θ₀ (2 * δ)))
    (hs_L2 : MemLp (fun ω => gradient (fun θ => Real.log (f θ (X 0 ω))) θ₀) 2 P)
    (hs_zero : (∫ ω, gradient (fun θ => Real.log (f θ (X 0 ω))) θ₀ ∂P) = 0)
    {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef)
    (hI_cov : covMatrix (fun ω => gradient (fun θ => Real.log (f θ (X 0 ω))) θ₀) P = I)
    {H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hH_cont : ContinuousAt H θ₀) (hH_θ₀ : H θ₀ = I)
    (hH_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤
        hessianSupEnorm (Metric.ball θ₀ (2 * δ)) f H X n ω}) atTop (𝓝 0))
    {prior : EuclideanSpace ℝ (Fin k) → ℝ}
    (hprior_meas : Measurable prior)
    (hprior_nn : ∀ θ ∈ Θ, 0 ≤ prior θ)
    (hprior_int : IntegrableOn prior Θ volume)
    (hprior_one : ∫ θ in Θ, prior θ = 1)
    (hprior_cont : ContinuousAt prior θ₀)
    (hprior_pos : 0 < prior θ₀)
    {θ_mle : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h_mle_aem : ∀ n, AEMeasurable (θ_mle n) P)
    (h_mle_mem : ∀ n ω, θ_mle n ω ∈ Θ)
    (h_mle_max : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsMaxOn (sampleLogLikelihood f X n ω) Θ (θ_mle n ω))
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : HasLaw Z (multivariateGaussian 0 I⁻¹) P') :
    TendstoInMeasure P
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ_mle n ω))
      atTop (fun _ => 0) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ₀))
      atTop Z (fun _ => P) P' := by
  have hdiff := (bvm_density_and_mean_diff hindep hident hΘ_compact hδ hB_sub hf_meas hf_pos
    hG_int hG_bd hlog_cont hidentif hC2 hI hH_cont hH_θ₀ hH_unif hprior_meas hprior_nn
    hprior_int hprior_one hprior_cont hprior_pos h_mle_aem h_mle_mem h_mle_max).2
  refine ⟨hdiff, ?_⟩
  have hmle_ae := mle_as_consistent_and_outer_decay hindep hident hΘ_compact hδ hB_sub
    hf_meas hG_int hG_bd hlog_cont hidentif h_mle_mem h_mle_max
  have hmle_inm : TendstoInMeasure P θ_mle atTop (fun _ => θ₀) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (h_mle_aem n).aestronglyMeasurable)
      (hmle_ae.mono fun _ h => h.1)
  have hmle_clt := mle_asymptotic_normality hindep hident hδ hf_meas hC2 hs_L2 hs_zero
    hI hI_cov hH_cont hH_θ₀ hH_unif h_mle_aem hmle_inm (hmle_ae.mono fun _ h => h.2.1) hZ
  have hΘ_meas : MeasurableSet Θ := hΘ_compact.isClosed.measurableSet
  have hX_aem : ∀ i, AEMeasurable (X i) P := fun i => (hident i).aemeasurable_fst
  have hbayes_aem : ∀ n : ℕ, AEMeasurable
      (fun ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ₀)) P := by
    intro n
    have hmean_aesm := (aestronglyMeasurable_posterior_quantities hΘ_meas hf_meas hprior_meas
      hX_aem h_mle_aem n).2.1
    exact ((hmean_aesm.aemeasurable).sub_const θ₀).const_smul (Real.sqrt (n : ℝ))
  have hsub_eq :
      ((fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ₀)) -
        fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_mle n ω - θ₀)) =
        fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ_mle n ω) := by
    ext n ω i
    simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsub_inm : TendstoInMeasure P
      ((fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (posteriorMeanVec Θ f prior X n ω - θ₀)) -
        fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_mle n ω - θ₀))
      atTop 0 := by
    rw [hsub_eq]
    exact hdiff
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub _ Z
    hmle_clt hsub_inm hbayes_aem

end Hansen_PSE.Ch16
