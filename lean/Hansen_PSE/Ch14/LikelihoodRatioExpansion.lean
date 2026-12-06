import Hansen_PSE.Ch14.LikelihoodRatioChart
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
PSE Chapter 14: Nonlinear-to-Affine Likelihood-Ratio Asymptotic Equivalence.

Establishes `logLR_nonlinear_sub_affine_oP`, showing that under DQM, positive-definite Fisher
information, and a two-point log-likelihood envelope at `β₀`, the log-likelihood ratio comparing an
unrestricted estimator `β_hat` against a constrained-efficient estimator `β_tilde` differs by
`o_{P_{β₀}^n}(1)` from the log-likelihood ratio against its tangent-space projection
`β₀ + B (B* (β_tilde - β₀))`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open AsymptoticStatistics AsymptoticStatistics.AsymptoticRepresentation
open StatLean.HypothesisTesting
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Hansen_PSE.Ch14

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Under `productMeasure M μ β₀ n`, the event that at least one coordinate has zero density at `β₀`
has probability zero. -/
lemma productMeasure_compl_density_ne_zero_measureReal {𝓧 : Type*} [MeasurableSpace 𝓧]
    {k : ℕ} (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k)))
    (μ : Measure 𝓧) [SigmaFinite μ]
    (β₀ : EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    (productMeasure M μ β₀ n).real {ω : Fin n → 𝓧 | ∀ i : Fin n, M.density β₀ (ω i) ≠ 0}ᶜ = 0 := by
  set ν₀ : Measure 𝓧 := μ.withDensity fun x => ENNReal.ofReal (M.density β₀ x)
  set S0 : Set 𝓧 := {x | M.density β₀ x = 0}
  have hS0_meas : MeasurableSet S0 := (M.density_meas β₀) (measurableSet_singleton 0)
  have hS0_null : ν₀ S0 = 0 := by
    rw [withDensity_apply _ hS0_meas,
      setLIntegral_congr_fun hS0_meas (g := fun _ => 0)
        (fun x hx => by simp [Set.mem_ofPred_eq.mp hx])]
    simp
  have hae_s : ∀ᵐ ω ∂(productMeasure M μ β₀ n), ∀ i : Fin n, M.density β₀ (ω i) ≠ 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hpi : {ω : Fin n → 𝓧 | ¬ M.density β₀ (ω i) ≠ 0} =
        Set.univ.pi (fun j => if j = i then S0 else Set.univ) := by
      ext ω; simp only [Set.mem_ofPred_eq, not_not, Set.mem_univ_pi]
      constructor
      · intro h j; by_cases hj : j = i <;> simp [hj, S0, h]
      · intro h; simpa [S0] using h i
    rw [hpi, productMeasure, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hS0_null)
  rw [ae_iff] at hae_s
  simp only [measureReal_def]
  rw [show {ω : Fin n → 𝓧 | ∀ i : Fin n, M.density β₀ (ω i) ≠ 0}ᶜ =
    {ω | ¬ ∀ i, M.density β₀ (ω i) ≠ 0} from rfl, hae_s]
  simp

private lemma exists_envelope_avg_bound {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k)))
    (μ : Measure 𝓧) [SigmaFinite μ] (hPDF : IsPDFOf M μ)
    (β₀ : EuclideanSpace ℝ (Fin k))
    (Menv : 𝓧 → ℝ) (hMenv_meas : Measurable Menv)
    (hMenv_int : Integrable Menv (μ.withDensity fun x => ENNReal.ofReal (M.density β₀ x)))
    {η : ℝ} (hη : 0 < η) :
    ∃ K_M : ℝ, 0 < K_M ∧ ∀ n : ℕ, 1 ≤ n →
      (productMeasure M μ β₀ n).real
        {ω : Fin n → 𝓧 | K_M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |Menv (ω i)|} < η / 4 := by
  set ν₁ : Measure 𝓧 := μ.withDensity fun x => ENNReal.ofReal (M.density β₀ x)
  have hν₁_prob : IsProbabilityMeasure ν₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hPDF.density_integrable β₀)
        (Eventually.of_forall (M.density_nonneg β₀)),
      hPDF.density_integral_eq_one β₀, ENNReal.ofReal_one]
  have : ∀ n : ℕ, IsProbabilityMeasure (productMeasure M μ β₀ n) :=
    fun n => productMeasure_isProbabilityMeasure M μ hPDF β₀ n
  have hMabs_int : Integrable (fun x => |Menv x|) ν₁ := hMenv_int.abs
  set μM : ℝ := ∫ x, |Menv x| ∂ν₁
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  set K_M : ℝ := 4 * (μM + 1) / η
  have hKM_pos : 0 < K_M := by dsimp [K_M]; positivity
  refine ⟨K_M, hKM_pos, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let avgM : (Fin n → 𝓧) → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, |Menv (ω i)|
  have havg_nn : ∀ ω, 0 ≤ avgM ω := fun ω =>
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hcoord_int : ∀ i : Fin n, Integrable (fun ω : Fin n → 𝓧 => |Menv (ω i)|)
      (productMeasure M μ β₀ n) := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => ν₁) i
    exact hmp.integrable_comp_of_integrable hMabs_int
  have havg_int : Integrable avgM (productMeasure M μ β₀ n) :=
    (integrable_finsetSum Finset.univ fun i _ => hcoord_int i).const_mul _
  have havg_mean : (∫ ω, avgM ω ∂productMeasure M μ β₀ n) = μM := by
    dsimp [avgM]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hcoord_int i]
    have hterm : ∀ i : Fin n,
        (∫ ω : Fin n → 𝓧, |Menv (ω i)| ∂productMeasure M μ β₀ n) = μM := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin n => ν₁) i
      have hmap_eq : (productMeasure M μ β₀ n).map (fun f : Fin n → 𝓧 => f i) = ν₁ := hmp.map_eq
      have hmap := integral_map (μ := productMeasure M μ β₀ n) (measurable_pi_apply i).aemeasurable
        hMenv_meas.abs.aestronglyMeasurable
      rw [hmap_eq] at hmap
      exact hmap.symm
    simp_rw [hterm]
    simp [hn_pos.ne']
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ havg_nn) havg_int K_M
  rw [havg_mean] at hmk
  have hle : (productMeasure M μ β₀ n).real {ω | K_M ≤ avgM ω} ≤ μM / K_M :=
    (le_div_iff₀' hKM_pos).mpr hmk
  have hlt : μM / K_M < η / 4 := by
    dsimp [K_M]
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (μM + 1))
      (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact lt_of_le_of_lt hle hlt

private lemma abs_logLR_sub_affine_le
    {𝓧 : Type*} [MeasurableSpace 𝓧] {k n : ℕ} (hn1 : 1 ≤ n)
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k)))
    (β₀ : EuclideanSpace ℝ (Fin k))
    (hsupp : ∀ (β : EuclideanSpace ℝ (Fin k)) (x : 𝓧),
      M.density β₀ x ≠ 0 → M.density β x ≠ 0)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin k))
    (Menv : 𝓧 → ℝ) (δ : ℝ)
    (henv : ∀ β β' : EuclideanSpace ℝ (Fin k), ‖β - β₀‖ ≤ δ → ‖β' - β₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density β x / M.density β₀ x)
          - Real.log (M.density β' x / M.density β₀ x) - ⟪β - β', ℓ x⟫|
        ≤ Menv x * (‖β - β₀‖ + ‖β' - β₀‖) * ‖β - β'‖)
    (β_hat β_tilde β_aff : ∀ m, (Fin m → 𝓧) → EuclideanSpace ℝ (Fin k))
    (ω : Fin n → 𝓧)
    (hg : ∀ i : Fin n, M.density β₀ (ω i) ≠ 0)
    {S_rad K_Z K_M : ℝ} (_hKM_nn : 0 ≤ K_M)
    (hbt_δ : ‖β_tilde n ω - β₀‖ ≤ δ)
    (hba_δ : ‖β_aff n ω - β₀‖ ≤ δ)
    (hsum_rad : ‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖ ≤ S_rad / Real.sqrt n)
    (hZ_le : ‖scoreSum ℓ n ω‖ ≤ K_Z)
    (hM_le : (n : ℝ)⁻¹ * ∑ i : Fin n, |Menv (ω i)| ≤ K_M) :
    |logLRStatistic M β_hat β_tilde n ω - logLRStatistic M β_hat β_aff n ω| ≤
      (2 * K_Z + 2 * K_M * max 0 S_rad) *
        ‖Real.sqrt n • (β_tilde n ω - β_aff n ω)‖ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set R_vec : EuclideanSpace ℝ (Fin k) := Real.sqrt n • (β_tilde n ω - β_aff n ω)
  set d_vec : EuclideanSpace ℝ (Fin k) := β_tilde n ω - β_aff n ω
  have hLR_sub :
      logLRStatistic M β_hat β_tilde n ω - logLRStatistic M β_hat β_aff n ω =
      -2 * ∑ i : Fin n,
        (Real.log (M.density (β_tilde n ω) (ω i) / M.density β₀ (ω i)) -
          Real.log (M.density (β_aff n ω) (ω i) / M.density β₀ (ω i))) := by
    unfold logLRStatistic
    have hterm : ∀ i : Fin n,
        Real.log (M.density (β_hat n ω) (ω i) / M.density (β_tilde n ω) (ω i)) -
          Real.log (M.density (β_hat n ω) (ω i) / M.density (β_aff n ω) (ω i)) =
        -(Real.log (M.density (β_tilde n ω) (ω i) / M.density β₀ (ω i)) -
          Real.log (M.density (β_aff n ω) (ω i) / M.density β₀ (ω i))) := by
      intro i
      have h0 := hg i
      have h1' := hsupp (β_hat n ω) (ω i) h0
      have h2' := hsupp (β_tilde n ω) (ω i) h0
      have h3' := hsupp (β_aff n ω) (ω i) h0
      rw [Real.log_div h1' h2', Real.log_div h1' h3', Real.log_div h2' h0, Real.log_div h3' h0]
      ring
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hterm, Finset.sum_neg_distrib]
    ring
  have hd_norm : ‖d_vec‖ = ‖R_vec‖ / Real.sqrt n := by
    have h1' : ‖R_vec‖ = Real.sqrt n * ‖d_vec‖ := by
      dsimp [R_vec, d_vec]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsn_pos]
    rw [h1', mul_div_cancel_left₀ _ hsn_pos.ne']
  have hlin_sum : ∑ i : Fin n, ⟪d_vec, ℓ (ω i)⟫ = ⟪R_vec, scoreSum ℓ n ω⟫ := by
    dsimp [R_vec, scoreSum, d_vec]
    rw [real_inner_smul_left, real_inner_smul_right, ← inner_sum, ← mul_assoc,
      mul_inv_cancel₀ hsn_pos.ne', one_mul]
  have hsum_decomp :
      ∑ i : Fin n,
        (Real.log (M.density (β_tilde n ω) (ω i) / M.density β₀ (ω i)) -
          Real.log (M.density (β_aff n ω) (ω i) / M.density β₀ (ω i))) =
      (∑ i : Fin n,
        (Real.log (M.density (β_tilde n ω) (ω i) / M.density β₀ (ω i)) -
          Real.log (M.density (β_aff n ω) (ω i) / M.density β₀ (ω i)) -
          ⟪d_vec, ℓ (ω i)⟫)) + ⟪R_vec, scoreSum ℓ n ω⟫ := by
    rw [← hlin_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  set S_pos : ℝ := max 0 S_rad
  have hS_pos_nn : 0 ≤ S_pos := le_max_left 0 S_rad
  have hsum_rad' : ‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖ ≤ S_pos / Real.sqrt n :=
    hsum_rad.trans (div_le_div_of_nonneg_right (le_max_right 0 S_rad) hsn_pos.le)
  have hrem_bound :
      |∑ i : Fin n,
        (Real.log (M.density (β_tilde n ω) (ω i) / M.density β₀ (ω i)) -
          Real.log (M.density (β_aff n ω) (ω i) / M.density β₀ (ω i)) -
          ⟪d_vec, ℓ (ω i)⟫)| ≤
      K_M * S_pos * ‖R_vec‖ := by
    have hpt : ∀ i : Fin n,
        |Real.log (M.density (β_tilde n ω) (ω i) / M.density β₀ (ω i)) -
          Real.log (M.density (β_aff n ω) (ω i) / M.density β₀ (ω i)) -
          ⟪d_vec, ℓ (ω i)⟫| ≤
        |Menv (ω i)| * ((n : ℝ)⁻¹ * (S_pos * ‖R_vec‖)) := by
      intro i
      refine (henv (β_tilde n ω) (β_aff n ω) hbt_δ hba_δ (ω i)).trans ?_
      have hprod_le :
          (‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖) * ‖d_vec‖ ≤
          (n : ℝ)⁻¹ * (S_pos * ‖R_vec‖) := by
        calc (‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖) * ‖d_vec‖
            ≤ (S_pos / Real.sqrt n) * (‖R_vec‖ / Real.sqrt n) := by
              rw [← hd_norm]
              exact mul_le_mul_of_nonneg_right hsum_rad' (norm_nonneg _)
          _ = S_pos * ‖R_vec‖ / (Real.sqrt n * Real.sqrt n) := by ring
          _ = (n : ℝ)⁻¹ * (S_pos * ‖R_vec‖) := by
              rw [Real.mul_self_sqrt hn_pos.le, div_eq_inv_mul]
      have hnn_lhs : 0 ≤ (‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖) * ‖d_vec‖ := by positivity
      calc Menv (ω i) * (‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖) * ‖d_vec‖
          = Menv (ω i) * ((‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖) * ‖d_vec‖) := by ring
        _ ≤ |Menv (ω i)| * ((‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖) * ‖d_vec‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hnn_lhs
        _ ≤ |Menv (ω i)| * ((n : ℝ)⁻¹ * (S_pos * ‖R_vec‖)) :=
            mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    have hsum1 :
        |∑ i : Fin n,
          (Real.log (M.density (β_tilde n ω) (ω i) / M.density β₀ (ω i)) -
            Real.log (M.density (β_aff n ω) (ω i) / M.density β₀ (ω i)) -
            ⟪d_vec, ℓ (ω i)⟫)| ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, |Menv (ω i)|) * (S_pos * ‖R_vec‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => hpt i).trans (le_of_eq ?_))
      rw [← Finset.sum_mul]; ring
    exact hsum1.trans ((mul_le_mul_of_nonneg_right hM_le (mul_nonneg hS_pos_nn (norm_nonneg _))).trans
      (le_of_eq (by ring)))
  have hinner_bound : |⟪R_vec, scoreSum ℓ n ω⟫| ≤ K_Z * ‖R_vec‖ := by
    rw [mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hZ_le (norm_nonneg _))
  rw [hLR_sub, abs_mul, abs_neg, abs_of_pos two_pos, hsum_decomp]
  have hcomb := (abs_add_le _ _).trans (add_le_add hrem_bound hinner_bound)
  linarith

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Shows `|logLRStatistic M β_hat β_tilde n - logLRStatistic M β_hat (β₀ + B (B* (β_tilde n - β₀))) n|`
converges in probability to `0` under `productMeasure M μ β₀ n`. -/
lemma logLR_nonlinear_sub_affine_oP
    {𝓧 : Type*} [MeasurableSpace 𝓧] {k m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ)
    (β₀ : EuclideanSpace ℝ (Fin k))
    (h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) (hh'_ne : h' ≠ 0)
    (hsupp : ∀ (β : EuclideanSpace ℝ (Fin k)) (x : 𝓧),
      M.density β₀ x ≠ 0 → M.density β x ≠ 0)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin k)) (hℓ : Measurable ℓ)
    (hDQM : DifferentiableQuadraticMean M μ β₀ ℓ)
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ_pd : J.PosDef)
    (hJ : ∀ u v : EuclideanSpace ℝ (Fin k),
      fisherInformation M μ β₀ ℓ u v = ⟪u, mulVecE J v⟫)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hB_iso : Isometry B)
    (hB_range :
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
        LinearMap.ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ))
    (JB : Matrix (Fin m) (Fin m) ℝ)
    (hJB_rel : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪u, mulVecE JB v⟫ = ⟪B u, mulVecE J (B v)⟫)
    (β_hat β_tilde : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k))
    (hβ_tilde_eff : IsRestrictedAsymptoticallyLinear M μ β₀ ℓ J h' β_tilde)
    (Menv : 𝓧 → ℝ) (hMenv_meas : Measurable Menv)
    (hMenv_int : Integrable Menv (μ.withDensity fun x => ENNReal.ofReal (M.density β₀ x)))
    (δ : ℝ) (hδ : 0 < δ)
    (henv : ∀ β β' : EuclideanSpace ℝ (Fin k), ‖β - β₀‖ ≤ δ → ‖β' - β₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density β x / M.density β₀ x)
          - Real.log (M.density β' x / M.density β₀ x) - ⟪β - β', ℓ x⟫|
        ≤ Menv x * (‖β - β₀‖ + ‖β' - β₀‖) * ‖β - β'‖)
    {ε : ℝ} (hε : 0 < ε) :
    let γ_hat := fun n (ω : Fin n → 𝓧) => ContinuousLinearMap.adjoint B (β_tilde n ω - β₀)
    Tendsto (fun n => (productMeasure M μ β₀ n).real
      {ω : Fin n → 𝓧 | ε ≤ |logLRStatistic M β_hat β_tilde n ω -
        logLRStatistic M β_hat (fun n ω => β₀ + B (γ_hat n ω)) n ω|})
      atTop (𝓝 0) := by
  dsimp only
  have : ∀ n : ℕ, IsProbabilityMeasure (productMeasure M μ β₀ n) :=
    fun n => productMeasure_isProbabilityMeasure M μ hPDF β₀ n
  let γ_hat : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m) :=
    fun n ω => ContinuousLinearMap.adjoint B (β_tilde n ω - β₀)
  let β_aff : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k) :=
    fun n ω => β₀ + B (γ_hat n ω)
  have hsm_meas : ∀ n, Measurable (scoreSum ℓ n) := by
    intro n; unfold scoreSum
    exact (Finset.measurable_sum Finset.univ
      (fun i _ => hℓ.comp (measurable_pi_apply i))).const_smul (Real.sqrt n)⁻¹
  have hScore_wc : WeakConverges
      (fun n => (productMeasure M μ β₀ n).map (scoreSum ℓ n))
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) J) :=
    scoreSum_weakly_converges M μ β₀ ℓ hℓ
      (hPDF.density_integral_eq_one β₀) (hPDF.density_integrable β₀)
      (fun _ _ => hPDF.density_integral_eq_one _) (fun _ _ => hPDF.density_integrable _)
      hDQM J hJ_pd.posSemidef hJ
  let R_tan : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt n • (β_tilde n ω - β_aff n ω)
  have hR_tan_oP : ∀ τ : ℝ, 0 < τ →
      Tendsto (fun n => (productMeasure M μ β₀ n).real {ω | τ ≤ ‖R_tan n ω‖}) atTop (𝓝 0) := by
    intro τ hτ
    set C_op : ℝ := 1 + ‖B‖ * ‖ContinuousLinearMap.adjoint B‖
    have hC_pos : 0 < C_op := by dsimp [C_op]; positivity
    have hbase := hβ_tilde_eff (τ / C_op) (div_pos hτ hC_pos)
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hbase
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    set Δ : EuclideanSpace ℝ (Fin k) :=
      Real.sqrt n • (β_tilde n ω - β₀) - restrictedScoreTransform J h' (scoreSum ℓ n ω)
    obtain ⟨hw_eq, hBB_eq⟩ := restrictedScoreTransform_eq_B_JB_inv hJ_pd hh'_ne hB_iso
      hB_range hJB_rel (scoreSum ℓ n ω)
    have hR_eq : R_tan n ω = Δ - B (ContinuousLinearMap.adjoint B Δ) := by
      dsimp [R_tan, β_aff, γ_hat, Δ]
      have h1 : β_tilde n ω - (β₀ + B (ContinuousLinearMap.adjoint B (β_tilde n ω - β₀))) =
          (β_tilde n ω - β₀) - B (ContinuousLinearMap.adjoint B (β_tilde n ω - β₀)) := by abel
      rw [h1, smul_sub, ← map_smul B, ← map_smul (ContinuousLinearMap.adjoint B)]
      rw [map_sub (ContinuousLinearMap.adjoint B), map_sub B, hw_eq, hBB_eq]
      abel
    have hnorm_le : ‖R_tan n ω‖ ≤ C_op * ‖Δ‖ := by
      rw [hR_eq]
      calc ‖Δ - B (ContinuousLinearMap.adjoint B Δ)‖
          ≤ ‖Δ‖ + ‖B (ContinuousLinearMap.adjoint B Δ)‖ := norm_sub_le _ _
        _ ≤ ‖Δ‖ + ‖B‖ * (‖ContinuousLinearMap.adjoint B‖ * ‖Δ‖) := by
            gcongr
            exact (B.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.adjoint B).le_opNorm _)
                (norm_nonneg B))
        _ = C_op * ‖Δ‖ := by dsimp [C_op]; ring
    exact (div_le_iff₀' hC_pos).mpr (hω.trans hnorm_le)
  rw [Metric.tendsto_nhds]
  intro η hη
  have : IsProbabilityMeasure
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) J) := by
    unfold ProbabilityTheory.multivariateGaussian
    infer_instance
  obtain ⟨K_Z, _hKZ_pos, hev_Z_le⟩ :=
    exists_radius_eventually_measureReal_norm_le hsm_meas hScore_wc (α := η / 8) (by positivity)
  have hev_Z : ∀ᶠ n in atTop,
      (productMeasure M μ β₀ n).real {ω | K_Z ≤ ‖scoreSum ℓ n ω‖} < η / 4 :=
    hev_Z_le.mono fun _ hn => lt_of_le_of_lt hn (by linarith)
  obtain ⟨K_M, hKM_pos, hMarkov_M⟩ :=
    exists_envelope_avg_bound M μ hPDF β₀ Menv hMenv_meas hMenv_int hη
  let L_rst : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    B.comp ((Matrix.toEuclideanCLM (𝕜 := ℝ) JB⁻¹).comp (ContinuousLinearMap.adjoint B))
  have hL_rst_eq : ∀ z, L_rst z = restrictedScoreTransform J h' z :=
    fun z => (restrictedScoreTransform_eq_B_JB_inv hJ_pd hh'_ne hB_iso hB_range hJB_rel z).1.symm
  set C_est : ℝ := (‖L_rst‖ + 1) * K_Z + 1
  have hC_est_pos : 0 < C_est := by dsimp [C_est]; positivity
  set R_rad : ℝ := (1 + ‖B‖ * ‖ContinuousLinearMap.adjoint B‖) * C_est
  have hR_rad_pos : 0 < R_rad := by dsimp [R_rad]; positivity
  set C_tot : ℝ := 2 * K_Z + 2 * K_M * max 0 R_rad
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  set τ : ℝ := min 1 (ε / (C_tot + 1))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hev_Δ : ∀ᶠ n in atTop, (productMeasure M μ β₀ n).real
      {ω | 1 ≤ ‖Real.sqrt n • (β_tilde n ω - β₀) -
        restrictedScoreTransform J h' (scoreSum ℓ n ω)‖} < η / 4 :=
    (hβ_tilde_eff 1 zero_lt_one).eventually_lt_const (by positivity)
  have hev_R : ∀ᶠ n in atTop, (productMeasure M μ β₀ n).real
      {ω | τ ≤ ‖R_tan n ω‖} < η / 4 :=
    (hR_tan_oP τ hτ_pos).eventually_lt_const (by positivity)
  obtain ⟨N_δ, hN_δ⟩ := exists_nat_gt ((R_rad / δ) ^ 2 + 1)
  filter_upwards [hev_Z, hev_Δ, hev_R, eventually_ge_atTop (max 1 N_δ)] with
    n hnZ hnΔ hnR hn_big
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_big
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hrad_le_δ : R_rad / Real.sqrt n ≤ δ := by
    have hN_le : (N_δ : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn_big)
    have hgt : (R_rad / δ) ^ 2 < n := lt_of_lt_of_le (by linarith [hN_δ]) hN_le
    have hsq_lt : R_rad / δ < Real.sqrt n := by
      rw [← Real.sqrt_sq (div_pos hR_rad_pos hδ).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    exact (div_le_iff₀ hsn_pos).mpr ((div_lt_iff₀' hδ).mp hsq_lt).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set G_supp : Set (Fin n → 𝓧) := {ω | ∀ i : Fin n, M.density β₀ (ω i) ≠ 0}
  have hG_supp_null : (productMeasure M μ β₀ n).real G_suppᶜ = 0 :=
    productMeasure_compl_density_ne_zero_measureReal M μ β₀ n
  set E1 : Set (Fin n → 𝓧) := {ω | K_Z ≤ ‖scoreSum ℓ n ω‖}
  set E2 : Set (Fin n → 𝓧) :=
    {ω | K_M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |Menv (ω i)|}
  set E3 : Set (Fin n → 𝓧) :=
    {ω | 1 ≤ ‖Real.sqrt n • (β_tilde n ω - β₀) -
      restrictedScoreTransform J h' (scoreSum ℓ n ω)‖}
  set E4 : Set (Fin n → 𝓧) := {ω | τ ≤ ‖R_tan n ω‖}
  have hincl :
      {ω : Fin n → 𝓧 | ε ≤ |logLRStatistic M β_hat β_tilde n ω -
        logLRStatistic M β_hat β_aff n ω|} ⊆
      (((E1 ∪ E2) ∪ E3) ∪ E4) ∪ G_suppᶜ := by
    intro ω hω
    by_cases hg : ω ∈ G_supp
    · by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or] at hnot
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hnot
      have hZ_le : ‖scoreSum ℓ n ω‖ ≤ K_Z := (not_le.mp h1).le
      have hM_le : (n : ℝ)⁻¹ * ∑ i : Fin n, |Menv (ω i)| ≤ K_M := (not_le.mp h2).le
      have hΔ_lt : ‖Real.sqrt n • (β_tilde n ω - β₀) -
          restrictedScoreTransform J h' (scoreSum ℓ n ω)‖ < 1 := not_le.mp h3
      have hR_lt : ‖R_tan n ω‖ < τ := not_le.mp h4
      have hnorm_bt_sqrt : ‖Real.sqrt n • (β_tilde n ω - β₀)‖ ≤ C_est := by
        have htri : ‖Real.sqrt n • (β_tilde n ω - β₀)‖ ≤
            ‖Real.sqrt n • (β_tilde n ω - β₀) -
              restrictedScoreTransform J h' (scoreSum ℓ n ω)‖ +
            ‖L_rst (scoreSum ℓ n ω)‖ := by
          rw [hL_rst_eq]
          simpa using norm_le_norm_sub_add (Real.sqrt n • (β_tilde n ω - β₀))
            (restrictedScoreTransform J h' (scoreSum ℓ n ω))
        have hL_le : ‖L_rst (scoreSum ℓ n ω)‖ ≤ ‖L_rst‖ * K_Z :=
          (L_rst.le_opNorm _).trans (mul_le_mul_of_nonneg_left hZ_le (norm_nonneg _))
        dsimp [C_est]; linarith
      have hnorm_bt : ‖β_tilde n ω - β₀‖ ≤ C_est / Real.sqrt n := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsn_pos] at hnorm_bt_sqrt
        exact (le_div_iff₀' hsn_pos).mpr hnorm_bt_sqrt
      have hbt_δ : ‖β_tilde n ω - β₀‖ ≤ δ := by
        refine hnorm_bt.trans (le_trans ?_ hrad_le_δ)
        refine div_le_div_of_nonneg_right ?_ hsn_pos.le
        exact le_mul_of_one_le_left hC_est_pos.le
          (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hnorm_bg : ‖β_aff n ω - β₀‖ ≤
          (‖B‖ * ‖ContinuousLinearMap.adjoint B‖ * C_est) / Real.sqrt n := by
        dsimp [β_aff, γ_hat]
        rw [add_sub_cancel_left]
        calc ‖B (ContinuousLinearMap.adjoint B (β_tilde n ω - β₀))‖
            ≤ ‖B‖ * (‖ContinuousLinearMap.adjoint B‖ * ‖β_tilde n ω - β₀‖) :=
              (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.adjoint B).le_opNorm _) (norm_nonneg _))
          _ ≤ ‖B‖ * (‖ContinuousLinearMap.adjoint B‖ * (C_est / Real.sqrt n)) := by gcongr
          _ = (‖B‖ * ‖ContinuousLinearMap.adjoint B‖ * C_est) / Real.sqrt n := by ring
      have hbg_δ : ‖β_aff n ω - β₀‖ ≤ δ := by
        refine hnorm_bg.trans (le_trans ?_ hrad_le_δ)
        refine div_le_div_of_nonneg_right ?_ hsn_pos.le
        dsimp [R_rad]
        have h1 : 0 ≤ C_est := hC_est_pos.le
        linarith
      have hsum_rad : ‖β_tilde n ω - β₀‖ + ‖β_aff n ω - β₀‖ ≤ R_rad / Real.sqrt n := by
        refine (add_le_add hnorm_bt hnorm_bg).trans (le_of_eq ?_)
        dsimp [R_rad]; ring
      have hle_lr := abs_logLR_sub_affine_le hn1 M β₀ hsupp ℓ Menv δ henv
        β_hat β_tilde β_aff ω hg hKM_pos.le hbt_δ hbg_δ hsum_rad hZ_le hM_le
      have hτ_bound : C_tot * τ < ε := by
        have hle : τ ≤ ε / (C_tot + 1) := min_le_right _ _
        calc C_tot * τ ≤ C_tot * (ε / (C_tot + 1)) :=
              mul_le_mul_of_nonneg_left hle hC_tot_pos.le
          _ < (C_tot + 1) * (ε / (C_tot + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
          _ = ε := mul_div_cancel₀ _ (by positivity)
      have htot_lt :
          |logLRStatistic M β_hat β_tilde n ω - logLRStatistic M β_hat β_aff n ω| < ε :=
        lt_of_le_of_lt (hle_lr.trans (mul_le_mul_of_nonneg_left hR_lt.le hC_tot_pos.le)) hτ_bound
      exact not_lt_of_ge hω htot_lt
    · exact Or.inr hg
  have hu_le : (productMeasure M μ β₀ n).real ((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ G_suppᶜ) ≤
      (productMeasure M μ β₀ n).real E1 + (productMeasure M μ β₀ n).real E2 +
        (productMeasure M μ β₀ n).real E3 + (productMeasure M μ β₀ n).real E4 +
        (productMeasure M μ β₀ n).real G_suppᶜ := by
    have h1 := measureReal_union_le (μ := productMeasure M μ β₀ n) (((E1 ∪ E2) ∪ E3) ∪ E4) G_suppᶜ
    have h2 := measureReal_union_le (μ := productMeasure M μ β₀ n) ((E1 ∪ E2) ∪ E3) E4
    have h3 := measureReal_union_le (μ := productMeasure M μ β₀ n) (E1 ∪ E2) E3
    have h4 := measureReal_union_le (μ := productMeasure M μ β₀ n) E1 E2
    linarith
  have hE2_lt := hMarkov_M n hn1
  calc (productMeasure M μ β₀ n).real
        {ω | ε ≤ |logLRStatistic M β_hat β_tilde n ω - logLRStatistic M β_hat β_aff n ω|}
      ≤ (productMeasure M μ β₀ n).real ((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ G_suppᶜ) :=
        measureReal_mono hincl (measure_ne_top _ _)
    _ ≤ (productMeasure M μ β₀ n).real E1 + (productMeasure M μ β₀ n).real E2 +
          (productMeasure M μ β₀ n).real E3 + (productMeasure M μ β₀ n).real E4 +
          (productMeasure M μ β₀ n).real G_suppᶜ := hu_le
    _ < η / 4 + η / 4 + η / 4 + η / 4 + 0 := by rw [hG_supp_null]; linarith
    _ = η := by ring

end Hansen_PSE.Ch14
