import Hansen_PSE.Ch06.SampleMomentsAndBLUE
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Matrix.PosDef

/-!
PSE Chapter 6, Part 2: Sample Variance Estimators, Standard Error Bias, and Multivariate Sample
Means & Covariance Matrices (Sections 6.13-6.15).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real Matrix
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch06

/-! ### Sections 6.13-6.14: Variance Estimators and Standard Error Bias -/

/-- PSE Result (6.13 unbiased variance estimator with known mean).
Infeasible variance estimator `σ̃² = n⁻¹ * ∑_{i=1}^n (X_i - μ)²` when the population mean `μ` is
known (Definition 6.13). -/
def knownMeanSampleVar {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (μ : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - μ) ^ 2

/-- PSE Theorem 6.8.
Plug-in sample variance estimator `σ̂² = n⁻¹ * ∑_{i=1}^n (X_i - X̄_n)²` (Definition 6.7). -/
def pluginSampleVar {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2

/-- PSE Theorem 6.9.
Bias-corrected sample variance estimator `s² = (n - 1)⁻¹ * ∑_{i=1}^n (X_i - X̄_n)²`
(Definition 6.13). -/
def sampleVar {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2

/-- PSE Result (6.14 standard error of the sample mean).
Bias-corrected sample standard deviation `s = √(s²)` (Definition 6.13). -/
def sampleStdDev {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (sampleVar X ω)

/-- PSE Theorem 6.9.
Nonnegativity of `sampleVar X` for `1 ≤ n` (and trivially at `n = 0, 1` in Lean since `0⁻¹ = 0`). -/
theorem sampleVar_nonneg {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ sampleVar X ω := by
  unfold sampleVar
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · simp [sampleMean]
  · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_nonneg (inv_nonneg.mpr hn1) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- PSE Theorem 6.9.
Measurability of `sampleVar X` when each `X i` is measurable. -/
@[fun_prop]
theorem measurable_sampleVar {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) :
    Measurable (sampleVar X) :=
  (Finset.measurable_sum Finset.univ fun i _ =>
    ((hm i).sub (measurable_sampleMean hm)).pow_const 2).const_mul ((n : ℝ) - 1)⁻¹

/-- PSE Result (6.14 standard error of the sample mean).
Measurability of `sampleStdDev X` when each `X i` is measurable. -/
@[fun_prop]
theorem measurable_sampleStdDev {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) :
    Measurable (sampleStdDev X) :=
  (measurable_sampleVar hm).sqrt

/-- PSE Result (6.13 unbiased variance estimator with known mean).
If `0 < n` and `X_1, ..., X_n` are identically distributed in `L²(P)` (without needing
independence), then `σ̃² = n⁻¹ * ∑ (X_i - μ)²` is unbiased for `Var[X i; P]`. -/
theorem result_6_13_unbiased_variance_estimator_known {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hL2 : MemLp (X i) 2 P) :
    (∫ ω, knownMeanSampleVar X (∫ ω', X i ω' ∂P) ω ∂P) = Var[X i; P] := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set μ : ℝ := ∫ ω', X i ω' ∂P
  have hY_int : ∀ j : Fin n, Integrable (fun ω => (X j ω - μ) ^ 2) P := by
    intro j
    have hj_L2 : MemLp (X j) 2 P := (hid i j).memLp_snd hL2
    exact (hj_L2.sub (memLp_const μ)).integrable_sq
  have hY_mean : ∀ j : Fin n, (∫ ω, (X j ω - μ) ^ 2 ∂P) = Var[X i; P] := by
    intro j
    have hj_L2 : MemLp (X j) 2 P := (hid i j).memLp_snd hL2
    have hμj : μ = ∫ ω', X j ω' ∂P := ((hid j i).integral_eq).symm
    rw [hμj, ← variance_eq_integral hj_L2.aemeasurable, (hid j i).variance_eq]
  unfold knownMeanSampleVar
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hY_int j)]
  simp [hY_mean, hn0]

/-- PSE Result (6.13 decomposition of the sample variance).
Deterministic bilinear centering identity: for `0 < n`, `x y : Fin n → ℝ`, and `mx my : ℝ`,
`n⁻¹ * ∑ (x_i - x̄)(y_i - ȳ) = n⁻¹ * ∑ (x_i - mx)(y_i - my) - (x̄ - mx)(ȳ - my)`. -/
theorem sampleCovariance_eq_sub {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) (mx my : ℝ) :
    (n : ℝ)⁻¹ * (∑ i : Fin n,
        (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) * (y i - (n : ℝ)⁻¹ * ∑ j : Fin n, y j)) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (x i - mx) * (y i - my)) -
        ((n : ℝ)⁻¹ * (∑ i : Fin n, x i) - mx) * ((n : ℝ)⁻¹ * (∑ i : Fin n, y i) - my) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set xb : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, x j
  set yb : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, y j
  set dx : ℝ := xb - mx
  set dy : ℝ := yb - my
  have hx_sum : ∑ i : Fin n, (x i - mx) = (n : ℝ) * dx := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [dx, xb]
    field_simp [hn0]
  have hy_sum : ∑ i : Fin n, (y i - my) = (n : ℝ) * dy := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [dy, yb]
    field_simp [hn0]
  have hpt : ∀ i : Fin n, (x i - xb) * (y i - yb) =
      (x i - mx) * (y i - my) - dy * (x i - mx) - dx * (y i - my) + dx * dy := by
    intro i
    dsimp [dx, dy]
    ring
  have hsum :
      ∑ i : Fin n, (x i - xb) * (y i - yb) =
        (∑ i : Fin n, (x i - mx) * (y i - my)) - (n : ℝ) * (dx * dy) := by
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hx_sum, hy_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  dsimp [dx, dy]
  field_simp [hn0]

/-- PSE Result (6.13 decomposition of the sample variance).
Equation `(6.1)`: for `0 < n`, `x : Fin n → ℝ`, and `m : ℝ`,
`n⁻¹ * ∑ (x_i - x̄)² = n⁻¹ * ∑ (x_i - m)² - (x̄ - m)²`. -/
theorem result_6_13_decomposition_sample_variance {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (m : ℝ) :
    (n : ℝ)⁻¹ * (∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (x i - m) ^ 2) - ((n : ℝ)⁻¹ * (∑ i : Fin n, x i) - m) ^ 2 := by
  simpa [sq] using sampleCovariance_eq_sub hn x x m m

/-- PSE Result (6.13 decomposition of the sample variance).
Random-variable form of `(6.1)`: `pluginSampleVar X ω = knownMeanSampleVar X m ω - (sampleMean X ω - m)²`. -/
theorem pluginSampleVar_eq_sub {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (m : ℝ) (ω : Ω) :
    pluginSampleVar X ω = knownMeanSampleVar X m ω - (sampleMean X ω - m) ^ 2 :=
  result_6_13_decomposition_sample_variance hn (fun i => X i ω) m

/-- PSE Theorem 6.8.
Expectation of the plug-in sample variance under i.i.d. `L²(P)` sampling (`0 < n`):
`𝔼[σ̂²] = (1 - 1 / n) * Var[X i; P]`. -/
theorem theorem_6_8 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) :
    (∫ ω, pluginSampleVar X ω ∂P) = (1 - 1 / (n : ℝ)) * Var[X i; P] := by
  set μ : ℝ := ∫ ω', X i ω' ∂P
  have hdecomp : pluginSampleVar X =
      fun ω => knownMeanSampleVar X μ ω - (sampleMean X ω - μ) ^ 2 := by
    ext ω
    exact pluginSampleVar_eq_sub hn X μ ω
  have h1_int : Integrable (knownMeanSampleVar X μ) P := by
    refine (integrable_finsetSum Finset.univ fun j _ => ?_).const_mul (n : ℝ)⁻¹
    exact (((hid i j).memLp_snd hL2).sub (memLp_const μ)).integrable_sq
  have h2_int : Integrable (fun ω => (sampleMean X ω - μ) ^ 2) P :=
    ((memLp_sampleMean fun j => (hid i j).memLp_snd hL2).sub (memLp_const μ)).integrable_sq
  rw [hdecomp, integral_sub h1_int h2_int,
    result_6_13_unbiased_variance_estimator_known P hn hid i hL2,
    result_6_11_mean_squared_error_sample_mean P hn hind hid i hL2]
  ring

/-- PSE Theorem 6.9.
Unbiasedness of the bias-corrected sample variance `s²` under i.i.d. `L²(P)` sampling with `2 ≤ n`:
`𝔼[s²] = Var[X i; P]`. -/
theorem theorem_6_9 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) :
    (∫ ω, sampleVar X ω ∂P) = Var[X i; P] := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrel : sampleVar X = fun ω => ((n : ℝ) / ((n : ℝ) - 1)) * pluginSampleVar X ω := by
    ext ω
    unfold sampleVar pluginSampleVar
    field_simp [hn0, hn1]
  rw [hrel, integral_const_mul, theorem_6_8 P hn_pos hind hid i hL2]
  field_simp [hn0, hn1]

/-- PSE Result (6.14 standard error of the sample mean).
For `2 ≤ n` and i.i.d. `L²(P)` observations, `s² / n` is an unbiased estimator of `Var[X̄_n; P]`:
`𝔼[s² / n] = Var[sampleMean X; P]`. -/
theorem result_6_14_standard_error_sample_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) :
    (∀ ω, Real.sqrt (sampleVar X ω / (n : ℝ)) =
      Real.sqrt (sampleVar X ω) / Real.sqrt (n : ℝ)) ∧
    (∫ ω, sampleVar X ω / (n : ℝ) ∂P) = Var[sampleMean X; P] := by
  refine ⟨fun ω => Real.sqrt_div (sampleVar_nonneg X ω) _, ?_⟩
  have hn_pos : 0 < n := by omega
  simp_rw [div_eq_inv_mul]
  rw [integral_const_mul, theorem_6_9 P hn hind hid i hL2,
    theorem_6_3 P hn_pos hind hid i hL2, div_eq_inv_mul]

/-- PSE Result (6.14 bias of the standard error).
Integrability of `√V̂` whenever `0 ≤ᵐ[P] V̂` and `Integrable V̂ P` on a finite measure space, via
`√u ≤ (1 + u) / 2`. -/
theorem integrable_sqrt_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V_hat : Ω → ℝ} (hnn : 0 ≤ᵐ[P] V_hat) (hint : Integrable V_hat P) :
    Integrable (fun ω => Real.sqrt (V_hat ω)) P := by
  have hdom : Integrable (fun ω => (1 + |V_hat ω|) / 2) P :=
    ((integrable_const (1 : ℝ)).add hint.abs).div_const 2
  refine hdom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable) ?_
  filter_upwards [hnn] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hω]
  have hsq : 0 ≤ (Real.sqrt (V_hat ω) - 1) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt (V_hat ω) - 1) ^ 2 = V_hat ω - 2 * Real.sqrt (V_hat ω) + 1 := by
    nlinarith [Real.sq_sqrt hω]
  linarith

/-- PSE Result (6.14 bias of the standard error).
If `V̂ ≥ 0` a.e. is an integrable unbiased estimator of `V` (`𝔼[V̂] = V`), then its square root
`√V̂` is biased downwards (`𝔼[√V̂] ≤ √V`), with strict inequality `𝔼[√V̂] < √V` if and only if
`V̂` is not `P`-almost-everywhere equal to `V`. -/
theorem result_6_14_bias_standard_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {V_hat : Ω → ℝ} {V : ℝ}
    (hnn : 0 ≤ᵐ[P] V_hat) (hint : Integrable V_hat P)
    (hunb : (∫ ω, V_hat ω ∂P) = V) :
    (∫ ω, Real.sqrt (V_hat ω) ∂P) ≤ Real.sqrt V ∧
      ((∫ ω, Real.sqrt (V_hat ω) ∂P) < Real.sqrt V ↔ ¬ (V_hat =ᵐ[P] fun _ => V)) := by
  have hV_nn : 0 ≤ V := by
    rw [← hunb]
    exact integral_nonneg_of_ae hnn
  have hsqrt_int : Integrable (fun ω => Real.sqrt (V_hat ω)) P :=
    integrable_sqrt_of_nonneg hnn hint
  rcases eq_or_lt_of_le hV_nn with rfl | hV_pos
  · have hzero : V_hat =ᵐ[P] fun _ => (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hunb
    have hsqrt_zero : (∫ ω, Real.sqrt (V_hat ω) ∂P) = 0 := by
      have hae : (fun ω => Real.sqrt (V_hat ω)) =ᵐ[P] fun _ => (0 : ℝ) :=
        hzero.mono fun ω hω => by simp [hω]
      rw [integral_congr_ae hae, integral_zero]
    rw [hsqrt_zero, Real.sqrt_zero]
    exact ⟨le_rfl, ⟨fun hlt => False.elim (lt_irrefl 0 hlt), fun hnot => False.elim (hnot hzero)⟩⟩
  · have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
    have hsq_diff_int : Integrable (fun ω => (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2) P := by
      have hae_eq : (fun ω => (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2) =ᵐ[P]
          fun ω => V_hat ω - 2 * Real.sqrt V * Real.sqrt (V_hat ω) + V := by
        filter_upwards [hnn] with ω hω
        nlinarith [Real.sq_sqrt hω, Real.sq_sqrt hV_pos.le]
      exact ((hint.sub (hsqrt_int.const_mul (2 * Real.sqrt V))).add (integrable_const V)).congr
        hae_eq.symm
    have hident :
        Real.sqrt V - (∫ ω, Real.sqrt (V_hat ω) ∂P) =
          (∫ ω, (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2 ∂P) / (2 * Real.sqrt V) := by
      have hae_eq : (fun ω => (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2) =ᵐ[P]
          fun ω => V_hat ω - 2 * Real.sqrt V * Real.sqrt (V_hat ω) + V := by
        filter_upwards [hnn] with ω hω
        nlinarith [Real.sq_sqrt hω, Real.sq_sqrt hV_pos.le]
      rw [integral_congr_ae hae_eq]
      have hsub_int : Integrable (fun ω => V_hat ω - 2 * Real.sqrt V * Real.sqrt (V_hat ω)) P :=
        hint.sub (hsqrt_int.const_mul (2 * Real.sqrt V))
      rw [integral_add hsub_int (integrable_const V),
        integral_sub hint (hsqrt_int.const_mul (2 * Real.sqrt V)),
        integral_const_mul, hunb, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_pos.le
      field_simp [hsV_pos.ne']
      nlinarith [hsqV]
    have hRHS_nn : 0 ≤ (∫ ω, (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2 ∂P) / (2 * Real.sqrt V) :=
      div_nonneg (integral_nonneg fun ω => sq_nonneg _) (by positivity)
    refine ⟨by linarith, ?_⟩
    have hlt_iff :
        (∫ ω, Real.sqrt (V_hat ω) ∂P) < Real.sqrt V ↔
          (∫ ω, (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2 ∂P) ≠ 0 := by
      constructor
      · intro hlt h0
        rw [h0, zero_div] at hident
        linarith
      · intro hne
        have hpos : 0 < ∫ ω, (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2 ∂P :=
          lt_of_le_of_ne (integral_nonneg fun ω => sq_nonneg _) hne.symm
        have hdiv_pos :
            0 < (∫ ω, (Real.sqrt (V_hat ω) - Real.sqrt V) ^ 2 ∂P) / (2 * Real.sqrt V) :=
          div_pos hpos (by positivity)
        linarith
    rw [hlt_iff, ne_eq,
      integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun ω => sq_nonneg _) hsq_diff_int]
    refine not_congr ⟨fun hae => ?_, fun hae => ?_⟩
    · filter_upwards [hae, hnn] with ω hω hω_nn
      dsimp only [Pi.zero_apply] at hω
      have hsub : Real.sqrt (V_hat ω) - Real.sqrt V = 0 := sq_eq_zero_iff.mp hω
      have hsq_eq : Real.sqrt (V_hat ω) = Real.sqrt V := sub_eq_zero.mp hsub
      rw [← Real.sq_sqrt hω_nn, hsq_eq, Real.sq_sqrt hV_pos.le]
    · filter_upwards [hae] with ω hω
      simp [hω]

/-! ### Section 6.15: Multivariate Sample Means and Sample Covariance Matrices -/

/-- PSE Result (6.15 properties of multivariate sample means).
Multivariate sample mean `X̄_n = n⁻¹ • ∑_{i=1}^n X_i` on `Fin m → ℝ` (Definition 6.15). -/
def vecSampleMean {Ω : Type*} {n m : ℕ} (X : Fin n → Ω → (Fin m → ℝ)) (ω : Ω) : Fin m → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω

/-- PSE Result (6.15 properties of multivariate sample means).
Entrywise `m × m` covariance matrix `Σ_{a b} = cov[Y_a, Y_b; P]` of `Y : Ω → (Fin m → ℝ)`. -/
def vecCovMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : Ω → (Fin m → ℝ)) (P : Measure Ω) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => cov[fun ω => Y ω a, fun ω => Y ω b; P]

/-- PSE Result (6.15 properties of multivariate sample means).
Entrywise `m × m` mean-squared-error matrix `𝔼[(Y - μ)(Y - μ)']` of `Y : Ω → (Fin m → ℝ)`. -/
def vecMSEMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : Ω → (Fin m → ℝ)) (μ : Fin m → ℝ) (P : Measure Ω) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => ∫ ω, (Y ω a - μ a) * (Y ω b - μ b) ∂P

/-- PSE Result (6.15 properties of multivariate sample means).
Entrywise expectation `𝔼[M]` of a random `m × m` real matrix `M : Ω → Matrix (Fin m) (Fin m) ℝ`. -/
def matrixExpectation {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : Ω → Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => ∫ ω, M ω a b ∂P

/-- PSE Result (6.15 properties of multivariate sample means).
Analog plug-in sample covariance matrix `Σ̃ = n⁻¹ * ∑ (X_i - X̄_n)(X_i - X̄_n)'`. -/
def vecPluginSampleCov {Ω : Type*} {n m : ℕ}
    (X : Fin n → Ω → (Fin m → ℝ)) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω a - vecSampleMean X ω a) * (X i ω b - vecSampleMean X ω b)

/-- PSE Result (6.15 properties of multivariate sample means).
Bias-corrected sample covariance matrix `Σ̂ = (n - 1)⁻¹ * ∑ (X_i - X̄_n)(X_i - X̄_n)'`. -/
def vecSampleCov {Ω : Type*} {n m : ℕ}
    (X : Fin n → Ω → (Fin m → ℝ)) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n,
      (X i ω a - vecSampleMean X ω a) * (X i ω b - vecSampleMean X ω b)

private lemma vecSampleMean_apply {Ω : Type*} {n m : ℕ}
    (X : Fin n → Ω → (Fin m → ℝ)) (ω : Ω) (a : Fin m) :
    vecSampleMean X ω a = sampleMean (fun i ω' => X i ω' a) ω := by
  simp [vecSampleMean, sampleMean]

private lemma vecCovMatrix_isHermitian {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : Ω → (Fin m → ℝ)) (P : Measure Ω) :
    (vecCovMatrix Y P).IsHermitian := by
  ext a b
  simp [vecCovMatrix, covariance_comm]

private lemma quadForm_vecCovMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} {Y : Ω → (Fin m → ℝ)} (hY : MemLp Y 2 P)
    (v : Fin m → ℝ) :
    star v ⬝ᵥ (vecCovMatrix Y P *ᵥ v) = Var[fun ω => v ⬝ᵥ Y ω; P] := by
  have hYa : ∀ a : Fin m, MemLp (fun ω => Y ω a) 2 P := hY.eval
  have hvY : ∀ a : Fin m, MemLp (fun ω => v a * Y ω a) 2 P := fun a => (hYa a).const_mul (v a)
  have hdot : (fun ω => v ⬝ᵥ Y ω) = fun ω => ∑ a : Fin m, v a * Y ω a := by
    ext ω; simp [dotProduct]
  rw [hdot, ← covariance_self ((memLp_finsetSum Finset.univ fun a _ => hvY a).aemeasurable),
    covariance_fun_sum_fun_sum hvY hvY]
  simp only [star_trivial, dotProduct, mulVec, vecCovMatrix, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- PSE Result (6.15 properties of multivariate sample means).
Items 1-2: if `0 < n`, `X_1, ..., X_n : Ω → (Fin m → ℝ)` are integrable with common mean `μ`,
then `𝔼[X̄_n] = μ` and for any deterministic `A : Matrix (Fin q) (Fin m) ℝ` and `c : Fin q → ℝ`,
`𝔼[A *ᵥ X̄_n + c] = A *ᵥ μ + c`. -/
theorem result_6_15_part1_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n m q : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → (Fin m → ℝ)} {μ : Fin m → ℝ}
    (hint : ∀ i : Fin n, Integrable (X i) P)
    (hmean : ∀ i : Fin n, (∫ ω, X i ω ∂P) = μ)
    (A : Matrix (Fin q) (Fin m) ℝ) (c : Fin q → ℝ) :
    (∫ ω, vecSampleMean X ω ∂P) = μ ∧
      (∫ ω, (A *ᵥ vecSampleMean X ω + c) ∂P) = A *ᵥ μ + c := by
  have hcoord_int : ∀ (a : Fin m) (i : Fin n), Integrable (fun ω => X i ω a) P :=
    fun a i => (hint i).eval a
  have hmean_int : Integrable (vecSampleMean X) P :=
    Integrable.of_eval fun a => by
      simpa [vecSampleMean_apply] using integrable_sampleMean (hcoord_int a)
  have h1 : (∫ ω, vecSampleMean X ω ∂P) = μ := by
    ext a
    rw [eval_integral (fun b => hmean_int.eval b) a]
    simp_rw [vecSampleMean_apply]
    refine theorem_6_1 P hn (hcoord_int a) (fun i => ?_)
    rw [← eval_integral (fun b => (hint i).eval b) a, hmean i]
  refine ⟨h1, ?_⟩
  let L : (Fin m → ℝ) →L[ℝ] (Fin q → ℝ) := Matrix.mulVecLin A |>.toContinuousLinearMap
  change (∫ ω, (L (vecSampleMean X ω) + c) ∂P) = A *ᵥ μ + c
  rw [integral_add (L.integrable_comp hmean_int) (integrable_const c),
    L.integral_comp_comm hmean_int, h1, integral_const, probReal_univ, one_smul]
  rfl

/-- PSE Result (6.15 properties of multivariate sample means).
Items 3-4: under i.i.d. `L²(P)` sampling (`0 < n`), both the covariance matrix and MSE matrix of
`X̄_n` equal `n⁻¹ • Σ`, where `Σ = vecCovMatrix (X i) P`. -/
theorem result_6_15_part3_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n m : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → (Fin m → ℝ)} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) :
    vecCovMatrix (vecSampleMean X) P = (n : ℝ)⁻¹ • vecCovMatrix (X i) P ∧
      vecMSEMatrix (vecSampleMean X) (∫ ω, X i ω ∂P) P = (n : ℝ)⁻¹ • vecCovMatrix (X i) P := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hj_L2 : ∀ j : Fin n, MemLp (X j) 2 P := fun j => (hid i j).memLp_snd hL2
  have hcoord_L2 : ∀ (j : Fin n) (a : Fin m), MemLp (fun ω => X j ω a) 2 P :=
    fun j a => (hj_L2 j).eval a
  have hcov : vecCovMatrix (vecSampleMean X) P = (n : ℝ)⁻¹ • vecCovMatrix (X i) P := by
    ext a b
    simp only [vecCovMatrix, of_apply, Matrix.smul_apply, smul_eq_mul, vecSampleMean_apply,
      sampleMean]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum (fun j => hcoord_L2 j a) (fun k => hcoord_L2 k b)]
    have hdiag : ∀ j : Fin n,
        ∑ k : Fin n, cov[fun ω => X j ω a, fun ω => X k ω b; P] =
          cov[fun ω => X i ω a, fun ω => X i ω b; P] := by
      intro j
      rw [Finset.sum_eq_single j]
      · have hpair_id : IdentDistrib (fun ω => (X j ω a, X j ω b))
            (fun ω => (X i ω a, X i ω b)) P P :=
          (hid j i).comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
        have hcov_eq :
            cov[Prod.fst ∘ fun ω => (X j ω a, X j ω b),
              Prod.snd ∘ fun ω => (X j ω a, X j ω b); P] =
            cov[Prod.fst ∘ fun ω => (X i ω a, X i ω b),
              Prod.snd ∘ fun ω => (X i ω a, X i ω b); P] := by
          rw [← covariance_map measurable_fst.aestronglyMeasurable
              measurable_snd.aestronglyMeasurable hpair_id.aemeasurable_fst,
            ← covariance_map measurable_fst.aestronglyMeasurable
              measurable_snd.aestronglyMeasurable hpair_id.aemeasurable_snd,
            hpair_id.map_eq]
        exact hcov_eq
      · intro k _ hkj
        have hind_jk : IndepFun (fun ω => X j ω a) (fun ω => X k ω b) P :=
          (hind.indepFun hkj.symm).comp (measurable_pi_apply a) (measurable_pi_apply b)
        exact hind_jk.covariance_eq_zero (hcoord_L2 j a) (hcoord_L2 k b)
      · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
    simp_rw [hdiag]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  refine ⟨hcov, ?_⟩
  have hmean_eq : (∫ ω, vecSampleMean X ω ∂P) = ∫ ω, X i ω ∂P :=
    (result_6_15_part1_2 P hn (fun j => (hj_L2 j).integrable one_le_two)
      (fun j => (hid j i).integral_eq) (0 : Matrix (Fin 0) (Fin m) ℝ) 0).1
  rw [← hcov, ← hmean_eq]
  ext a b
  have hmean_int : ∀ c : Fin m, Integrable (fun ω => vecSampleMean X ω c) P :=
    fun c => by
      simpa [vecSampleMean_apply] using
        integrable_sampleMean (fun j => (hcoord_L2 j c).integrable one_le_two)
  simp only [vecMSEMatrix, vecCovMatrix, of_apply, covariance, eval_integral hmean_int]

/-- PSE Result (6.15 properties of multivariate sample means).
Item 5 (Vector Loewner UMVUE): if `0 < n` and `T : (Fin n → (Fin m → ℝ)) → (Fin m → ℝ)` is
measurable and unbiased across all square-integrable laws `Q` on `Fin m → ℝ`, then for every
square-integrable probability law `P` on `Fin m → ℝ` with `MemLp T 2 (P^⊗n)`,
`vecCovMatrix T (P^⊗n) - (n : ℝ)⁻¹ • vecCovMatrix id P` is positive semidefinite in Loewner order. -/
theorem result_6_15_part5 {n m : ℕ} (P : Measure (Fin m → ℝ)) [IsProbabilityMeasure P]
    (hn : 0 < n) (hP : MemLp id 2 P)
    {T : (Fin n → (Fin m → ℝ)) → (Fin m → ℝ)} (hT_meas : Measurable T)
    (hT_unbiased : ∀ (Q : Measure (Fin m → ℝ)) [IsProbabilityMeasure Q], MemLp id 2 Q →
      Integrable T (Measure.pi fun _ : Fin n => Q) ∧
        (∫ x, T x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q)
    (hT_L2 : MemLp T 2 (Measure.pi fun _ : Fin n => P)) :
    (vecCovMatrix T (Measure.pi fun _ : Fin n => P) -
      (n : ℝ)⁻¹ • vecCovMatrix id P).PosSemidef := by
  let P_n := Measure.pi fun _ : Fin n => P
  have hG_herm : ((n : ℝ)⁻¹ • vecCovMatrix id P).IsHermitian := by
    ext a b
    simp [vecCovMatrix, covariance_comm]
  have hSig_herm : (vecCovMatrix T P_n).IsHermitian := vecCovMatrix_isHermitian T P_n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hSig_herm.sub hG_herm, fun v => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  have hLHS :
      star v ⬝ᵥ (((n : ℝ)⁻¹ • vecCovMatrix id P) *ᵥ v) =
        Var[fun u : Fin m → ℝ => v ⬝ᵥ u; P] / (n : ℝ) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      quadForm_vecCovMatrix P hP v, div_eq_inv_mul]
    rfl
  have hRHS : star v ⬝ᵥ (vecCovMatrix T P_n *ᵥ v) = Var[fun x => v ⬝ᵥ T x; P_n] :=
    quadForm_vecCovMatrix P_n hT_L2 v
  rw [hLHS, hRHS]
  let Lv : (Fin m → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => v ⬝ᵥ u
        map_add' := fun u₁ u₂ => dotProduct_add v u₁ u₂
        map_smul' := fun r u => by simp [dotProduct_smul] }
  have hLv_meas : Measurable (fun u : Fin m → ℝ => v ⬝ᵥ u) := Lv.continuous.measurable
  have hLv_P : MemLp (fun u : Fin m → ℝ => v ⬝ᵥ u) 2 P := by
    have : (fun u : Fin m → ℝ => v ⬝ᵥ u) = fun u => ∑ a : Fin m, v a * u a := by
      ext u; simp [dotProduct]
    rw [this]
    exact memLp_finsetSum Finset.univ fun a _ => (hP.eval a).const_mul (v a)
  have hLv_T : MemLp (fun x => v ⬝ᵥ T x) 2 P_n := by
    have : (fun x => v ⬝ᵥ T x) = fun x => ∑ a : Fin m, v a * T x a := by
      ext x; simp [dotProduct]
    rw [this]
    exact memLp_finsetSum Finset.univ fun a _ => (hT_L2.eval a).const_mul (v a)
  refine umvue_scalar_projection_var_le P hn hLv_meas hLv_P (hLv_meas.comp hT_meas) hLv_T ?_
  intro Q _ hQ_le
  have hQ_L2 : MemLp id 2 Q := hP.of_measure_le_smul (by norm_num) hQ_le
  obtain ⟨hTQ_int, hTQ_eq⟩ := hT_unbiased Q hQ_L2
  have hQ_int : Integrable (fun u : Fin m → ℝ => u) Q := hQ_L2.integrable one_le_two
  change (∫ x, Lv (T x) ∂Measure.pi fun _ : Fin n => Q) = ∫ u, Lv u ∂Q
  rw [Lv.integral_comp_comm hTQ_int, hTQ_eq]
  exact (Lv.integral_comp_comm hQ_int).symm

/-- PSE Result (6.15 properties of multivariate sample means).
Items 6-8: under i.i.d. `L²(P)` sampling, the plug-in covariance estimator `Σ̃` has expectation
`(1 - 1 / n) • Σ` (`0 < n`), and for `2 ≤ n` the bias-corrected estimator `Σ̂` is unbiased for `Σ`
(`matrixExpectation (vecSampleCov X) P = vecCovMatrix (X i) P`). -/
theorem result_6_15_part6_7_8 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n m : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → (Fin m → ℝ)} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) :
    matrixExpectation (vecPluginSampleCov X) P = (1 - 1 / (n : ℝ)) • vecCovMatrix (X i) P ∧
      matrixExpectation (vecSampleCov X) P = vecCovMatrix (X i) P := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hj_L2 : ∀ j : Fin n, MemLp (X j) 2 P := fun j => (hid i j).memLp_snd hL2
  have hcoord_L2 : ∀ (j : Fin n) (a : Fin m), MemLp (fun ω => X j ω a) 2 P :=
    fun j a => (hj_L2 j).eval a
  obtain ⟨_, hmse⟩ := result_6_15_part3_4 P hn_pos hind hid i hL2
  have hplugin :
      matrixExpectation (vecPluginSampleCov X) P = (1 - 1 / (n : ℝ)) • vecCovMatrix (X i) P := by
    ext a b
    simp only [matrixExpectation, vecPluginSampleCov, of_apply, Matrix.smul_apply, smul_eq_mul,
      vecSampleMean_apply, sampleMean]
    set μa : ℝ := ∫ ω, X i ω a ∂P
    set μb : ℝ := ∫ ω, X i ω b ∂P
    have hpt : ∀ ω : Ω,
        (n : ℝ)⁻¹ * (∑ j : Fin n,
          (X j ω a - (n : ℝ)⁻¹ * ∑ k : Fin n, X k ω a) *
          (X j ω b - (n : ℝ)⁻¹ * ∑ k : Fin n, X k ω b)) =
        (n : ℝ)⁻¹ * (∑ j : Fin n, (X j ω a - μa) * (X j ω b - μb)) -
          (vecSampleMean X ω a - μa) * (vecSampleMean X ω b - μb) := by
      intro ω
      simpa [vecSampleMean_apply, sampleMean] using
        sampleCovariance_eq_sub hn_pos (fun j => X j ω a) (fun j => X j ω b) μa μb
    simp_rw [hpt]
    have hterm1_int : ∀ j : Fin n,
        Integrable (fun ω => (X j ω a - μa) * (X j ω b - μb)) P :=
      fun j => ((hcoord_L2 j a).sub (memLp_const μa)).integrable_mul
        ((hcoord_L2 j b).sub (memLp_const μb))
    have hsum1_int :
        Integrable (fun ω => (n : ℝ)⁻¹ * ∑ j : Fin n, (X j ω a - μa) * (X j ω b - μb)) P :=
      (integrable_finsetSum Finset.univ fun j _ => hterm1_int j).const_mul (n : ℝ)⁻¹
    have hmean_a_L2 : MemLp (fun ω => vecSampleMean X ω a) 2 P := by
      simpa [vecSampleMean_apply] using memLp_sampleMean (fun j => hcoord_L2 j a)
    have hmean_b_L2 : MemLp (fun ω => vecSampleMean X ω b) 2 P := by
      simpa [vecSampleMean_apply] using memLp_sampleMean (fun j => hcoord_L2 j b)
    have hterm2_int :
        Integrable (fun ω => (vecSampleMean X ω a - μa) * (vecSampleMean X ω b - μb)) P :=
      (hmean_a_L2.sub (memLp_const μa)).integrable_mul (hmean_b_L2.sub (memLp_const μb))
    rw [integral_sub hsum1_int hterm2_int, integral_const_mul,
      integral_finsetSum Finset.univ (fun j _ => hterm1_int j)]
    have hterm1_val : ∀ j : Fin n,
        (∫ ω, (X j ω a - μa) * (X j ω b - μb) ∂P) = vecCovMatrix (X i) P a b := by
      intro j
      have hμja : μa = ∫ ω, X j ω a ∂P := by
        have hid_a : IdentDistrib (fun ω => X j ω a) (fun ω => X i ω a) P P :=
          (hid j i).comp (measurable_pi_apply a)
        exact hid_a.integral_eq.symm
      have hμjb : μb = ∫ ω, X j ω b ∂P := by
        have hid_b : IdentDistrib (fun ω => X j ω b) (fun ω => X i ω b) P P :=
          (hid j i).comp (measurable_pi_apply b)
        exact hid_b.integral_eq.symm
      have hpair_id : IdentDistrib (fun ω => (X j ω a, X j ω b))
          (fun ω => (X i ω a, X i ω b)) P P :=
        (hid j i).comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
      have hcov_eq :
          cov[Prod.fst ∘ fun ω => (X j ω a, X j ω b),
            Prod.snd ∘ fun ω => (X j ω a, X j ω b); P] =
          cov[Prod.fst ∘ fun ω => (X i ω a, X i ω b),
            Prod.snd ∘ fun ω => (X i ω a, X i ω b); P] := by
        rw [← covariance_map measurable_fst.aestronglyMeasurable
            measurable_snd.aestronglyMeasurable hpair_id.aemeasurable_fst,
          ← covariance_map measurable_fst.aestronglyMeasurable
            measurable_snd.aestronglyMeasurable hpair_id.aemeasurable_snd,
          hpair_id.map_eq]
      rw [hμja, hμjb]
      exact hcov_eq
    simp_rw [hterm1_val]
    have hmse_ab :
        (∫ ω, (vecSampleMean X ω a - μa) * (vecSampleMean X ω b - μb) ∂P) =
          (n : ℝ)⁻¹ * vecCovMatrix (X i) P a b := by
      have hab := congrArg (fun M => M a b) hmse
      have hμ_eval_a : (∫ ω, X i ω ∂P) a = μa := eval_integral (fun c => (hL2.integrable one_le_two).eval c) a
      have hμ_eval_b : (∫ ω, X i ω ∂P) b = μb := eval_integral (fun c => (hL2.integrable one_le_two).eval c) b
      simpa [vecMSEMatrix, Matrix.smul_apply, smul_eq_mul, hμ_eval_a, hμ_eval_b] using hab
    rw [hmse_ab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  refine ⟨hplugin, ?_⟩
  ext a b
  have hrel : (fun ω => vecSampleCov X ω a b) =
      fun ω => ((n : ℝ) / ((n : ℝ) - 1)) * vecPluginSampleCov X ω a b := by
    ext ω
    simp only [vecSampleCov, vecPluginSampleCov, of_apply]
    field_simp [hn0, hn1]
  have hplug_ab := congrArg (fun M => M a b) hplugin
  simp only [matrixExpectation, of_apply, Matrix.smul_apply, smul_eq_mul] at hplug_ab ⊢
  rw [hrel, integral_const_mul, hplug_ab]
  field_simp [hn0, hn1]

/-- PSE Result (6.15 properties of multivariate sample means).
Combined properties (1)-(8) of the multivariate sample mean and sample covariance matrices. -/
theorem result_6_15_properties_multivariate_sample {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n m q : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → (Fin m → ℝ)} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P)
    (A : Matrix (Fin q) (Fin m) ℝ) (c : Fin q → ℝ) :
    (∫ ω, vecSampleMean X ω ∂P) = (∫ ω, X i ω ∂P) ∧
      (∫ ω, (A *ᵥ vecSampleMean X ω + c) ∂P) = A *ᵥ (∫ ω, X i ω ∂P) + c ∧
      vecCovMatrix (vecSampleMean X) P = (n : ℝ)⁻¹ • vecCovMatrix (X i) P ∧
      vecMSEMatrix (vecSampleMean X) (∫ ω, X i ω ∂P) P = (n : ℝ)⁻¹ • vecCovMatrix (X i) P ∧
      matrixExpectation (vecPluginSampleCov X) P = (1 - 1 / (n : ℝ)) • vecCovMatrix (X i) P ∧
      matrixExpectation (vecSampleCov X) P = vecCovMatrix (X i) P := by
  have hn_pos : 0 < n := by omega
  have hj_int : ∀ j : Fin n, Integrable (X j) P :=
    fun j => ((hid i j).memLp_snd hL2).integrable one_le_two
  obtain ⟨h1, h2⟩ := result_6_15_part1_2 P hn_pos hj_int (fun j => (hid j i).integral_eq) A c
  obtain ⟨h3, h4⟩ := result_6_15_part3_4 P hn_pos hind hid i hL2
  obtain ⟨h67, h8⟩ := result_6_15_part6_7_8 P hn hind hid i hL2
  exact ⟨h1, h2, h3, h4, h67, h8⟩

/-- PSE Theorem 6.8.
Pairwise-uncorrelated version: for `0 < n` and pairwise uncorrelated `L²(P)`
observations with common mean `μ` and common variance `σ2`, `𝔼[σ̂²] = (1 - 1 / n) * σ2`. -/
theorem theorem_6_8_uncorrelated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {μ σ2 : ℝ}
    (hcov : Pairwise fun i j => cov[X i, X j; P] = 0)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hmean : ∀ i : Fin n, (∫ ω, X i ω ∂P) = μ)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2) :
    (∫ ω, pluginSampleVar X ω ∂P) = (1 - 1 / (n : ℝ)) * σ2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdecomp : pluginSampleVar X =
      fun ω => knownMeanSampleVar X μ ω - (sampleMean X ω - μ) ^ 2 := by
    ext ω
    exact pluginSampleVar_eq_sub hn X μ ω
  have hY_int : ∀ j : Fin n, Integrable (fun ω => (X j ω - μ) ^ 2) P :=
    fun j => ((hL2 j).sub (memLp_const μ)).integrable_sq
  have h1_int : Integrable (knownMeanSampleVar X μ) P :=
    (integrable_finsetSum Finset.univ fun j _ => hY_int j).const_mul (n : ℝ)⁻¹
  have h2_int : Integrable (fun ω => (sampleMean X ω - μ) ^ 2) P :=
    ((memLp_sampleMean hL2).sub (memLp_const μ)).integrable_sq
  have hk : (∫ ω, knownMeanSampleVar X μ ω ∂P) = σ2 := by
    have hj : ∀ j : Fin n, (∫ ω, (X j ω - μ) ^ 2 ∂P) = σ2 := by
      intro j
      rw [← hmean j, ← variance_eq_integral (hL2 j).aemeasurable, hvar j]
    unfold knownMeanSampleVar
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hY_int j)]
    simp [hj, hn0]
  rw [hdecomp, integral_sub h1_int h2_int, hk,
    result_6_11_mean_squared_error_sample_mean_uncorrelated P hn hcov hL2 hmean hvar]
  ring

/-- PSE Theorem 6.9.
Pairwise-uncorrelated version: for `2 ≤ n` and pairwise uncorrelated `L²(P)`
observations with common mean `μ` and common variance `σ2`, `𝔼[s²] = σ2`. -/
theorem theorem_6_9_uncorrelated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ σ2 : ℝ}
    (hcov : Pairwise fun i j => cov[X i, X j; P] = 0)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hmean : ∀ i : Fin n, (∫ ω, X i ω ∂P) = μ)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2) :
    (∫ ω, sampleVar X ω ∂P) = σ2 := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrel : sampleVar X = fun ω => ((n : ℝ) / ((n : ℝ) - 1)) * pluginSampleVar X ω := by
    ext ω
    unfold sampleVar pluginSampleVar
    field_simp [hn0, hn1]
  rw [hrel, integral_const_mul, theorem_6_8_uncorrelated P hn_pos hcov hL2 hmean hvar]
  field_simp [hn0, hn1]

end Hansen_PSE.Ch06
