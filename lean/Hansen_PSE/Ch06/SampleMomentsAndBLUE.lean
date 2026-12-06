import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
PSE Chapter 6, Part 1: Samples, Sample Mean, Bias, Variance, MSE, BLUE, and Nonparametric UMVUE
(Sections 6.2-6.12).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch06

/-! ### Core Sample Mean, Bias, and MSE Definitions -/

/-- PSE Theorem 6.1.
Scalar sample mean `X̄_n = n⁻¹ * ∑_{i=1}^n X_i` (Definition 6.7). -/
def sampleMean {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω

/-- PSE Theorem 6.5.
Estimation bias `bias[θ̂] = 𝔼[θ̂] - θ` (Definition 6.8). -/
def bias {Ω : Type*} [MeasurableSpace Ω] (θ_hat : Ω → ℝ) (θ : ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, θ_hat ω ∂P) - θ

/-- PSE Theorem 6.5.
Mean squared error `mse[θ̂] = 𝔼[(θ̂ - θ)²]` (Definition 6.10). -/
def mse {Ω : Type*} [MeasurableSpace Ω] (θ_hat : Ω → ℝ) (θ : ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, (θ_hat ω - θ) ^ 2 ∂P

/-- PSE Theorem 6.1.
Measurability of `sampleMean X` when each observation `X i` is measurable. -/
@[fun_prop]
theorem measurable_sampleMean {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) :
    Measurable (sampleMean X) :=
  (Finset.measurable_sum Finset.univ fun i _ => hm i).const_mul (n : ℝ)⁻¹

/-- PSE Theorem 6.1.
Integrability of `sampleMean X` when each observation `X i` is integrable. -/
theorem integrable_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (X i) P) :
    Integrable (sampleMean X) P :=
  (integrable_finsetSum Finset.univ fun i _ => hint i).const_mul (n : ℝ)⁻¹

/-- PSE Theorem 6.3.
Square-integrability (`MemLp · 2 P`) of `sampleMean X` when each observation `X i` is in `L²(P)`. -/
theorem memLp_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hL2 : ∀ i, MemLp (X i) 2 P) :
    MemLp (sampleMean X) 2 P :=
  (memLp_finsetSum Finset.univ fun i _ => hL2 i).const_mul (n : ℝ)⁻¹

/-! ### Sections 6.2-6.11: Transformations, Bias, Variance, and MSE -/

/-- PSE Result (6.2 transformations of an i.i.d. sample).
If `X_1, ..., X_n` are mutually independent and identically distributed and `g` is measurable,
then `Y_i = g ∘ X_i` are mutually independent and identically distributed. -/
theorem result_6_2_transformations_i_i_d_sample {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure Ω) {n : ℕ}
    {X : Fin n → Ω → α} (hind : iIndepFun X P)
    (hid : ∀ i j : Fin n, IdentDistrib (X i) (X j) P P)
    {g : α → β} (hg : Measurable g) :
    iIndepFun (fun i => g ∘ X i) P ∧
      ∀ i j : Fin n, IdentDistrib (g ∘ X i) (g ∘ X j) P P :=
  ⟨hind.comp (fun _ => g) (fun _ => hg), fun i j => (hid i j).comp hg⟩

/-- PSE Theorem 6.1.
Unbiasedness of the sample mean: if `0 < n`, each `X_i` is integrable, and `𝔼[X_i] = μ` for all
`i` (without needing independence), then `𝔼[sampleMean X] = μ`. -/
theorem theorem_6_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {μ : ℝ} (hint : ∀ i : Fin n, Integrable (X i) P)
    (hmean : ∀ i : Fin n, (∫ ω, X i ω ∂P) = μ) :
    (∫ ω, sampleMean X ω ∂P) = μ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold sampleMean
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hint i)]
  simp [hmean, hn0]

/-- PSE Theorem 6.1.
Identically distributed version of Theorem 6.1: if `0 < n`, `X_j` has the same distribution as
`X_i` for all `j`, and `Integrable (X i) P`, then `𝔼[sampleMean X] = 𝔼[X i]`. -/
theorem theorem_6_1_identDistrib {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (hn : 0 < n) {X : Fin n → Ω → ℝ} (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hint : Integrable (X i) P) :
    (∫ ω, sampleMean X ω ∂P) = ∫ ω, X i ω ∂P :=
  theorem_6_1 P hn (fun j => (hid i j).integrable_snd hint) (fun j => (hid j i).integral_eq)

/-- PSE Theorem 6.2.
Unbiasedness under deterministic affine transformations: if `θ̂` is integrable under a probability
measure `P` with `𝔼[θ̂] = θ`, then `𝔼[a * θ̂ + b] = a * θ + b`. -/
theorem theorem_6_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {θ_hat : Ω → ℝ} {θ : ℝ} (hint : Integrable θ_hat P)
    (hunb : (∫ ω, θ_hat ω ∂P) = θ) (a b : ℝ) :
    (∫ ω, (a * θ_hat ω + b) ∂P) = a * θ + b := by
  rw [integral_add (hint.const_mul a) (integrable_const b), integral_const_mul, hunb,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- PSE Result (6.9 bias under nonlinear transformations).
Convex case: if `h` is convex and continuous on a closed convex set `s` containing `θ̂` almost
surely, with `θ̂` and `h ∘ θ̂` integrable and `𝔼[θ̂] = θ`, then `h θ ≤ 𝔼[h(θ̂)]` (upward bias). -/
theorem result_6_9_bias_nonlinear_transformations_convex {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Set ℝ} {h : ℝ → ℝ} {θ_hat : Ω → ℝ} {θ : ℝ}
    (hs_closed : IsClosed s) (hh_cont : ContinuousOn h s) (hh_conv : ConvexOn ℝ s h)
    (hmem : ∀ᵐ ω ∂P, θ_hat ω ∈ s) (hθ_int : Integrable θ_hat P)
    (hh_int : Integrable (h ∘ θ_hat) P) (hunb : (∫ ω, θ_hat ω ∂P) = θ) :
    h θ ≤ ∫ ω, h (θ_hat ω) ∂P := by
  rw [← hunb]
  exact hh_conv.map_integral_le hh_cont hs_closed hmem hθ_int hh_int

/-- PSE Result (6.9 bias under nonlinear transformations).
Concave case: if `h` is concave and continuous on a closed convex set `s` containing `θ̂` almost
surely, with `θ̂` and `h ∘ θ̂` integrable and `𝔼[θ̂] = θ`, then `𝔼[h(θ̂)] ≤ h θ` (downward bias). -/
theorem result_6_9_bias_nonlinear_transformations_concave {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Set ℝ} {h : ℝ → ℝ} {θ_hat : Ω → ℝ} {θ : ℝ}
    (hs_closed : IsClosed s) (hh_cont : ContinuousOn h s) (hh_conc : ConcaveOn ℝ s h)
    (hmem : ∀ᵐ ω ∂P, θ_hat ω ∈ s) (hθ_int : Integrable θ_hat P)
    (hh_int : Integrable (h ∘ θ_hat) P) (hunb : (∫ ω, θ_hat ω ∂P) = θ) :
    (∫ ω, h (θ_hat ω) ∂P) ≤ h θ := by
  rw [← hunb]
  exact hh_conc.le_map_integral hh_cont hs_closed hmem hθ_int hh_int

/-- PSE Result (6.9 bias under nonlinear transformations).
Combined Jensen bias bounds for convex and concave transformations of an unbiased estimator `θ̂`. -/
theorem result_6_9_bias_nonlinear_transformations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Set ℝ} {h : ℝ → ℝ} {θ_hat : Ω → ℝ} {θ : ℝ}
    (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) (hh_cont : ContinuousOn h s)
    (hmem : ∀ᵐ ω ∂P, θ_hat ω ∈ s) (hθ_int : Integrable θ_hat P)
    (hh_int : Integrable (h ∘ θ_hat) P) (hunb : (∫ ω, θ_hat ω ∂P) = θ) :
    (ConvexOn ℝ s h → h θ ≤ ∫ ω, h (θ_hat ω) ∂P) ∧
      (ConcaveOn ℝ s h → (∫ ω, h (θ_hat ω) ∂P) ≤ h θ) := by
  let _ := hs_conv
  exact ⟨fun hh => result_6_9_bias_nonlinear_transformations_convex P hs_closed hh_cont hh
      hmem hθ_int hh_int hunb,
    fun hh => result_6_9_bias_nonlinear_transformations_concave P hs_closed hh_cont hh
      hmem hθ_int hh_int hunb⟩

/-- PSE Theorem 6.3.
Pairwise-independent version of the sampling variance of the sample mean: if `0 < n`, `X` is
pairwise independent in `L²(P)` with common variance `σ2`, then `Var[sampleMean X; P] = σ2 / n`. -/
theorem theorem_6_3_pairwise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2) :
    Var[sampleMean X; P] = σ2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_fn : (fun ω => ∑ i : Fin n, X i ω) = ∑ i ∈ (Finset.univ : Finset (Fin n)), X i := by
    ext ω; simp
  unfold sampleMean
  rw [variance_const_mul, hsum_fn,
    IndepFun.variance_sum (fun i _ => hL2 i) (fun i _ j _ hij => hind hij)]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- PSE Theorem 6.3.
Sampling variance of the sample mean under i.i.d. sampling: `Var[sampleMean X; P] = Var[X i; P] / n`. -/
theorem theorem_6_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) :
    Var[sampleMean X; P] = Var[X i; P] / (n : ℝ) :=
  theorem_6_3_pairwise P hn (fun _ _ hij => hind.indepFun hij)
    (fun j => (hid i j).memLp_snd hL2) (fun j => (hid j i).variance_eq)

/-- PSE Theorem 6.4.
Variance of an affine transformation: `Var[a * θ̂ + b; P] = a² * Var[θ̂; P]`. -/
theorem theorem_6_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {θ_hat : Ω → ℝ} (hL2 : MemLp θ_hat 2 P) (a b : ℝ) :
    Var[fun ω => a * θ_hat ω + b; P] = a ^ 2 * Var[θ_hat; P] := by
  rw [variance_add_const (hL2.const_mul a).aestronglyMeasurable b, variance_const_mul]

/-- PSE Theorem 6.5.
Bias-variance decomposition of mean squared error: for `θ̂ ∈ L²(P)` and deterministic `θ : ℝ`,
`𝔼[(θ̂ - θ)²] = Var[θ̂; P] + (𝔼[θ̂] - θ)²`. -/
theorem theorem_6_5 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {θ_hat : Ω → ℝ} (hL2 : MemLp θ_hat 2 P) (θ : ℝ) :
    (∫ ω, (θ_hat ω - θ) ^ 2 ∂P) = Var[θ_hat; P] + ((∫ ω, θ_hat ω ∂P) - θ) ^ 2 := by
  have hsub_L2 : MemLp (fun ω => θ_hat ω - θ) 2 P := hL2.sub (memLp_const θ)
  have h1 := variance_eq_sub hsub_L2
  have h2 : Var[fun ω => θ_hat ω - θ; P] = Var[θ_hat; P] :=
    variance_sub_const hL2.aestronglyMeasurable θ
  have hmean : (∫ ω, (θ_hat ω - θ) ∂P) = (∫ ω, θ_hat ω ∂P) - θ := by
    rw [integral_sub (hL2.integrable one_le_two) (integrable_const θ),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  change P[(fun ω => θ_hat ω - θ) ^ 2] = _
  linarith [h1, h2, congrArg (· ^ 2) hmean]

/-- PSE Result (6.11 mean squared error of the sample mean).
Mean squared error of the sample mean under i.i.d. `L²(P)` sampling:
`𝔼[(sampleMean X - 𝔼[X i])²] = Var[X i; P] / n`. -/
theorem result_6_11_mean_squared_error_sample_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) :
    (∫ ω, (sampleMean X ω - ∫ ω', X i ω' ∂P) ^ 2 ∂P) = Var[X i; P] / (n : ℝ) := by
  have hmean_L2 : MemLp (sampleMean X) 2 P :=
    memLp_sampleMean (fun j => (hid i j).memLp_snd hL2)
  rw [theorem_6_5 P hmean_L2,
    theorem_6_1_identDistrib P hn hid i (hL2.integrable one_le_two),
    theorem_6_3 P hn hind hid i hL2]
  ring

/-! ### Section 6.12: BLUE (Theorem 6.6) and Nonparametric UMVUE (Theorem 6.7) -/

/-- PSE Theorem 6.6.
Best Linear Unbiased Estimator (pairwise-independent version): for pairwise independent `L²(P)`
observations with common variance `σ2` and weights `w : Fin n → ℝ` summing to `1`,
`Var[sampleMean X; P] ≤ Var[∑ i, w i * X i; P]`. -/
theorem theorem_6_6_pairwise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2)
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) :
    Var[sampleMean X; P] ≤ Var[fun ω => ∑ i : Fin n, w i * X i ω; P] := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_nn : 0 ≤ σ2 := by
    rw [← hvar ⟨0, hn⟩]
    exact variance_nonneg _ _
  rw [theorem_6_3_pairwise P hn hind hL2 hvar]
  have hwX_ind : Pairwise fun i j : Fin n =>
      IndepFun (fun ω => w i * X i ω) (fun ω => w j * X j ω) P :=
    fun i j hij => (hind hij).comp (measurable_const_mul (w i)) (measurable_const_mul (w j))
  have hwX_L2 : ∀ i : Fin n, MemLp (fun ω => w i * X i ω) 2 P :=
    fun i => (hL2 i).const_mul (w i)
  have hsum_fn :
      (fun ω => ∑ i : Fin n, w i * X i ω) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)), fun ω => w i * X i ω := by
    ext ω; simp
  rw [hsum_fn,
    IndepFun.variance_sum (fun i _ => hwX_L2 i) (fun i _ j _ hij => hwX_ind hij)]
  have hterm : ∀ i : Fin n, Var[fun ω => w i * X i ω; P] = w i ^ 2 * σ2 := by
    intro i
    rw [variance_const_mul, hvar i]
  simp_rw [hterm, ← Finset.sum_mul]
  have hcs : (1 : ℝ) ≤ (n : ℝ) * ∑ i : Fin n, w i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := w)
    simpa [hw] using h
  rw [div_le_iff₀ hn_pos]
  calc
    σ2 = 1 * σ2 := (one_mul σ2).symm
    _ ≤ ((n : ℝ) * ∑ i : Fin n, w i ^ 2) * σ2 := mul_le_mul_of_nonneg_right hcs hσ_nn
    _ = (∑ i : Fin n, w i ^ 2) * σ2 * (n : ℝ) := by ring

/-- PSE Theorem 6.6.
Best Linear Unbiased Estimator (BLUE): under i.i.d. `L²(P)` sampling (`0 < n`) and any linear
weights `w : Fin n → ℝ` satisfying `∑ i, w i = 1`,
`Var[sampleMean X; P] ≤ Var[fun ω => ∑ i, w i * X i ω; P]`. -/
theorem theorem_6_6 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) {w : Fin n → ℝ} (hw : ∑ j : Fin n, w j = 1) :
    Var[sampleMean X; P] ≤ Var[fun ω => ∑ j : Fin n, w j * X j ω; P] :=
  theorem_6_6_pairwise P hn (fun _ _ hij => hind.indepFun hij)
    (fun j => (hid i j).memLp_snd hL2) (fun j => (hid j i).variance_eq) hw

/-! #### Reusable Nonparametric Linear-Perturbation Helper (for Theorem 6.7 & Result 6.15(5)) -/

private lemma pi_withDensity_ofReal {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} {w : α → ℝ} (hw_meas : Measurable w)
    (hw_nn : ∀ u, 0 ≤ w u) (hw_bdd : ∃ B : ℝ, ∀ u, w u ≤ B) :
    haveI : SigmaFinite (P.withDensity fun u => ENNReal.ofReal (w u)) := by
      obtain ⟨B, hB⟩ := hw_bdd
      have _hfin : IsFiniteMeasure (P.withDensity fun u => ENNReal.ofReal (w u)) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc
          (∫⁻ u, ENNReal.ofReal (w u) ∂P) ≤ ∫⁻ _u, ENNReal.ofReal (max B 0) ∂P :=
            lintegral_mono fun u => ENNReal.ofReal_le_ofReal ((hB u).trans (le_max_left B 0))
          _ = ENNReal.ofReal (max B 0) * P univ := lintegral_const _
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)
      infer_instance
    Measure.pi (fun _ : Fin n => P.withDensity fun u => ENNReal.ofReal (w u)) =
      (Measure.pi fun _ : Fin n => P).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin n, w (x i))) := by
  obtain ⟨B, hB⟩ := hw_bdd
  have _hfin : IsFiniteMeasure (P.withDensity fun u => ENNReal.ofReal (w u)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc
      (∫⁻ u, ENNReal.ofReal (w u) ∂P) ≤ ∫⁻ _u, ENNReal.ofReal (max B 0) ∂P :=
        lintegral_mono fun u => ENNReal.ofReal_le_ofReal ((hB u).trans (le_max_left B 0))
      _ = ENNReal.ofReal (max B 0) * P univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)
  have hw_int : Integrable w P :=
    Integrable.of_bound hw_meas.aestronglyMeasurable (max |B| 1)
      (ae_of_all P fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn u)]
        exact (hB u).trans ((le_abs_self B).trans (le_max_left _ _)))
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind_eq : ∀ x : Fin n → α,
      (Set.pi univ s).indicator (fun x => ENNReal.ofReal (∏ i : Fin n, w (x i))) x =
        ENNReal.ofReal (∏ i : Fin n, (s i).indicator w (x i)) := by
    intro x
    by_cases hx : x ∈ Set.pi univ s
    · simp only [indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ w), ENNReal.ofReal_zero]
  simp_rw [hind_eq]
  have hs_int : ∀ i : Fin n, Integrable ((s i).indicator w) P :=
    fun i => hw_int.indicator (hs i)
  have hs_nn : ∀ (i : Fin n) (u : α), 0 ≤ (s i).indicator w u :=
    fun i u => indicator_nonneg (fun v _ => hw_nn v) u
  have hprod_int : Integrable (fun x : Fin n → α => ∏ i : Fin n, (s i).indicator w (x i))
      (Measure.pi fun _ : Fin n => P) :=
    Integrable.fintype_prod hs_int
  have hprod_nn : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P),
      0 ≤ ∏ i : Fin n, (s i).indicator w (x i) :=
    ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hs_nn i (x i)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn,
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hs_nn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn
      (ae_of_all _ fun u => hw_nn u)]

private lemma umvue_integral_mul_sum_of_bounded {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ}
    {g : α → ℝ} (hg_L2 : MemLp g 2 P)
    {T : (Fin n → α) → ℝ} (hT_L2 : MemLp T 2 (Measure.pi fun _ : Fin n => P))
    (h_unbiased : ∀ (Q : Measure α) [IsProbabilityMeasure Q], Q ≤ (2 : ℝ≥0∞) • P →
      (∫ x, T x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, g u ∂Q)
    {ψ : α → ℝ} (hψ_meas : Measurable ψ) {M : ℝ} (hM : 0 < M)
    (hψ_bdd : ∀ u, |ψ u| ≤ M) (hψ_zero : (∫ u, ψ u ∂P) = 0) :
    (∫ x, T x * (∑ i : Fin n, ψ (x i)) ∂Measure.pi fun _ : Fin n => P) =
      ∫ u, g u * ψ u ∂P := by
  let P_n := Measure.pi fun _ : Fin n => P
  have hT_int : Integrable T P_n := hT_L2.integrable one_le_two
  have hg_int : Integrable g P := hg_L2.integrable one_le_two
  have hψ_int : Integrable ψ P :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable M
      (ae_of_all P fun u => by simpa [Real.norm_eq_abs] using hψ_bdd u)
  have hgψ_int : Integrable (fun u => g u * ψ u) P := by
    refine (hg_int.norm.mul_const M).mono'
      (hg_L2.aestronglyMeasurable.mul hψ_meas.aestronglyMeasurable)
      (ae_of_all P fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hψ_bdd u) (abs_nonneg _)
  set c : Finset (Fin n) → ℝ :=
    fun s => ∫ x, T x * (∏ i ∈ s, ψ (x i)) ∂P_n
  have hc_int : ∀ s : Finset (Fin n),
      Integrable (fun x : Fin n → α => T x * (∏ i ∈ s, ψ (x i))) P_n := by
    intro s
    refine (hT_int.norm.mul_const (M ^ #s)).mono'
      (hT_L2.aestronglyMeasurable.mul
        (Finset.measurable_prod s fun i _ => hψ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable)
      (ae_of_all P_n fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      (∏ i ∈ s, |ψ (x i)|) ≤ ∏ _i ∈ s, M := by
        gcongr with i
        exact hψ_bdd (x i)
      _ = M ^ #s := Finset.prod_const M
  have hc_empty : c ∅ = ∫ u, g u ∂P := by
    have hP_le : P ≤ (2 : ℝ≥0∞) • P := by
      intro A
      calc
        P A = 1 * P A := (one_mul _).symm
        _ ≤ 2 * P A := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    simpa [c] using h_unbiased P hP_le
  have hpoly : ∀ t : ℝ, |t| ≤ 1 / (2 * M) →
      ∑ s : Finset (Fin n), t ^ #s * c s =
        (∫ u, g u ∂P) + t * (∫ u, g u * ψ u ∂P) := by
    intro t ht
    let w : α → ℝ := fun u => 1 + t * ψ u
    have hw_meas : Measurable w := measurable_const.add (hψ_meas.const_mul t)
    have htψ_le : ∀ u, |t * ψ u| ≤ 1 / 2 := by
      intro u
      rw [abs_mul]
      calc
        |t| * |ψ u| ≤ (1 / (2 * M)) * M :=
          mul_le_mul ht (hψ_bdd u) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hM.ne']
    have hw_nn : ∀ u, 0 ≤ w u := fun u => by linarith [(abs_le.mp (htψ_le u)).1]
    have hw_le2 : ∀ u, w u ≤ 2 := fun u => by linarith [(abs_le.mp (htψ_le u)).2]
    let Q := P.withDensity fun u => ENNReal.ofReal (w u)
    have hQ_prob : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      have hw_int : Integrable w P := (integrable_const 1).add (hψ_int.const_mul t)
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all P hw_nn)]
      have hint_w : (∫ u, w u ∂P) = 1 := by
        simp [w, integral_add (integrable_const (1 : ℝ)) (hψ_int.const_mul t),
          integral_const_mul, hψ_zero]
      rw [hint_w, ENNReal.ofReal_one]
    have hQ_le : Q ≤ (2 : ℝ≥0∞) • P := by
      rw [Measure.le_iff]
      intro A hA
      rw [withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul]
      calc
        (∫⁻ u in A, ENNReal.ofReal (w u) ∂P) ≤ ∫⁻ _u in A, (2 : ℝ≥0∞) ∂P :=
          setLIntegral_mono measurable_const fun u _ => by
            simpa using ENNReal.ofReal_le_ofReal (hw_le2 u)
        _ = 2 * P A := by simp
    have hunb_Q := h_unbiased Q hQ_le
    have hpi := pi_withDensity_ofReal (n := n) P hw_meas hw_nn ⟨2, hw_le2⟩
    rw [hpi] at hunb_Q
    have hW_meas : Measurable (fun x : Fin n → α => ENNReal.ofReal (∏ i : Fin n, w (x i))) :=
      (Finset.measurable_prod Finset.univ fun i _ => hw_meas.comp (measurable_pi_apply i)).ennreal_ofReal
    have hLHS :
        (∫ x, T x ∂P_n.withDensity (fun x => ENNReal.ofReal (∏ i : Fin n, w (x i)))) =
          ∫ x, T x * (∏ i : Fin n, w (x i)) ∂P_n := by
      rw [integral_withDensity_eq_integral_toReal_smul hW_meas
        (ae_of_all P_n fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all P_n fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hw_nn (x i)), smul_eq_mul, mul_comm]
    have hRHS :
        (∫ u, g u ∂Q) = (∫ u, g u ∂P) + t * (∫ u, g u * ψ u ∂P) := by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (ae_of_all P fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun u => (ENNReal.ofReal (w u)).toReal • g u) =
          fun u => g u + t * (g u * ψ u) := by
        ext u
        rw [ENNReal.toReal_ofReal (hw_nn u), smul_eq_mul]
        dsimp [w]
        ring
      rw [hcongr, integral_add hg_int (hgψ_int.const_mul t), integral_const_mul]
    rw [hLHS, hRHS] at hunb_Q
    rw [← hunb_Q]
    have hexpand : ∀ x : Fin n → α,
        T x * (∏ i : Fin n, w (x i)) =
          ∑ s : Finset (Fin n), t ^ #s * (T x * ∏ i ∈ s, ψ (x i)) := by
      intro x
      have hp := Finset.prod_one_add (Finset.univ : Finset (Fin n)) (f := fun i => t * ψ (x i))
      simp only [Finset.powerset_univ] at hp
      dsimp [w]
      rw [hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ (fun s _ => (hc_int s).const_mul (t ^ #s))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul]
  -- Split `Finset.univ : Finset (Finset (Fin n))` into `∅`, singletons, and `#s ≥ 2`:
  have hc1 :
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => #s = 1), c s =
        ∫ x, T x * (∑ i : Fin n, ψ (x i)) ∂P_n := by
    have himg : (Finset.univ : Finset (Finset (Fin n))).filter (fun s => #s = 1) =
        (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) := by
      ext s
      simp [Finset.card_eq_one, eq_comm]
    rw [himg, Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    simp only [c, Finset.prod_singleton]
    rw [← integral_finsetSum Finset.univ (fun i _ => by simpa using hc_int {i})]
    refine integral_congr_ae (ae_of_all P_n fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum]
  have hdiv : ∀ t : ℝ, 0 < t → t ≤ 1 / (2 * M) →
      (∫ x, T x * (∑ i : Fin n, ψ (x i)) ∂P_n) +
        (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ #s),
          t ^ (#s - 1) * c s) =
        ∫ u, g u * ψ u ∂P := by
    intro t ht_pos ht_le
    have hpt := hpoly t (by rwa [abs_of_pos ht_pos])
    have hpart1 :
        ∑ s : Finset (Fin n), t ^ #s * c s =
          c ∅ + ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, t ^ #s * c s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      simp
    have hpart2 :
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, t ^ #s * c s =
          t * (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => #s = 1), c s) +
          t * (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ #s),
            t ^ (#s - 1) * c s) := by
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Finset (Fin n))).erase ∅)
          (fun s => #s = 1)]
      congr 1
      · refine Finset.sum_congr ?_ fun s hs => ?_
        · ext s
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨by intro h0; subst h0; simp at h, h⟩⟩
        · rw [(Finset.mem_filter.mp hs).2, pow_one]
      · refine Finset.sum_congr ?_ fun s hs => ?_
        · ext s
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨hne, hnot1⟩
            have hpos : 0 < #s := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
            omega
          · intro h2
            exact ⟨by intro h0; subst h0; simp at h2, by omega⟩
        · simp only [Finset.mem_filter] at hs
          have hpow : t * t ^ (#s - 1) = t ^ #s := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [← mul_assoc, hpow]
    rw [hpart1, hc_empty, hpart2, hc1] at hpt
    have hcancel : t * ((∫ x, T x * (∑ i : Fin n, ψ (x i)) ∂P_n) +
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ #s),
          t ^ (#s - 1) * c s) = t * ∫ u, g u * ψ u ∂P := by
      linarith
    exact mul_left_cancel₀ ht_pos.ne' hcancel
  have hlim_rem :
      Tendsto (fun t : ℝ =>
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ #s),
          t ^ (#s - 1) * c s) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ #s),
        (0 : ℝ) from (Finset.sum_const_zero).symm]
    refine tendsto_finsetSum _ fun s hs => ?_
    simp only [Finset.mem_filter] at hs
    have hk : #s - 1 ≠ 0 := by omega
    have hpow0 : Tendsto (fun t : ℝ => t ^ (#s - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun t : ℝ => t ^ (#s - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (#s - 1))) :=
        ((continuous_pow (#s - 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      rwa [zero_pow hk] at hp
    simpa using hpow0.mul_const (c s)
  have hlim_lhs :
      Tendsto (fun t : ℝ =>
        (∫ x, T x * (∑ i : Fin n, ψ (x i)) ∂P_n) +
          ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ #s),
            t ^ (#s - 1) * c s)
        (𝓝[>] 0) (𝓝 (∫ x, T x * (∑ i : Fin n, ψ (x i)) ∂P_n)) := by
    simpa using tendsto_const_nhds.add hlim_rem
  have hev :
      (fun t : ℝ =>
        (∫ x, T x * (∑ i : Fin n, ψ (x i)) ∂P_n) +
          ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ #s),
            t ^ (#s - 1) * c s) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => ∫ u, g u * ψ u ∂P := by
    have hmem : Ioo (0 : ℝ) (1 / (2 * M)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with t ht
    exact hdiv t ht.1 ht.2.le
  exact tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.congr' hev.symm)

/-- PSE Theorem 6.7.
General nonparametric variance lower bound on any measurable sample space `α`: if `T` is in
`L²(P^⊗n)` and unbiased for `𝔼_Q[g]` across all probability measures `Q ≤ 2 • P`, then
`Var[g; P] / n ≤ Var[T; P^⊗n]`. Reused directly by both Theorem 6.7 (`α = ℝ`) and
Result 6.15(5) (`α = Fin m → ℝ`). -/
theorem umvue_scalar_projection_var_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {g : α → ℝ} (hg_meas : Measurable g) (hg_L2 : MemLp g 2 P)
    {T : (Fin n → α) → ℝ} (hT_meas : Measurable T)
    (hT_L2 : MemLp T 2 (Measure.pi fun _ : Fin n => P))
    (h_unbiased : ∀ (Q : Measure α) [IsProbabilityMeasure Q], Q ≤ (2 : ℝ≥0∞) • P →
      (∫ x, T x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, g u ∂Q) :
    Var[g; P] / (n : ℝ) ≤ Var[T; Measure.pi fun _ : Fin n => P] := by
  let P_n := Measure.pi fun _ : Fin n => P
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set μ_g : ℝ := ∫ u, g u ∂P
  let g₀ : α → ℝ := fun u => g u - μ_g
  have hg₀_meas : Measurable g₀ := hg_meas.sub_const μ_g
  have hg₀_L2 : MemLp g₀ 2 P := hg_L2.sub (memLp_const μ_g)
  have hg₀_int : Integrable g₀ P := hg₀_L2.integrable one_le_two
  have hg₀_zero : (∫ u, g₀ u ∂P) = 0 := by
    simp [g₀, μ_g, integral_sub (hg_L2.integrable one_le_two) (integrable_const μ_g)]
  let τ : ℕ → α → ℝ := fun K u => max (-(K : ℝ) - 1) (min ((K : ℝ) + 1) (g₀ u))
  let ψ : ℕ → α → ℝ := fun K u => τ K u - ∫ v, τ K v ∂P
  have hτ_meas : ∀ K, Measurable (τ K) :=
    fun K => measurable_const.max (measurable_const.min hg₀_meas)
  have hψ_meas : ∀ K, Measurable (ψ K) := fun K => (hτ_meas K).sub_const _
  have hτ_le_K : ∀ K u, |τ K u| ≤ (K : ℝ) + 1 := by
    intro K u
    have hK0 : 0 ≤ (K : ℝ) + 1 := by positivity
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -(K : ℝ) - 1 ≤ max (-(K : ℝ) - 1) (min ((K : ℝ) + 1) (g₀ u)) := le_max_left _ _
      linarith
    · exact max_le (by linarith) (min_le_left _ _)
  have hτ_le_g₀ : ∀ K u, |τ K u| ≤ |g₀ u| := by
    intro K u
    have hK0 : 0 ≤ (K : ℝ) + 1 := by positivity
    dsimp [τ]
    rcases le_total ((K : ℝ) + 1) (g₀ u) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith)]
      rw [abs_of_nonneg hK0, abs_of_nonneg (by linarith)]
      exact h1
    · rw [min_eq_right h1]
      rcases le_total (-(K : ℝ) - 1) (g₀ u) with h2 | h2
      · rw [max_eq_right h2]
      · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
  have hτ_int : ∀ K, Integrable (τ K) P :=
    fun K => hg₀_int.norm.mono' (hτ_meas K).aestronglyMeasurable
      (ae_of_all P fun u => by simpa [Real.norm_eq_abs] using hτ_le_g₀ K u)
  have hψ_zero : ∀ K, (∫ u, ψ K u ∂P) = 0 := by
    intro K
    simp [ψ, integral_sub (hτ_int K) (integrable_const _)]
  have hψ_K_bdd : ∀ K u, |ψ K u| ≤ 2 * (K : ℝ) + 3 := by
    intro K u
    have h1 : |∫ v, τ K v ∂P| ≤ (K : ℝ) + 1 := by
      calc
        |∫ v, τ K v ∂P| ≤ ∫ v, |τ K v| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _v, ((K : ℝ) + 1) ∂P :=
          integral_mono (hτ_int K).abs (integrable_const _) (fun v => hτ_le_K K v)
        _ = (K : ℝ) + 1 := by simp
    have h2 := abs_sub (τ K u) (∫ v, τ K v ∂P)
    linarith [hτ_le_K K u, h1, h2]
  have hstepK : ∀ K : ℕ,
      (∫ x, T x * (∑ i : Fin n, ψ K (x i)) ∂P_n) = ∫ u, g u * ψ K u ∂P :=
    fun K => umvue_integral_mul_sum_of_bounded P hg_L2 hT_L2 h_unbiased
      (hψ_meas K) (by positivity : (0 : ℝ) < 2 * (K : ℝ) + 3) (hψ_K_bdd K) (hψ_zero K)
  have hτ_tendsto : ∀ u, Tendsto (fun K : ℕ => τ K u) atTop (𝓝 (g₀ u)) := by
    intro u
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge |g₀ u|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop K₀] with K hK
    have hKK₀ : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
    have habs : |g₀ u| ≤ (K : ℝ) + 1 := by linarith
    obtain ⟨hl, hu'⟩ := abs_le.mp habs
    dsimp [τ]
    rw [min_eq_right hu', max_eq_right (by linarith)]
  have hτ_int_tendsto : Tendsto (fun K : ℕ => ∫ v, τ K v ∂P) atTop (𝓝 0) := by
    rw [← hg₀_zero]
    refine tendsto_integral_of_dominated_convergence (fun v => |g₀ v|)
      (fun K => (hτ_meas K).aestronglyMeasurable) hg₀_int.abs
      (fun K => ae_of_all P fun v => by simpa [Real.norm_eq_abs] using hτ_le_g₀ K v)
      (ae_of_all P hτ_tendsto)
  have hψ_tendsto : ∀ u, Tendsto (fun K : ℕ => ψ K u) atTop (𝓝 (g₀ u)) := by
    intro u
    simpa [ψ] using (hτ_tendsto u).sub hτ_int_tendsto
  set C₀ : ℝ := ∫ v, |g₀ v| ∂P
  have hψ_dom : ∀ K u, |ψ K u| ≤ |g₀ u| + C₀ := by
    intro K u
    have h1 : |∫ v, τ K v ∂P| ≤ C₀ := by
      calc
        |∫ v, τ K v ∂P| ≤ ∫ v, |τ K v| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ v, |g₀ v| ∂P :=
          integral_mono (hτ_int K).abs hg₀_int.abs (fun v => hτ_le_g₀ K v)
    linarith [abs_sub (τ K u) (∫ v, τ K v ∂P), hτ_le_g₀ K u, h1]
  have hRHS_dom_int : Integrable (fun u => |g u| * (|g₀ u| + C₀)) P :=
    hg_L2.norm.integrable_mul (hg₀_L2.norm.add (memLp_const C₀))
  have hRHS_lim :
      Tendsto (fun K : ℕ => ∫ u, g u * ψ K u ∂P) atTop (𝓝 (∫ u, g u * g₀ u ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => |g u| * (|g₀ u| + C₀))
      (fun K => (hg_meas.mul (hψ_meas K)).aestronglyMeasurable) hRHS_dom_int
      (fun K => ae_of_all P fun u => ?_)
      (ae_of_all P fun u => tendsto_const_nhds.mul (hψ_tendsto u))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hψ_dom K u) (abs_nonneg _)
  have hsum_dom_L2 : MemLp (fun x : Fin n → α => ∑ i : Fin n, (|g₀ (x i)| + C₀)) 2 P_n := by
    refine memLp_finsetSum Finset.univ fun i _ => ?_
    have hi_L2 : MemLp (fun x : Fin n → α => g₀ (x i)) 2 P_n :=
      hg₀_L2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
    exact hi_L2.norm.add (memLp_const C₀)
  have hLHS_dom_int :
      Integrable (fun x : Fin n → α => |T x| * ∑ i : Fin n, (|g₀ (x i)| + C₀)) P_n :=
    hT_L2.norm.integrable_mul hsum_dom_L2
  have hLHS_lim :
      Tendsto (fun K : ℕ => ∫ x, T x * (∑ i : Fin n, ψ K (x i)) ∂P_n) atTop
        (𝓝 (∫ x, T x * (∑ i : Fin n, g₀ (x i)) ∂P_n)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : Fin n → α => |T x| * ∑ i : Fin n, (|g₀ (x i)| + C₀))
      (fun K => (hT_meas.mul (Finset.measurable_sum Finset.univ
        fun i _ => (hψ_meas K).comp (measurable_pi_apply i))).aestronglyMeasurable)
      hLHS_dom_int
      (fun K => ae_of_all P_n fun x => ?_)
      (ae_of_all P_n fun x => tendsto_const_nhds.mul
        (tendsto_finsetSum Finset.univ fun i _ => hψ_tendsto (x i)))
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hψ_dom K (x i))
  have hcov_key :
      (∫ x, T x * (∑ i : Fin n, g₀ (x i)) ∂P_n) = ∫ u, g u * g₀ u ∂P :=
    tendsto_nhds_unique hLHS_lim (by simpa only [hstepK] using hRHS_lim)
  have hvar_g : (∫ u, g u * g₀ u ∂P) = Var[g; P] := by
    rw [variance_eq_integral hg_meas.aemeasurable]
    have h1 : (fun u => (g u - μ_g) ^ 2) = fun u => g u * g₀ u - μ_g * g₀ u := by
      ext u; dsimp [g₀, μ_g]; ring
    have hmul_int : Integrable (fun u => g u * g₀ u) P := hg_L2.integrable_mul hg₀_L2
    change (∫ u, g u * g₀ u ∂P) = ∫ u, (g u - μ_g) ^ 2 ∂P
    rw [h1, integral_sub hmul_int (hg₀_int.const_mul μ_g), integral_const_mul, hg₀_zero,
      mul_zero, sub_zero]
  -- Compare `T` with `Gbar x := n⁻¹ * ∑ i, g (x i)`:
  let Gbar : (Fin n → α) → ℝ := fun x => (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i)
  have hG_coord_ind : iIndepFun (fun (i : Fin n) (x : Fin n → α) => g (x i)) P_n :=
    (iIndepFun_pi fun _ : Fin n => aemeasurable_id).comp (fun _ => g) (fun _ => hg_meas)
  have hG_coord_L2 : ∀ i : Fin n, MemLp (fun x : Fin n → α => g (x i)) 2 P_n :=
    fun i => hg_L2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hG_coord_var : ∀ i : Fin n, Var[fun x : Fin n → α => g (x i); P_n] = Var[g; P] := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => P) i
    change Var[g ∘ Function.eval i; P_n] = Var[g; P]
    rw [← variance_map hg_meas.aemeasurable (measurable_pi_apply i).aemeasurable, hmp.map_eq]
  have hGbar_L2 : MemLp Gbar 2 P_n :=
    (memLp_finsetSum Finset.univ fun i _ => hG_coord_L2 i).const_mul (n : ℝ)⁻¹
  have hGbar_var : Var[Gbar; P_n] = Var[g; P] / (n : ℝ) :=
    theorem_6_3_pairwise P_n hn (fun _ _ hij => hG_coord_ind.indepFun hij)
      hG_coord_L2 hG_coord_var
  have hGbar_mean : (∫ x, Gbar x ∂P_n) = μ_g := by
    refine theorem_6_1 P_n hn (fun i => (hG_coord_L2 i).integrable one_le_two) (fun i => ?_)
    have hmp := measurePreserving_eval (fun _ : Fin n => P) i
    change ∫ x, g (Function.eval i x) ∂P_n = ∫ u, g u ∂P
    rw [← integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable,
      hmp.map_eq]
  have hT_mean : (∫ x, T x ∂P_n) = μ_g := by
    have hP_le : P ≤ (2 : ℝ≥0∞) • P := by
      intro A
      calc
        P A = 1 * P A := (one_mul _).symm
        _ ≤ 2 * P A := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h_unbiased P hP_le
  have hGbar_sub : ∀ x : Fin n → α, Gbar x - μ_g = (n : ℝ)⁻¹ * ∑ i : Fin n, g₀ (x i) := by
    intro x
    dsimp [Gbar, g₀]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn0]
  have hcov_TG : cov[T, Gbar; P_n] = Var[g; P] / (n : ℝ) := by
    rw [covariance, hT_mean, hGbar_mean]
    have hsplit : (fun x : Fin n → α => (T x - μ_g) * (Gbar x - μ_g)) =
        fun x => (n : ℝ)⁻¹ * (T x * ∑ i : Fin n, g₀ (x i)) - μ_g * (Gbar x - μ_g) := by
      ext x
      rw [hGbar_sub x]
      ring
    have hsum_g₀_L2 : MemLp (fun x : Fin n → α => ∑ i : Fin n, g₀ (x i)) 2 P_n :=
      memLp_finsetSum Finset.univ fun i _ =>
        hg₀_L2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
    have h1_int : Integrable (fun x : Fin n → α => T x * ∑ i : Fin n, g₀ (x i)) P_n :=
      hT_L2.integrable_mul hsum_g₀_L2
    have h2_int : Integrable (fun x : Fin n → α => Gbar x - μ_g) P_n :=
      (hGbar_L2.integrable one_le_two).sub (integrable_const μ_g)
    rw [hsplit, integral_sub (h1_int.const_mul _) (h2_int.const_mul _),
      integral_const_mul, integral_const_mul, hcov_key, hvar_g,
      integral_sub (hGbar_L2.integrable one_le_two) (integrable_const μ_g),
      hGbar_mean, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self,
      mul_zero, sub_zero, div_eq_inv_mul]
  have hdiff_var : Var[T - Gbar; P_n] = Var[T; P_n] - 2 * cov[T, Gbar; P_n] + Var[Gbar; P_n] := by
    have h1 : T - Gbar = T + (-Gbar) := sub_eq_add_neg T Gbar
    rw [h1, variance_add hT_L2 hGbar_L2.neg, covariance_neg_right, variance_neg]
    ring
  have hnn : 0 ≤ Var[T - Gbar; P_n] := variance_nonneg _ _
  linarith [hdiff_var, hnn, hcov_TG, hGbar_var]

/-- PSE Theorem 6.7.
Nonparametric Best Unbiased Estimator (UMVUE) of the population mean: if `0 < n` and
`T : (Fin n → ℝ) → ℝ` is measurable and unbiased for `𝔼_Q[X]` across all square-integrable
probability distributions `Q` on `ℝ`, then for every square-integrable probability measure `P`
with `MemLp T 2 (P^⊗n)`, `Var[id; P] / n ≤ Var[T; P^⊗n]`. -/
theorem theorem_6_7 (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (hP : MemLp id 2 P) {T : (Fin n → ℝ) → ℝ} (hT_meas : Measurable T)
    (hT_unbiased : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
      Integrable T (Measure.pi fun _ : Fin n => Q) ∧
        (∫ x, T x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q)
    (hT_L2 : MemLp T 2 (Measure.pi fun _ : Fin n => P)) :
    Var[id; P] / (n : ℝ) ≤ Var[T; Measure.pi fun _ : Fin n => P] := by
  refine umvue_scalar_projection_var_le P hn measurable_id hP hT_meas hT_L2 ?_
  intro Q _ hQ_le
  have hQ_L2 : MemLp id 2 Q := hP.of_measure_le_smul (by norm_num) hQ_le
  exact (hT_unbiased Q hQ_L2).2

/-- PSE Theorem 6.7.
Formulation of Theorem 6.7 indexed explicitly over `ProbabilityMeasure ℝ`. -/
theorem theorem_6_7_probMeasure (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n)
    (hP : MemLp id 2 (P : Measure ℝ)) {T : (Fin n → ℝ) → ℝ} (hT_meas : Measurable T)
    (hT_unbiased : ∀ Q : ProbabilityMeasure ℝ, MemLp id 2 (Q : Measure ℝ) →
      Integrable T (Measure.pi fun _ : Fin n => (Q : Measure ℝ)) ∧
        (∫ x, T x ∂Measure.pi fun _ : Fin n => (Q : Measure ℝ)) = ∫ u, u ∂(Q : Measure ℝ))
    (hT_L2 : MemLp T 2 (Measure.pi fun _ : Fin n => (P : Measure ℝ))) :
    Var[id; (P : Measure ℝ)] / (n : ℝ) ≤
      Var[T; Measure.pi fun _ : Fin n => (P : Measure ℝ)] :=
  theorem_6_7 (P : Measure ℝ) hn hP hT_meas
    (fun Q hQprob hQL2 => hT_unbiased ⟨Q, hQprob⟩ hQL2) hT_L2

/-- PSE Result (6.9 bias under nonlinear transformations).
Strict case: if `h` is strictly convex (resp. strictly concave) and continuous on a
closed set `s` containing `θ̂` almost surely, with `θ̂` and `h ∘ θ̂` integrable and `𝔼[θ̂] = θ`,
then the bias is strict, `h θ < 𝔼[h(θ̂)]` (resp. `𝔼[h(θ̂)] < h θ`), if and only if `θ̂` is not
almost surely equal to `θ`. -/
theorem result_6_9_bias_nonlinear_transformations_strict {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Set ℝ} {h : ℝ → ℝ} {θ_hat : Ω → ℝ} {θ : ℝ}
    (hs_closed : IsClosed s) (hh_cont : ContinuousOn h s)
    (hmem : ∀ᵐ ω ∂P, θ_hat ω ∈ s) (hθ_int : Integrable θ_hat P)
    (hh_int : Integrable (h ∘ θ_hat) P) (hunb : (∫ ω, θ_hat ω ∂P) = θ) :
    (StrictConvexOn ℝ s h →
        (h θ < ∫ ω, h (θ_hat ω) ∂P ↔ ¬ θ_hat =ᵐ[P] fun _ => θ)) ∧
      (StrictConcaveOn ℝ s h →
        ((∫ ω, h (θ_hat ω) ∂P) < h θ ↔ ¬ θ_hat =ᵐ[P] fun _ => θ)) := by
  have havg : (⨍ ω, θ_hat ω ∂P) = θ := by rw [average_eq_integral, hunb]
  have havg_h : (⨍ ω, h (θ_hat ω) ∂P) = ∫ ω, h (θ_hat ω) ∂P := by rw [average_eq_integral]
  have hdeg : θ_hat =ᵐ[P] (fun _ => θ) → (∫ ω, h (θ_hat ω) ∂P) = h θ := by
    intro hae
    have h1 : (∫ ω, h (θ_hat ω) ∂P) = ∫ _ω, h θ ∂P := integral_congr_ae (hae.fun_comp h)
    rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨fun hh => ⟨fun hlt hae => ?_, fun hnd => ?_⟩,
    fun hh => ⟨fun hlt hae => ?_, fun hnd => ?_⟩⟩
  · rw [hdeg hae] at hlt
    exact lt_irrefl _ hlt
  · rcases hh.ae_eq_const_or_map_average_lt hh_cont hs_closed hmem hθ_int hh_int with h1 | h1
    · rw [havg] at h1
      exact absurd h1 hnd
    · rwa [havg, havg_h] at h1
  · rw [hdeg hae] at hlt
    exact lt_irrefl _ hlt
  · rcases hh.ae_eq_const_or_lt_map_average hh_cont hs_closed hmem hθ_int hh_int with h1 | h1
    · rw [havg] at h1
      exact absurd h1 hnd
    · rwa [havg, havg_h] at h1

/-- PSE Theorem 6.3.
Pairwise-uncorrelated version: if `0 < n` and `X_1, ..., X_n` are in `L²(P)`, pairwise
uncorrelated, with common variance `σ2`, then `Var[sampleMean X; P] = σ2 / n`. -/
theorem theorem_6_3_uncorrelated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hcov : Pairwise fun i j => cov[X i, X j; P] = 0)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2) :
    Var[sampleMean X; P] = σ2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrow : ∀ i : Fin n, ∑ j : Fin n, cov[X i, X j; P] = σ2 := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hji => hcov (Ne.symm hji)) (by simp),
      covariance_self (hL2 i).aemeasurable, hvar i]
  unfold sampleMean
  rw [variance_const_mul, variance_fun_sum hL2]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- PSE Result (6.11 mean squared error of the sample mean).
Pairwise-uncorrelated version: for pairwise uncorrelated `L²(P)` observations with
common mean `μ` and common variance `σ2`, `𝔼[(sampleMean X - μ)²] = σ2 / n`. -/
theorem result_6_11_mean_squared_error_sample_mean_uncorrelated {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {μ σ2 : ℝ}
    (hcov : Pairwise fun i j => cov[X i, X j; P] = 0)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hmean : ∀ i : Fin n, (∫ ω, X i ω ∂P) = μ)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2) :
    (∫ ω, (sampleMean X ω - μ) ^ 2 ∂P) = σ2 / (n : ℝ) := by
  have hmean_bar : (∫ ω, sampleMean X ω ∂P) = μ :=
    theorem_6_1 P hn (fun i => (hL2 i).integrable one_le_two) hmean
  rw [← hmean_bar, ← variance_eq_integral (memLp_sampleMean hL2).aemeasurable]
  exact theorem_6_3_uncorrelated P hn hcov hL2 hvar

/-- PSE Theorem 6.6.
Variance of a linear unbiased estimator: for pairwise uncorrelated `L²(P)`
observations with common variance `σ2` and weights with `∑ i, w i = 1`,
`Var[∑ i, w i * X i; P] = σ2 / n + σ2 * ∑ i, (w i - 1 / n)²`. -/
theorem theorem_6_6_uncorrelated_var_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hcov : Pairwise fun i j => cov[X i, X j; P] = 0)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2)
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) :
    Var[fun ω => ∑ i : Fin n, w i * X i ω; P] =
      σ2 / (n : ℝ) + σ2 * ∑ i : Fin n, (w i - 1 / (n : ℝ)) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hwL2 : ∀ i : Fin n, MemLp (fun ω => w i * X i ω) 2 P :=
    fun i => (hL2 i).const_mul (w i)
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, cov[fun ω => w i * X i ω, fun ω => w j * X j ω; P] = w i ^ 2 * σ2 := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hji => by
        rw [covariance_const_mul_left, covariance_const_mul_right, hcov (Ne.symm hji),
          mul_zero, mul_zero]) (by simp),
      covariance_self (hwL2 i).aemeasurable, variance_const_mul, hvar i]
  have hexp : ∑ i : Fin n, (w i - 1 / (n : ℝ)) ^ 2 = ∑ i : Fin n, w i ^ 2 - 1 / (n : ℝ) := by
    have h1 : ∀ i : Fin n, (w i - 1 / (n : ℝ)) ^ 2 =
        w i ^ 2 - 2 / (n : ℝ) * w i + 1 / (n : ℝ) ^ 2 := fun i => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [variance_fun_sum hwL2]
  simp only [hrow]
  rw [← Finset.sum_mul, hexp]
  ring

/-- PSE Theorem 6.6.
Pairwise-uncorrelated version of the BLUE inequality: for pairwise uncorrelated `L²(P)`
observations with common variance `σ2` and weights with `∑ i, w i = 1`,
`Var[sampleMean X; P] ≤ Var[∑ i, w i * X i; P]`. -/
theorem theorem_6_6_uncorrelated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hcov : Pairwise fun i j => cov[X i, X j; P] = 0)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2)
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) :
    Var[sampleMean X; P] ≤ Var[fun ω => ∑ i : Fin n, w i * X i ω; P] := by
  have hσ_nn : 0 ≤ σ2 := by
    rw [← hvar ⟨0, hn⟩]
    exact variance_nonneg _ _
  rw [theorem_6_3_uncorrelated P hn hcov hL2 hvar,
    theorem_6_6_uncorrelated_var_eq P hn hcov hL2 hvar hw]
  have h : 0 ≤ σ2 * ∑ i : Fin n, (w i - 1 / (n : ℝ)) ^ 2 :=
    mul_nonneg hσ_nn (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

/-- PSE Theorem 6.6.
Uniqueness of the BLUE: for pairwise uncorrelated `L²(P)` observations with common
variance `0 < σ2` and weights with `∑ i, w i = 1`, `Var[sampleMean X; P]` equals
`Var[∑ i, w i * X i; P]` if and only if `w i = 1 / n` for every `i`. -/
theorem theorem_6_6_uncorrelated_eq_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hcov : Pairwise fun i j => cov[X i, X j; P] = 0)
    (hL2 : ∀ i : Fin n, MemLp (X i) 2 P)
    (hvar : ∀ i : Fin n, Var[X i; P] = σ2) (hσ : 0 < σ2)
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) :
    Var[sampleMean X; P] = Var[fun ω => ∑ i : Fin n, w i * X i ω; P] ↔
      ∀ i : Fin n, w i = 1 / (n : ℝ) := by
  rw [theorem_6_3_uncorrelated P hn hcov hL2 hvar,
    theorem_6_6_uncorrelated_var_eq P hn hcov hL2 hvar hw]
  constructor
  · intro h
    have h2 : σ2 * ∑ i : Fin n, (w i - 1 / (n : ℝ)) ^ 2 = 0 := by linarith
    have hsum : ∑ i : Fin n, (w i - 1 / (n : ℝ)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hσ.ne'
      · exact h3
    intro i
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (w j - 1 / (n : ℝ)))).mp hsum i (Finset.mem_univ i)
    have h5 : w i - 1 / (n : ℝ) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h4
    linarith
  · intro h
    simp [h]

/-- PSE Theorem 6.6.
Uniqueness of the BLUE under i.i.d. sampling: if `0 < Var[X i; P]`, then
`Var[sampleMean X; P] = Var[∑ j, w j * X j; P]` if and only if `w j = 1 / n` for every `j`. -/
theorem theorem_6_6_eq_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL2 : MemLp (X i) 2 P) (hσ : 0 < Var[X i; P])
    {w : Fin n → ℝ} (hw : ∑ j : Fin n, w j = 1) :
    Var[sampleMean X; P] = Var[fun ω => ∑ j : Fin n, w j * X j ω; P] ↔
      ∀ j : Fin n, w j = 1 / (n : ℝ) := by
  have hL2' : ∀ j : Fin n, MemLp (X j) 2 P := fun j => (hid i j).memLp_snd hL2
  exact theorem_6_6_uncorrelated_eq_iff P hn
    (fun j k hjk => (hind.indepFun hjk).covariance_eq_zero (hL2' j) (hL2' k))
    hL2' (fun j => (hid j i).variance_eq) hσ hw

/-- PSE Theorem 6.7.
Variance decomposition: under the hypotheses of `theorem_6_7`,
`Var[T] = Var[X] / n + 𝔼[(T - X̄_n)²]` under `P^⊗n`, where `X̄_n` is the sample mean of the
coordinates. -/
theorem theorem_6_7_var_eq_add (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (hP : MemLp id 2 P) {T : (Fin n → ℝ) → ℝ} (hT_meas : Measurable T)
    (hT_unbiased : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
      Integrable T (Measure.pi fun _ : Fin n => Q) ∧
        (∫ x, T x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q)
    (hT_L2 : MemLp T 2 (Measure.pi fun _ : Fin n => P)) :
    Var[T; Measure.pi fun _ : Fin n => P] =
      Var[id; P] / (n : ℝ) +
        ∫ x, (T x - sampleMean (fun i (y : Fin n → ℝ) => y i) x) ^ 2
          ∂Measure.pi fun _ : Fin n => P := by
  set Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => P with hPn
  set Xb : (Fin n → ℝ) → ℝ := sampleMean (fun i (y : Fin n → ℝ) => y i) with hXb
  have hcoord_L2 : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q → ∀ i : Fin n,
      MemLp (fun y : Fin n → ℝ => y i) 2 (Measure.pi fun _ : Fin n => Q) :=
    fun Q _ hQ i => hQ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => Q) i)
  have hXb_meas : Measurable Xb := measurable_sampleMean fun i => measurable_pi_apply i
  have hXb_mean : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
      (∫ x, Xb x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q := by
    intro Q _ hQ
    refine theorem_6_1 _ hn (fun i => (hcoord_L2 Q hQ i).integrable one_le_two) (fun i => ?_)
    exact integral_eval
  have hXb_L2 : MemLp Xb 2 Pn := memLp_sampleMean (hcoord_L2 P hP)
  have hD_L2 : MemLp (fun x => T x - Xb x) 2 Pn := hT_L2.sub hXb_L2
  have hstep : ∀ s : ℝ, Var[id; P] / (n : ℝ) ≤ Var[fun x => Xb x + s * (T x - Xb x); Pn] := by
    intro s
    refine theorem_6_7 P hn hP (hXb_meas.add ((hT_meas.sub hXb_meas).const_mul s))
      (fun Q _ hQ => ?_) (hXb_L2.add (hD_L2.const_mul s))
    have hXbQ : Integrable Xb (Measure.pi fun _ : Fin n => Q) :=
      integrable_sampleMean fun i => (hcoord_L2 Q hQ i).integrable one_le_two
    obtain ⟨hTQ, hTQ_mean⟩ := hT_unbiased Q hQ
    have hDQ : Integrable (fun x => T x - Xb x) (Measure.pi fun _ : Fin n => Q) :=
      hTQ.sub hXbQ
    have hsDQ : Integrable (fun x => s * (T x - Xb x)) (Measure.pi fun _ : Fin n => Q) :=
      hDQ.const_mul s
    refine ⟨hXbQ.add hsDQ, ?_⟩
    rw [integral_add hXbQ hsDQ, integral_const_mul, integral_sub hTQ hXbQ, hTQ_mean,
      hXb_mean Q hQ]
    ring
  have hvar_s : ∀ s : ℝ, Var[fun x => Xb x + s * (T x - Xb x); Pn] =
      Var[Xb; Pn] + 2 * s * cov[Xb, fun x => T x - Xb x; Pn] +
        s ^ 2 * Var[fun x => T x - Xb x; Pn] := by
    intro s
    have h : Var[fun x => Xb x + s * (T x - Xb x); Pn] =
        Var[Xb; Pn] + 2 * cov[Xb, fun x => s * (T x - Xb x); Pn] +
          Var[fun x => s * (T x - Xb x); Pn] :=
      variance_add hXb_L2 (hD_L2.const_mul s)
    rw [h, covariance_const_mul_right, variance_const_mul]
    ring
  have hXb_var : Var[Xb; Pn] = Var[id; P] / (n : ℝ) := by
    have hind : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) => y i) Pn :=
      iIndepFun_pi fun _ => aemeasurable_id
    refine theorem_6_3_pairwise Pn hn (fun _ _ hij => hind.indepFun hij) (hcoord_L2 P hP)
      (fun i => ?_)
    have hmp := measurePreserving_eval (fun _ : Fin n => P) i
    change Var[id ∘ Function.eval i; Pn] = Var[id; P]
    rw [← variance_map measurable_id.aemeasurable (measurable_pi_apply i).aemeasurable,
      hmp.map_eq]
  set c : ℝ := cov[Xb, fun x => T x - Xb x; Pn] with hc
  set d : ℝ := Var[fun x => T x - Xb x; Pn] with hd
  have hd_nn : 0 ≤ d := variance_nonneg _ _
  have hquad : ∀ s : ℝ, 0 ≤ 2 * s * c + s ^ 2 * d := by
    intro s
    have h1 := hstep s
    rw [hvar_s s, hXb_var] at h1
    linarith
  have hc0 : c = 0 := by
    have hd1 : d + 1 ≠ 0 := (by linarith : (0 : ℝ) < d + 1).ne'
    have h2 : (d + 1) ^ 2 * (2 * (-c / (d + 1)) * c + (-c / (d + 1)) ^ 2 * d) =
        -(c ^ 2 * (d + 2)) := by
      field_simp
      ring
    have h3 : 0 ≤ (d + 1) ^ 2 * (2 * (-c / (d + 1)) * c + (-c / (d + 1)) ^ 2 * d) :=
      mul_nonneg (sq_nonneg _) (hquad _)
    rw [h2] at h3
    have hc2 : c ^ 2 = 0 := by nlinarith [mul_nonneg (sq_nonneg c) hd_nn, sq_nonneg c]
    exact pow_eq_zero_iff two_ne_zero |>.mp hc2
  have hT_eq : Var[T; Pn] = Var[Xb; Pn] + 2 * 1 * c + 1 ^ 2 * d := by
    rw [← hvar_s 1]
    congr 1
    ext x
    ring
  have hT_mean : (∫ x, T x ∂Pn) = ∫ u, u ∂P := (hT_unbiased P hP).2
  have hXbP : (∫ x, Xb x ∂Pn) = ∫ u, u ∂P := hXb_mean P hP
  have hD_mean : (∫ x, (T x - Xb x) ∂Pn) = 0 := by
    rw [integral_sub (hT_L2.integrable one_le_two) (hXb_L2.integrable one_le_two), hT_mean,
      hXbP, sub_self]
  have hd_eq : d = ∫ x, (T x - Xb x) ^ 2 ∂Pn := by
    rw [hd, variance_eq_integral hD_L2.aemeasurable, hD_mean]
    simp
  rw [hT_eq, hXb_var, hc0, ← hd_eq]
  ring

/-- PSE Theorem 6.7.
Equality case: under the hypotheses of `theorem_6_7`, `Var[T] = Var[X] / n` under
`P^⊗n` if and only if `T = X̄_n` `P^⊗n`-almost surely. -/
theorem theorem_6_7_eq_iff (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (hP : MemLp id 2 P) {T : (Fin n → ℝ) → ℝ} (hT_meas : Measurable T)
    (hT_unbiased : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
      Integrable T (Measure.pi fun _ : Fin n => Q) ∧
        (∫ x, T x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q)
    (hT_L2 : MemLp T 2 (Measure.pi fun _ : Fin n => P)) :
    Var[T; Measure.pi fun _ : Fin n => P] = Var[id; P] / (n : ℝ) ↔
      T =ᵐ[Measure.pi fun _ : Fin n => P] sampleMean (fun i (y : Fin n → ℝ) => y i) := by
  rw [theorem_6_7_var_eq_add P hn hP hT_meas hT_unbiased hT_L2]
  have hXb_L2 : MemLp (sampleMean (fun i (y : Fin n → ℝ) => y i)) 2
      (Measure.pi fun _ : Fin n => P) :=
    memLp_sampleMean fun i =>
      hP.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hsq_int : Integrable
      (fun x => (T x - sampleMean (fun i (y : Fin n → ℝ) => y i) x) ^ 2)
      (Measure.pi fun _ : Fin n => P) :=
    (hT_L2.sub hXb_L2).integrable_sq
  have hnn : 0 ≤ fun x => (T x - sampleMean (fun i (y : Fin n → ℝ) => y i) x) ^ 2 :=
    fun x => sq_nonneg _
  rw [add_eq_left, integral_eq_zero_iff_of_nonneg hnn hsq_int]
  constructor
  · intro h
    filter_upwards [h] with x hx
    have hx' : (T x - sampleMean (fun i (y : Fin n → ℝ) => y i) x) ^ 2 = 0 := hx
    have h0 : T x - sampleMean (fun i (y : Fin n → ℝ) => y i) x = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp hx'
    linarith
  · intro h
    filter_upwards [h] with x hx
    simp [hx]

end Hansen_PSE.Ch06
