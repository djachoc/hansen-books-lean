import Hansen_PSE.Ch05.MultivariateNormal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Chapter 16: Deterministic Laplace Core for Bernstein-von Mises (`Theorem 16.2` & `Theorem 16.3`).

Provides the deterministic calculus, affine recentering change-of-variables, multivariate Gaussian
precision moments, 1D integral-remainder Taylor bounds, and Dominated Convergence / exponential
tail estimates powering `theorem_16_2` and `theorem_16_3`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace Hansen_PSE.Ch16

/-! ### 1. Core Definitions: Hessian Matrix, Posterior Density, and Recentered Density -/

/-- PSE Theorem 16.2. Coordinate `k × k` Hessian matrix of `g : EuclideanSpace ℝ (Fin k) → ℝ` at
`θ`, evaluated on the standard orthonormal basis vectors `EuclideanSpace.single i 1`. -/
def hessianMatrix {k : ℕ} (g : EuclideanSpace ℝ (Fin k) → ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ g) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- PSE Theorem 16.2. Sample likelihood `∏_{i < n} f θ (X i ω)` of size `n` at parameter `θ`. -/
def sampleLikelihood {k : ℕ} {𝒳 Ω : Type*}
    (f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i ∈ Finset.range n, f θ (X i ω)

/-- PSE Theorem 16.2. Sample log-likelihood `∑_{i < n} log(f θ (X i ω))` of size `n` at `θ`. -/
def sampleLogLikelihood {k : ℕ} {𝒳 Ω : Type*}
    (f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (f θ (X i ω))

/-- PSE Theorem 16.2. When `f θ x > 0` for all `θ ∈ Θ` and `x`, the sample likelihood equals
`exp(sampleLogLikelihood f X n ω θ)`. -/
lemma sampleLikelihood_eq_exp {k : ℕ} {𝒳 Ω : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ}
    (hf_pos : ∀ θ ∈ Θ, ∀ x : 𝒳, 0 < f θ x)
    (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ) :
    sampleLikelihood f X n ω θ = Real.exp (sampleLogLikelihood f X n ω θ) := by
  unfold sampleLikelihood sampleLogLikelihood
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Real.exp_log (hf_pos θ hθ (X i ω))).symm

/-- PSE Theorem 16.2. Marginal likelihood (evidence) `m_n(ω) = ∫_{θ ∈ Θ} L_n(θ) prior(θ) dθ`. -/
def marginalLikelihood {k : ℕ} {𝒳 Ω : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ)
    (prior : EuclideanSpace ℝ (Fin k) → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ θ in Θ, sampleLikelihood f X n ω θ * prior θ

/-- PSE Theorem 16.2. Normalized Lebesgue posterior density `π(θ | X_1, …, X_n)` supported on `Θ`. -/
def posteriorDensity {k : ℕ} {𝒳 Ω : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ)
    (prior : EuclideanSpace ℝ (Fin k) → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if θ ∈ Θ then sampleLikelihood f X n ω θ * prior θ / marginalLikelihood Θ f prior X n ω else 0

/-- PSE Theorem 16.2. Properly Jacobian-normalized recentered posterior density
`π*(ζ | X) = n^(-k/2) * π(θ̂_n - n^(-1/2) • ζ | X)` of `ζ = √n • (θ̂_n - θ)`. -/
def recenteredPosteriorDensity {k : ℕ} {𝒳 Ω : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ)
    (prior : EuclideanSpace ℝ (Fin k) → ℝ) (X : ℕ → Ω → 𝒳)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω)
    (ζ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (n : ℝ) ^ (-(k : ℝ) / 2) *
    posteriorDensity Θ f prior X n ω (θ_hat n ω - (Real.sqrt n)⁻¹ • ζ)

/-- PSE Theorem 16.3. Posterior mean vector `θ̂_Bayes = ∫ θ · π(θ | X) dθ` in `ℝ^k`. -/
def posteriorMeanVec {k : ℕ} {𝒳 Ω : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ)
    (prior : EuclideanSpace ℝ (Fin k) → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  ∫ θ, posteriorDensity Θ f prior X n ω θ • θ

/-! ### 2. Affine Recentering Change of Variables on `EuclideanSpace ℝ (Fin k)` -/

/-- PSE Theorem 16.2. Affine recentering homeomorphism `w ↦ a - (√n)⁻¹ • w` on `ℝ^k`. -/
def recenterHomeomorph {k : ℕ} {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin k)) :
    Homeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) where
  toFun w := a - (Real.sqrt n)⁻¹ • w
  invFun θ := Real.sqrt n • (a - θ)
  left_inv w := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    ext i
    simp [smul_smul, hsq_ne]
  right_inv θ := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    simp [smul_smul, inv_mul_cancel₀ hsq_ne]
  continuous_toFun := continuous_const.sub
    ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin k) => (Real.sqrt n)⁻¹).smul
      continuous_id)
  continuous_invFun :=
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin k) => Real.sqrt n).smul
      (continuous_const.sub continuous_id)

/-- PSE Theorem 16.2. Lebesgue Jacobian under `recenterHomeomorph`: pushing `volume` on `ℝ^k`
forward by `w ↦ a - (√n)⁻¹ • w` scales `volume` by `n^(k/2)`. -/
lemma map_recenter_volume {k : ℕ} {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin k)) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))).map (recenterHomeomorph hn a) =
      ENNReal.ofReal ((n : ℝ) ^ ((k : ℝ) / 2)) •
        (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set c : ℝ := -(Real.sqrt n)⁻¹
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hsq_pos.ne')
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := c • LinearMap.id
  have hdet_L : LinearMap.det L = c ^ k := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hdet_ne : LinearMap.det L ≠ 0 := by
    rw [hdet_L]
    exact pow_ne_zero k hc_ne
  have habs_inv : |(LinearMap.det L)⁻¹| = (n : ℝ) ^ ((k : ℝ) / 2) := by
    rw [hdet_L, abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos hsq_pos, inv_pow, inv_inv,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hcomp : (recenterHomeomorph hn a : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) =
      (fun y => a + y) ∘ L := by
    ext w i
    simp [recenterHomeomorph, L, c]
    ring
  have hL_meas : Measurable L :=
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).measurable
  rw [hcomp, ← Measure.map_map (measurable_const_add a) hL_meas,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    habs_inv, Measure.map_smul _ (measurable_const_add a).aemeasurable,
    map_add_left_eq_self]

/-- PSE Theorem 16.2. Change-of-variables identity `∫ θ, g θ = n^(-k/2) • ∫ w, g (a - (√n)⁻¹ • w)`. -/
lemma integral_recenter_eq {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → F) :
    (∫ θ, g θ) = (n : ℝ) ^ (-(k : ℝ) / 2) • ∫ w, g (a - (Real.sqrt n)⁻¹ • w) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow_pos : 0 < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  let e := (recenterHomeomorph hn a).toMeasurableEquiv
  have hmap := map_recenter_volume hn a
  have hint_eq : ∫ θ, g θ ∂(Measure.map e volume) = ∫ w, g (a - (Real.sqrt n)⁻¹ • w) := by
    simpa [e, recenterHomeomorph] using integral_map_equiv (μ := volume) e g
  change ∫ θ, g θ ∂(Measure.map (recenterHomeomorph hn a) volume) = _ at hint_eq
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hpow_pos.le] at hint_eq
  rw [← hint_eq, smul_smul, show -(k : ℝ) / 2 = -((k : ℝ) / 2) from neg_div _ _,
    Real.rpow_neg hn_pos.le, inv_mul_cancel₀ hpow_pos.ne', one_smul]

/-- PSE Theorem 16.2. Integrability equivalence under `w ↦ a - (√n)⁻¹ • w`. -/
lemma integrable_recenter_iff {k : ℕ} {F : Type*} [NormedAddCommGroup F]
    {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → F) :
    Integrable (fun w => g (a - (Real.sqrt n)⁻¹ • w)) volume ↔ Integrable g volume := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow_pos : 0 < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  let e := (recenterHomeomorph hn a).toMeasurableEquiv
  have hemb := e.measurableEmbedding
  have hmap := map_recenter_volume hn a
  have hiff1 : Integrable (fun w => g (a - (Real.sqrt n)⁻¹ • w)) volume ↔
      Integrable g (Measure.map e volume) := by
    simpa [Function.comp_def, e, recenterHomeomorph] using
      (hemb.integrable_map_iff (μ := volume) (g := g)).symm
  calc
    Integrable (fun w => g (a - (Real.sqrt n)⁻¹ • w)) volume
      ↔ Integrable g (Measure.map e volume) := hiff1
    _ ↔ Integrable g (ENNReal.ofReal ((n : ℝ) ^ ((k : ℝ) / 2)) • volume) := by
        change Integrable g (Measure.map (recenterHomeomorph hn a) volume) ↔ _
        rw [hmap]
    _ ↔ Integrable g volume :=
        integrable_smul_measure (ENNReal.ofReal_pos.mpr hpow_pos).ne' ENNReal.ofReal_ne_top

/-- PSE Theorem 16.2. With the corrected Jacobian factor `n^(-k/2)`, `recenteredPosteriorDensity`
integrates to `1` over `ℝ^k` whenever `marginalLikelihood Θ f prior X n ω > 0`. -/
theorem integral_recenteredPosteriorDensity_eq_one {k : ℕ} {𝒳 Ω : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_meas : MeasurableSet Θ)
    {f : EuclideanSpace ℝ (Fin k) → 𝒳 → ℝ}
    {prior : EuclideanSpace ℝ (Fin k) → ℝ}
    {X : ℕ → Ω → 𝒳} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hm_pos : 0 < marginalLikelihood Θ f prior X n ω) :
    ∫ ζ, recenteredPosteriorDensity Θ f prior X θ_hat n ω ζ = 1 := by
  unfold recenteredPosteriorDensity
  rw [integral_const_mul]
  have hrec := (integral_recenter_eq hn (θ_hat n ω)
    (posteriorDensity Θ f prior X n ω)).symm
  simp only [smul_eq_mul] at hrec
  rw [hrec]
  unfold posteriorDensity
  have hind_eq : (fun θ : EuclideanSpace ℝ (Fin k) =>
      if θ ∈ Θ then sampleLikelihood f X n ω θ * prior θ / marginalLikelihood Θ f prior X n ω
      else 0) =
      Θ.indicator (fun θ => sampleLikelihood f X n ω θ * prior θ / marginalLikelihood Θ f prior X n ω) := by
    ext θ; by_cases hθ : θ ∈ Θ <;> simp [hθ]
  rw [hind_eq, integral_indicator hΘ_meas, integral_div]
  exact div_self hm_pos.ne'

/-! ### 3. Rayleigh Bounds and Multivariate Gaussian Integrals -/

/-- PSE Theorem 16.2. Uniform positive Rayleigh lower bound `c * ‖w‖² ≤ wᵀ I w` (`c > 0`) for any
positive-definite `k × k` matrix `I`. -/
lemma posDef_rayleigh_lower_bound {k : ℕ} {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : EuclideanSpace ℝ (Fin k),
      c * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ I *ᵥ w.ofLp := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun w => ?_⟩
    have hw0 : w = 0 := Subsingleton.elim _ _
    subst hw0
    simp
  · let S : Set (EuclideanSpace ℝ (Fin k)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp [S]⟩
    let q : EuclideanSpace ℝ (Fin k) → ℝ :=
      fun u => ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) I u⟫
    have hq_eq : ∀ u : EuclideanSpace ℝ (Fin k), q u = u.ofLp ⬝ᵥ I *ᵥ u.ofLp :=
      fun u => Matrix.inner_toEuclideanCLM I u u
    have hq_cont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) I).continuous
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have : u₀ = 0 := by ext i; exact congrFun h0 i
      rw [this, norm_zero] at hu₀_norm
      norm_num at hu₀_norm
    have hc_pos : 0 < q u₀ := by
      rw [hq_eq]
      exact hI.dotProduct_mulVec_pos hu₀_ne
    refine ⟨q u₀, hc_pos, fun w => ?_⟩
    rw [← hq_eq]
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp [q]
    · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : EuclideanSpace ℝ (Fin k) := ‖w‖⁻¹ • w
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hnw_pos.ne']
      have hmin : q u₀ ≤ q u := hu₀_min hu_mem
      have hqu : q u = (‖w‖ ^ 2)⁻¹ * q w := by
        dsimp [q, u]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hnw_pos.ne']
      rw [hqu] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖w‖)
      calc
        q u₀ * ‖w‖ ^ 2 ≤ (‖w‖ ^ 2)⁻¹ * q w * ‖w‖ ^ 2 := hmul
        _ = q w := by field_simp [hnw_pos.ne']

/-- PSE Theorem 16.2. Quadratic-form bound `|wᵀ M w| ≤ ‖M‖ * ‖w‖²` in `L2Operator` norm. -/
lemma abs_dotProduct_mulVec_le_opNorm {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    |w.ofLp ⬝ᵥ M *ᵥ w.ofLp| ≤ ‖M‖ * ‖w‖ ^ 2 := by
  rw [← Matrix.inner_toEuclideanCLM M w w]
  calc
    |⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) M w⟫|
      ≤ ‖w‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm w) (norm_nonneg w)
    _ = ‖M‖ * ‖w‖ ^ 2 := by
      rw [Matrix.cstar_norm_def]
      ring

/-- PSE Theorem 16.2. Normalization and odd-first-moment identity for the Gaussian precision kernel
`exp(-wᵀ I w / 2)` on `ℝ^k`: its integral equals `(2π)^(k/2) (det I)^(-1/2)` and its vector-weighted
first moment equals `0`. -/
lemma gaussian_precision_integral {k : ℕ} {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef) :
    Integrable (fun w : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) volume ∧
    (∫ w : EuclideanSpace ℝ (Fin k), Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) =
      (2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2) ∧
    (∫ w : EuclideanSpace ℝ (Fin k),
      Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2) • w) = 0 := by
  classical
  have hS : (I⁻¹).PosDef := hI.inv
  have hIdet_pos : 0 < I.det := hI.det_pos
  have hIdet_unit : IsUnit I.det := isUnit_iff_ne_zero.mpr hIdet_pos.ne'
  have hinv_inv : (I⁻¹)⁻¹ = I := Matrix.nonsing_inv_nonsing_inv I hIdet_unit
  have hdet_inv : (I⁻¹).det ^ (-(1 : ℝ) / 2) = I.det ^ ((1 : ℝ) / 2) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.inv_rpow hIdet_pos.le, ← Real.rpow_neg hIdet_pos.le]
    congr 1; ring
  have hdens := Hansen_PSE.Ch05.theorem_5_11 (0 : EuclideanSpace ℝ (Fin k)) hS
  set C : ℝ := (2 * Real.pi) ^ (-(k : ℝ) / 2) * I.det ^ ((1 : ℝ) / 2)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hIdet_pos _)
  have hprob : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) I⁻¹) univ = 1 :=
    measure_univ
  rw [hdens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
  have hcongr_l : (∫⁻ x : EuclideanSpace ℝ (Fin k),
      ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) * (I⁻¹).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-((x - 0).ofLp ⬝ᵥ (I⁻¹)⁻¹ *ᵥ (x - 0).ofLp) / 2))) =
      ∫⁻ x : EuclideanSpace ℝ (Fin k),
        ENNReal.ofReal (C * Real.exp (-(x.ofLp ⬝ᵥ I *ᵥ x.ofLp) / 2)) := by
    refine lintegral_congr fun x => ?_
    rw [sub_zero, hinv_inv, hdet_inv]
  rw [hcongr_l] at hprob
  have hmeas_exp : Measurable (fun w : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) := by
    have hq_cont : Continuous (fun w : EuclideanSpace ℝ (Fin k) => w.ofLp ⬝ᵥ I *ᵥ w.ofLp) := by
      simp_rw [← Matrix.inner_toEuclideanCLM I]
      exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) I).continuous
    exact Real.measurable_exp.comp ((hq_cont.neg).div_const 2).measurable
  have hint_C : Integrable (fun w : EuclideanSpace ℝ (Fin k) =>
      C * Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) volume := by
    refine ⟨(hmeas_exp.const_mul C).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity), hprob]
    exact ENNReal.one_lt_top
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) volume := by
    have := hint_C.const_mul C⁻¹
    refine this.congr (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
  have hval_C : ∫ w : EuclideanSpace ℝ (Fin k),
      C * Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2) = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_C (ae_of_all _ fun _ => by positivity)
    rw [hprob, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ => by positivity) zero_le_one).mp h1
  rw [integral_const_mul] at hval_C
  have hval : ∫ w : EuclideanSpace ℝ (Fin k), Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2) =
      (2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2) := by
    have hinvC : C⁻¹ = (2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2) := by
      dsimp [C]
      rw [mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi),
        ← Real.rpow_neg hIdet_pos.le,
        show -(-(k : ℝ) / 2) = (k : ℝ) / 2 from by ring, neg_div]
    calc
      ∫ w : EuclideanSpace ℝ (Fin k), Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)
        = C⁻¹ * (C * ∫ w : EuclideanSpace ℝ (Fin k), Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
      _ = C⁻¹ := by rw [hval_C, mul_one]
      _ = (2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2) := hinvC
  have hodd : (∫ w : EuclideanSpace ℝ (Fin k),
      Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2) • w) = 0 := by
    let F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
      fun w => Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2) • w
    have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        volume volume := Measure.measurePreserving_neg volume
    have heq_neg : ∫ w, F w = -∫ w, F w := by
      calc
        ∫ w, F w = ∫ w, F (-w) :=
          (hmp.integral_comp (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin k))).measurableEmbedding F).symm
        _ = ∫ w, -(F w) := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          dsimp [F]
          have hq_even : (-w.ofLp) ⬝ᵥ I *ᵥ (-w.ofLp) = w.ofLp ⬝ᵥ I *ᵥ w.ofLp := by
            rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
          rw [hq_even, smul_neg]
        _ = -∫ w, F w := integral_neg F
    have h2 : (2 : ℝ) • ∫ w, F w = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr heq_neg
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ⟨hint, hval, hodd⟩

/-- PSE Theorem 16.3. Integrability of the isotropic Gaussian envelopes `exp(-α ‖w‖²)` and
`‖w‖ * exp(-α ‖w‖²)` on `ℝ^k` for `α > 0`. -/
lemma integrable_exp_neg_mul_norm_sq {k : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun w : EuclideanSpace ℝ (Fin k) => Real.exp (-α * ‖w‖ ^ 2)) volume ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin k) => ‖w‖ * Real.exp (-α * ‖w‖ ^ 2)) volume := by
  classical
  have hdot_norm : ∀ w : EuclideanSpace ℝ (Fin k), w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
    intro w
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  have hI : ((2 * α) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity : 0 < 2 * α)
  have h1 := (gaussian_precision_integral hI).1
  have h1_eq : (fun w : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(w.ofLp ⬝ᵥ ((2 * α) • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ w.ofLp) / 2)) =
      fun w => Real.exp (-α * ‖w‖ ^ 2) := by
    ext w
    congr 1
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot_norm w]
    ring
  rw [h1_eq] at h1
  refine ⟨h1, ?_⟩
  have hI_half : (α • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hα
  have h_half := (gaussian_precision_integral hI_half).1
  have h_half_eq : (fun w : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(w.ofLp ⬝ᵥ (α • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ w.ofLp) / 2)) =
      fun w => Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
    ext w
    congr 1
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot_norm w]
    ring
  rw [h_half_eq] at h_half
  set c : ℝ := (2 * Real.sqrt (α / 2))⁻¹
  have hsq_pos : 0 < Real.sqrt (α / 2) := Real.sqrt_pos.mpr (by positivity)
  refine (h_half.const_mul c).mono' ?_ (ae_of_all _ fun w => ?_)
  · exact (continuous_norm.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hquad : 2 * Real.sqrt (α / 2) * ‖w‖ ≤ Real.exp ((α / 2) * ‖w‖ ^ 2) := by
      calc
        2 * Real.sqrt (α / 2) * ‖w‖
          ≤ (Real.sqrt (α / 2) * ‖w‖) ^ 2 + 1 := by
            nlinarith [sq_nonneg (Real.sqrt (α / 2) * ‖w‖ - 1)]
        _ = (α / 2) * ‖w‖ ^ 2 + 1 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ Real.exp ((α / 2) * ‖w‖ ^ 2) := Real.add_one_le_exp _
    have hle : ‖w‖ ≤ c * Real.exp ((α / 2) * ‖w‖ ^ 2) := by
      dsimp [c]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    calc
      ‖w‖ * Real.exp (-α * ‖w‖ ^ 2)
        ≤ (c * Real.exp ((α / 2) * ‖w‖ ^ 2)) * Real.exp (-α * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = c * Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring

/-! ### 4. Hessian Bilinear Representation and 1D Mean-Value Taylor Bounds -/

/-- PSE Theorem 16.2. Bilinear action of the second Fréchet derivative `fderiv ℝ (fderiv ℝ g) θ`
equals `uᵀ (hessianMatrix g θ) v`. -/
lemma fderiv_two_eq_dotProduct_hessianMatrix {k : ℕ}
    (g : EuclideanSpace ℝ (Fin k) → ℝ) (θ u v : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fderiv ℝ g) θ u v = u.ofLp ⬝ᵥ hessianMatrix g θ *ᵥ v.ofLp := by
  let L := fderiv ℝ (fderiv ℝ g) θ
  have hu : u = ∑ i : Fin k, u i • EuclideanSpace.single i 1 := by
    ext j; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin k, v j • EuclideanSpace.single j 1 := by
    ext i; simp [Pi.single_apply]
  change L u v = _
  conv_lhs => rw [hu]
  rw [map_sum, _root_.sum_apply]
  simp only [dotProduct, mulVec, hessianMatrix, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, _root_.smul_apply, smul_eq_mul]
  congr 1
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm (v.ofLp j)]

/-- PSE Theorem 16.2. Second-order Taylor remainder bound at a critical point `fderiv ℝ g a = 0`
along `[a, a + v] ⊆ U`: if `|vᵀ (hessianMatrix g (a + t • v) + Q_mat) v| ≤ M` for `t ∈ [0, 1]`,
then `|(g(a + v) - g(a)) - (-1/2) vᵀ Q_mat v| ≤ M`. -/
lemma taylor_quad_bound_at_critical {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg : ContDiffOn ℝ 2 g U)
    {a v : EuclideanSpace ℝ (Fin k)} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t • v ∈ U)
    (hcrit : fderiv ℝ g a = 0)
    (Q_mat : Matrix (Fin k) (Fin k) ℝ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      |v.ofLp ⬝ᵥ (hessianMatrix g (a + t • v) + Q_mat) *ᵥ v.ofLp| ≤ M) :
    |(g (a + v) - g a) - (-(1 / 2) * (v.ofLp ⬝ᵥ Q_mat *ᵥ v.ofLp))| ≤ M := by
  set q : ℝ := v.ofLp ⬝ᵥ Q_mat *ᵥ v.ofLp
  let ψ : ℝ → ℝ := fun t => g (a + t • v) - g a + (q / 2) * t ^ 2
  let ψ₁ : ℝ → ℝ := fun t => fderiv ℝ g (a + t • v) v + q * t
  let ψ₂ : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ g) (a + t • v) v v + q
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => a + s • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ₁ t) t := by
    intro t ht
    have hcd : ContDiffAt ℝ 2 g (a + t • v) := hg.contDiffAt (hU_open.mem_nhds (hseg t ht))
    have h1 : HasDerivAt (fun s : ℝ => g (a + s • v)) (fderiv ℝ g (a + t • v) v) t :=
      (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun s : ℝ => (q / 2) * s ^ 2) (q * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      have hp' : HasDerivAt (fun s : ℝ => (q / 2) * s ^ 2) ((q / 2) * (2 * t ^ (2 - 1))) t :=
        hp.const_mul (q / 2)
      convert hp' using 1
      ring
    exact (h1.sub_const (g a)).add h2
  have hψ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ₁ (ψ₂ t) t := by
    intro t ht
    have hcd : ContDiffAt ℝ 2 g (a + t • v) := hg.contDiffAt (hU_open.mem_nhds (hseg t ht))
    have hf2 : DifferentiableAt ℝ (fderiv ℝ g) (a + t • v) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let ev_v : (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have h_fd : HasDerivAt (fun s : ℝ => fderiv ℝ g (a + s • v))
        (fderiv ℝ (fderiv ℝ g) (a + t • v) v) t :=
      hf2.hasFDerivAt.comp_hasDerivAt t (hline t)
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (a + s • v) v)
        (fderiv ℝ (fderiv ℝ g) (a + t • v) v v) t :=
      ev_v.hasFDerivAt.comp_hasDerivAt t h_fd
    have h2 : HasDerivAt (fun s : ℝ => q * s) q t := by
      simpa using (hasDerivAt_id t).const_mul q
    exact h1.add h2
  have hψ₂_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ₂ t‖ ≤ M := by
    intro t ht
    rw [Real.norm_eq_abs]
    dsimp [ψ₂, q]
    rw [fderiv_two_eq_dotProduct_hessianMatrix]
    have hadd_mat : v.ofLp ⬝ᵥ hessianMatrix g (a + t • v) *ᵥ v.ofLp + v.ofLp ⬝ᵥ Q_mat *ᵥ v.ofLp =
        v.ofLp ⬝ᵥ (hessianMatrix g (a + t • v) + Q_mat) *ᵥ v.ofLp := by
      rw [Matrix.add_mulVec, dotProduct_add]
    rw [hadd_mat]
    exact hbd t ht
  have hψ₁_0 : ψ₁ 0 = 0 := by
    dsimp [ψ₁]
    rw [zero_smul, add_zero, hcrit, _root_.zero_apply, mul_zero, add_zero]
  have hψ₁_bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖ψ₁ t‖ ≤ M := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hseg_t := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := 1)
      (fun s hs => (hψ₁_deriv s hs).hasDerivWithinAt)
      (fun s hs => hψ₂_bd s (Ico_subset_Icc_self hs))
      t ht_Icc
    rw [hψ₁_0, sub_zero, sub_zero] at hseg_t
    exact hseg_t.trans (mul_le_of_le_one_right hM_nn ht_Icc.2)
  have hfinal := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hψ_deriv t ht).hasDerivWithinAt) hψ₁_bd
  have hψ_0 : ψ 0 = 0 := by simp [ψ]
  have hψ_1 : ψ 1 = (g (a + v) - g a) - (-(1 / 2) * q) := by
    dsimp [ψ]
    rw [one_smul]
    ring
  rw [hψ_1, hψ_0, sub_zero, Real.norm_eq_abs] at hfinal
  exact hfinal

/-- PSE Theorem 16.3. Score mean-value linearization bound at a critical point
`fderiv ℝ g (θ₀ + d) = 0`: if `‖hessianMatrix g (θ₀ + t • d) + I‖ ≤ η` along `[0, 1]` for symmetric
`I`, then `‖I d - gradient g θ₀‖ ≤ η * ‖d‖`. -/
lemma score_mvt_bound_at_critical {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg : ContDiffOn ℝ 2 g U)
    {θ₀ d : EuclideanSpace ℝ (Fin k)} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, θ₀ + t • d ∈ U)
    (hcrit : fderiv ℝ g (θ₀ + d) = 0)
    {I : Matrix (Fin k) (Fin k) ℝ} (hI_sym : Iᵀ = I)
    {η : ℝ} (hη_nn : 0 ≤ η)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖hessianMatrix g (θ₀ + t • d) + I‖ ≤ η) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I d - gradient g θ₀‖ ≤ η * ‖d‖ := by
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
  let Φ : ℝ → (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :=
    fun t => fderiv ℝ g (θ₀ + t • d) +
      t • D (Matrix.toEuclideanCLM (𝕜 := ℝ) I d)
  let Φ' : ℝ → (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :=
    fun t => fderiv ℝ (fderiv ℝ g) (θ₀ + t • d) d +
      D (Matrix.toEuclideanCLM (𝕜 := ℝ) I d)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => θ₀ + s • d) d t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const d).const_add θ₀
  have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hcd : ContDiffAt ℝ 2 g (θ₀ + t • d) := hg.contDiffAt (hU_open.mem_nhds (hseg t ht))
    have hf2 : DifferentiableAt ℝ (fderiv ℝ g) (θ₀ + t • d) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (θ₀ + s • d))
        (fderiv ℝ (fderiv ℝ g) (θ₀ + t • d) d) t :=
      hf2.hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun s : ℝ => s • D (Matrix.toEuclideanCLM (𝕜 := ℝ) I d))
        (D (Matrix.toEuclideanCLM (𝕜 := ℝ) I d)) t := by
      simpa using (hasDerivAt_id t).smul_const (D (Matrix.toEuclideanCLM (𝕜 := ℝ) I d))
    exact h1.add h2
  have hΦ'_bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖Φ' t‖ ≤ η * ‖d‖ := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hη_nn (norm_nonneg d)) fun u => ?_
    dsimp [Φ', D]
    rw [_root_.add_apply, fderiv_two_eq_dotProduct_hessianMatrix,
      InnerProductSpace.toDual_apply_apply]
    have hId : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) I d, u⟫ = d.ofLp ⬝ᵥ I *ᵥ u.ofLp := by
      have hv : u.ofLp ᵥ* I = I *ᵥ u.ofLp := by
        conv_lhs => rw [← hI_sym]
        exact Matrix.vecMul_transpose I u.ofLp
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM, dotProduct_mulVec, hv, dotProduct_comm]
    rw [hId]
    have hcomb : d.ofLp ⬝ᵥ hessianMatrix g (θ₀ + t • d) *ᵥ u.ofLp + d.ofLp ⬝ᵥ I *ᵥ u.ofLp =
        ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + I) u⟫ := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, Matrix.inner_toEuclideanCLM]
    rw [hcomb]
    calc
      |⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + I) u⟫|
        ≤ ‖d‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + I) u‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖d‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + I)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) _).le_opNorm u) (norm_nonneg d)
      _ = ‖hessianMatrix g (θ₀ + t • d) + I‖ * ‖d‖ * ‖u‖ := by
          rw [Matrix.cstar_norm_def]; ring
      _ ≤ η * ‖d‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hbd t ht_Icc) (norm_nonneg d)) (norm_nonneg u)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hΦ_deriv t ht).hasDerivWithinAt) hΦ'_bd
  have hΦ0 : Φ 0 = D (gradient g θ₀) := by
    dsimp [Φ, D, gradient]
    rw [zero_smul, add_zero, zero_smul, add_zero, (InnerProductSpace.toDual ℝ _).apply_symm_apply]
  have hΦ1 : Φ 1 = D (Matrix.toEuclideanCLM (𝕜 := ℝ) I d) := by
    dsimp [Φ]
    rw [one_smul, hcrit, zero_add, one_smul]
  rw [hΦ1, hΦ0, ← map_sub, D.norm_map] at hmvt
  exact hmvt

/-! ### 5. Algebraic Recentering Identities for Likelihood Ratios and Posterior Mean -/

/-- PSE Theorem 16.2. Exact finite-sample cancellation of `exp(ℓ a)` and `n^(-k/2)` in the
recentered posterior density `n^(-k/2) * post_pdf(a - (√n)⁻¹ • ζ) = u(ζ) / ∫ u` and the centered
posterior mean `√n • (θ̂_Bayes - a) = -(∫ u)⁻¹ • ∫ w • u(w)`. -/
lemma recenter_ratio_and_mean_eq {k : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_compact : IsCompact Θ)
    {L ℓ prior : EuclideanSpace ℝ (Fin k) → ℝ}
    (hL_exp : ∀ θ ∈ Θ, L θ = Real.exp (ℓ θ))
    (hL_cont : ContinuousOn ℓ Θ)
    (hprior_int : IntegrableOn prior Θ volume)
    {n : ℕ} (hn : 1 ≤ n) {a : EuclideanSpace ℝ (Fin k)} :
    let u : EuclideanSpace ℝ (Fin k) → ℝ := fun w =>
      if a - (Real.sqrt n)⁻¹ • w ∈ Θ then
        Real.exp (ℓ (a - (Real.sqrt n)⁻¹ • w) - ℓ a) * prior (a - (Real.sqrt n)⁻¹ • w)
      else 0
    let m_n : ℝ := ∫ θ in Θ, L θ * prior θ
    let post_pdf : EuclideanSpace ℝ (Fin k) → ℝ := fun θ =>
      if θ ∈ Θ then L θ * prior θ / m_n else 0
    0 < ∫ w, u w →
      0 < m_n ∧
      (∀ ζ : EuclideanSpace ℝ (Fin k),
        (n : ℝ) ^ (-(k : ℝ) / 2) * post_pdf (a - (Real.sqrt n)⁻¹ • ζ) =
          u ζ / ∫ w, u w) ∧
      (Real.sqrt n • ((∫ θ, post_pdf θ • θ) - a) =
        -((∫ w, u w)⁻¹ • ∫ w, u w • w)) := by
  intro u m_n post_pdf hu_pos
  have hΘ_meas : MeasurableSet Θ := hΘ_compact.isClosed.measurableSet
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hpow_pos : 0 < (n : ℝ) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hexp_cont : ContinuousOn (fun θ => Real.exp (ℓ θ)) Θ :=
    Real.continuous_exp.comp_continuousOn hL_cont
  obtain ⟨M₁, hM₁⟩ := hΘ_compact.exists_bound_of_continuousOn hexp_cont
  have hLp_int_on : IntegrableOn (fun θ => L θ * prior θ) Θ volume := by
    have hexp_int : IntegrableOn (fun θ => Real.exp (ℓ θ) * prior θ) Θ volume := by
      refine (hprior_int.norm.const_mul (max M₁ 0)).mono' ?_ ?_
      · exact (hexp_cont.aestronglyMeasurable hΘ_meas).mul hprior_int.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hΘ_meas] with θ hθ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM₁ θ hθ).trans (le_max_left _ _)) (norm_nonneg _)
    exact hexp_int.congr_fun (fun θ hθ => by rw [hL_exp θ hθ]) hΘ_meas
  obtain ⟨M₂, hM₂⟩ := hΘ_compact.exists_bound_of_continuousOn
    (hexp_cont.smul continuousOn_id)
  have hLpθ_int_on : IntegrableOn (fun θ => (L θ * prior θ) • θ) Θ volume := by
    have hexpθ_int : IntegrableOn (fun θ => (Real.exp (ℓ θ) * prior θ) • θ) Θ volume := by
      refine (hprior_int.norm.const_mul (max M₂ 0)).mono' ?_ ?_
      · exact ((hexp_cont.aestronglyMeasurable hΘ_meas).mul hprior_int.aestronglyMeasurable).smul
          continuous_id.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hΘ_meas] with θ hθ
        have hrw : (Real.exp (ℓ θ) * prior θ) • θ = prior θ • (Real.exp (ℓ θ) • θ) := by
          rw [mul_comm, mul_smul]
        rw [hrw, norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM₂ θ hθ).trans (le_max_left _ _)) (norm_nonneg _)
    exact hexpθ_int.congr_fun (fun θ hθ => by rw [hL_exp θ hθ]) hΘ_meas
  have hm_eq : m_n = (n : ℝ) ^ (-(k : ℝ) / 2) * Real.exp (ℓ a) * ∫ w, u w := by
    have hind : m_n = ∫ θ, (if θ ∈ Θ then L θ * prior θ else 0) := by
      dsimp [m_n]
      rw [← integral_indicator hΘ_meas]
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      by_cases hθ : θ ∈ Θ <;> simp [hθ]
    rw [hind, integral_recenter_eq hn a]
    simp only [smul_eq_mul]
    have hpt : (fun w => if a - (Real.sqrt n)⁻¹ • w ∈ Θ then
        L (a - (Real.sqrt n)⁻¹ • w) * prior (a - (Real.sqrt n)⁻¹ • w) else 0) =
        fun w => Real.exp (ℓ a) * u w := by
      ext w
      by_cases hw : a - (Real.sqrt n)⁻¹ • w ∈ Θ
      · simp only [u, ite_eq_left hw, hL_exp _ hw]
        rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]
      · simp [u, hw]
    rw [hpt, integral_const_mul, mul_assoc]
  have hm_pos : 0 < m_n := by
    rw [hm_eq]
    positivity
  refine ⟨hm_pos, fun ζ => ?_, ?_⟩
  · by_cases hζ : a - (Real.sqrt n)⁻¹ • ζ ∈ Θ
    · simp only [post_pdf, u, ite_eq_left hζ, hL_exp _ hζ, hm_eq]
      have hexp_split : Real.exp (ℓ (a - (Real.sqrt n)⁻¹ • ζ)) =
          Real.exp (ℓ a) * Real.exp (ℓ (a - (Real.sqrt n)⁻¹ • ζ) - ℓ a) := by
        rw [← Real.exp_add, add_sub_cancel]
      rw [hexp_split]
      field_simp [hpow_pos.ne', (Real.exp_pos (ℓ a)).ne', hu_pos.ne']
    · simp [post_pdf, u, hζ]
  · have hpost_int : Integrable post_pdf volume := by
      have heq_ind : post_pdf = Θ.indicator (fun θ => L θ * prior θ / m_n) := by
        ext θ; by_cases hθ : θ ∈ Θ <;> simp [post_pdf, hθ]
      rw [heq_ind, integrable_indicator_iff hΘ_meas]
      exact hLp_int_on.div_const m_n
    have hpostθ_int : Integrable (fun θ => post_pdf θ • θ) volume := by
      have heq_ind : (fun θ => post_pdf θ • θ) =
          Θ.indicator (fun θ => m_n⁻¹ • ((L θ * prior θ) • θ)) := by
        ext θ
        by_cases hθ : θ ∈ Θ
        · simp [post_pdf, hθ, div_eq_mul_inv, mul_comm _ m_n⁻¹, mul_smul]
        · simp [post_pdf, hθ]
      rw [heq_ind, integrable_indicator_iff hΘ_meas]
      exact hLpθ_int_on.smul m_n⁻¹
    have hpost_one : ∫ θ, post_pdf θ = 1 := by
      have heq_ind : post_pdf = Θ.indicator (fun θ => L θ * prior θ / m_n) := by
        ext θ; by_cases hθ : θ ∈ Θ <;> simp [post_pdf, hθ]
      rw [heq_ind, integral_indicator hΘ_meas, integral_div]
      exact div_self hm_pos.ne'
    have hsub_eq : (∫ θ, post_pdf θ • θ) - a = ∫ θ, post_pdf θ • (θ - a) := by
      have h1 : ∀ θ : EuclideanSpace ℝ (Fin k),
          post_pdf θ • (θ - a) = post_pdf θ • θ - post_pdf θ • a :=
        fun θ => smul_sub (post_pdf θ) θ a
      simp_rw [h1]
      rw [integral_sub hpostθ_int (hpost_int.smul_const a),
        integral_smul_const, hpost_one, one_smul]
    rw [hsub_eq, integral_recenter_eq hn a]
    have hpt_vec : (fun w : EuclideanSpace ℝ (Fin k) =>
        post_pdf (a - (Real.sqrt n)⁻¹ • w) • ((a - (Real.sqrt n)⁻¹ • w) - a)) =
        fun w => (-(n : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt n)⁻¹ * (∫ v, u v)⁻¹) • (u w • w) := by
      ext w i
      have hdiff : (a - (Real.sqrt n)⁻¹ • w) - a = -((Real.sqrt n)⁻¹ • w) := by abel
      rw [hdiff]
      by_cases hw : a - (Real.sqrt n)⁻¹ • w ∈ Θ
      · simp only [post_pdf, u, ite_eq_left hw, hL_exp _ hw, hm_eq,
          PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        have hexp_split : Real.exp (ℓ (a - (Real.sqrt n)⁻¹ • w)) =
            Real.exp (ℓ a) * Real.exp (ℓ (a - (Real.sqrt n)⁻¹ • w) - ℓ a) := by
          rw [← Real.exp_add, add_sub_cancel]
        rw [hexp_split]
        have hpos_k2 : 0 < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
        have hneg_k2 : (n : ℝ) ^ (-(k : ℝ) / 2) = ((n : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
          rw [neg_div, Real.rpow_neg hn_pos.le]
        rw [hneg_k2]
        field_simp [hpos_k2.ne', hsq_pos.ne', (Real.exp_pos (ℓ a)).ne', hu_pos.ne']
      · simp [post_pdf, u, hw]
    rw [hpt_vec, integral_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have hpos_k2 : 0 < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hneg_k2 : (n : ℝ) ^ (-(k : ℝ) / 2) = ((n : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hn_pos.le]
    rw [hneg_k2]
    field_simp [hpos_k2.ne', hsq_pos.ne']

/-! ### 6. Deterministic Laplace Asymptotics Along Almost-Sure Subsequences -/

private lemma quad_neg_inv_sqrt_smul {k : ℕ} {n : ℕ} (hn : (0 : ℝ) < n)
    (M : Matrix (Fin k) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ((-(Real.sqrt n)⁻¹ • w).ofLp ⬝ᵥ ((n : ℝ) • M) *ᵥ (-(Real.sqrt n)⁻¹ • w).ofLp) =
      w.ofLp ⬝ᵥ M *ᵥ w.ofLp := by
  change ((-(Real.sqrt n)⁻¹) • w.ofLp) ⬝ᵥ ((n : ℝ) • M) *ᵥ ((-(Real.sqrt n)⁻¹) • w.ofLp) = _
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  calc
    (-(Real.sqrt n)⁻¹) * ((n : ℝ) * (-(Real.sqrt n)⁻¹ * (w.ofLp ⬝ᵥ M *ᵥ w.ofLp)))
      = ((n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹)) * (w.ofLp ⬝ᵥ M *ᵥ w.ofLp) := by ring
    _ = w.ofLp ⬝ᵥ M *ᵥ w.ofLp := by rw [← mul_inv, hsq, mul_inv_cancel₀ hn.ne', one_mul]

/-- PSE Theorem 16.2. Deterministic Laplace asymptotic expansion along a subsequence `ns j` for
which `a_seq j → θ₀`, `fderiv ℝ (ℓ_seq j) (a_seq j) = 0` eventually, the normalized Hessian error
`Δ_seq j → 0` on `B(θ₀, 2δ)`, and `ℓ_seq j θ - ℓ_seq j (a_seq j) ≤ -c(r) * ns j` outside
`B(θ₀, r)`: yields both pointwise convergence of the recentered posterior density to
`(2π)^(-k/2) (det I)^(1/2) exp(-ζᵀ I ζ / 2)` and `√(ns j) • (θ̂_Bayes - a_seq j) → 0`. -/
theorem laplace_deterministic {k : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} (hΘ_compact : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin k)}
    {prior : EuclideanSpace ℝ (Fin k) → ℝ}
    (hprior_meas : Measurable prior)
    (hprior_nn : ∀ θ ∈ Θ, 0 ≤ prior θ)
    (hprior_int : IntegrableOn prior Θ volume)
    (hprior_one : ∫ θ in Θ, prior θ = 1)
    (hprior_cont : ContinuousAt prior θ₀)
    (hprior_pos : 0 < prior θ₀)
    {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef)
    {H : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hH_cont : ContinuousAt H θ₀) (hH_θ₀ : H θ₀ = I)
    {δ : ℝ} (hδ : 0 < δ) (hB_sub : Metric.ball θ₀ (2 * δ) ⊆ Θ)
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    {L_seq ℓ_seq : ℕ → EuclideanSpace ℝ (Fin k) → ℝ}
    {a_seq : ℕ → EuclideanSpace ℝ (Fin k)}
    {Δ_seq : ℕ → ℝ}
    (hL_exp : ∀ j, ∀ θ ∈ Θ, L_seq j θ = Real.exp (ℓ_seq j θ))
    (ha_lim : Tendsto a_seq atTop (𝓝 θ₀))
    (hΔ_lim : Tendsto Δ_seq atTop (𝓝 0))
    (hev_reg : ∀ᶠ j in atTop,
      ContinuousOn (ℓ_seq j) Θ ∧
      ContDiffOn ℝ 2 (ℓ_seq j) (Metric.ball θ₀ (2 * δ)) ∧
      fderiv ℝ (ℓ_seq j) (a_seq j) = 0 ∧
      (∀ θ ∈ Metric.ball θ₀ (2 * δ),
        ‖(ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ + H θ‖ ≤ Δ_seq j))
    (houter : ∀ r > 0, ∃ c > 0, ∀ᶠ j in atTop,
      ∀ θ ∈ Θ \ Metric.ball θ₀ r, ℓ_seq j θ - ℓ_seq j (a_seq j) ≤ -c * (ns j : ℝ)) :
    (∀ ζ : EuclideanSpace ℝ (Fin k),
      Tendsto (fun j =>
        (ns j : ℝ) ^ (-(k : ℝ) / 2) *
          (if a_seq j - (Real.sqrt (ns j))⁻¹ • ζ ∈ Θ then
            L_seq j (a_seq j - (Real.sqrt (ns j))⁻¹ • ζ) *
              prior (a_seq j - (Real.sqrt (ns j))⁻¹ • ζ) /
              (∫ θ in Θ, L_seq j θ * prior θ)
          else 0))
        atTop
        (𝓝 ((2 * Real.pi) ^ (-(k : ℝ) / 2) * I.det ^ ((1 : ℝ) / 2) *
          Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2)))) ∧
    Tendsto (fun j =>
      Real.sqrt (ns j) •
        ((∫ θ, (if θ ∈ Θ then L_seq j θ * prior θ / (∫ u in Θ, L_seq j u * prior u) else 0) • θ) -
          a_seq j))
      atTop (𝓝 0) := by
  have hΘ_meas : MeasurableSet Θ := hΘ_compact.isClosed.measurableSet
  obtain ⟨c_I, hc_I_pos, hc_I_bd⟩ := posDef_rayleigh_lower_bound hI
  obtain ⟨r_π, hr_π_pos, hr_π⟩ :=
    Metric.continuousAt_iff.mp hprior_cont (prior θ₀) hprior_pos
  have hH_I : ContinuousAt H θ₀ := hH_cont
  obtain ⟨r_H, hr_H_pos, hr_H⟩ :=
    Metric.continuousAt_iff.mp hH_I (c_I / 8) (by positivity)
  set δ₁ : ℝ := min δ (min (r_π / 2) (r_H / 2))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (lt_min (half_pos hr_π_pos) (half_pos hr_H_pos))
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hB₁_sub_B : Metric.ball θ₀ (2 * δ₁) ⊆ Metric.ball θ₀ (2 * δ) :=
    Metric.ball_subset_ball (by linarith)
  have hB₁_sub_Θ : Metric.ball θ₀ (2 * δ₁) ⊆ Θ := hB₁_sub_B.trans hB_sub
  have hprior_le_B₁ : ∀ θ ∈ Metric.ball θ₀ (2 * δ₁), prior θ ≤ 2 * prior θ₀ := by
    intro θ hθ
    have hlt : dist θ θ₀ < r_π := by
      have h1 : 2 * δ₁ ≤ r_π := by
        have : δ₁ ≤ r_π / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      exact (Metric.mem_ball.mp hθ).trans_le h1
    have hd := hr_π hlt
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hH_le_B₁ : ∀ θ ∈ Metric.ball θ₀ (2 * δ₁), ‖H θ - I‖ ≤ c_I / 8 := by
    intro θ hθ
    have hlt : dist θ θ₀ < r_H := by
      have h1 : 2 * δ₁ ≤ r_H := by
        have : δ₁ ≤ r_H / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      exact (Metric.mem_ball.mp hθ).trans_le h1
    have hd := hr_H hlt
    rw [hH_θ₀, dist_eq_norm] at hd
    exact hd.le
  let u_seq : ℕ → EuclideanSpace ℝ (Fin k) → ℝ := fun j w =>
    if a_seq j - (Real.sqrt (ns j))⁻¹ • w ∈ Θ then
      Real.exp (ℓ_seq j (a_seq j - (Real.sqrt (ns j))⁻¹ • w) - ℓ_seq j (a_seq j)) *
        prior (a_seq j - (Real.sqrt (ns j))⁻¹ • w)
    else 0
  let u_loc : ℕ → EuclideanSpace ℝ (Fin k) → ℝ := fun j w =>
    if ‖w‖ < δ₁ * Real.sqrt (ns j) then u_seq j w else 0
  let u_tail : ℕ → EuclideanSpace ℝ (Fin k) → ℝ := fun j w =>
    if ¬ ‖w‖ < δ₁ * Real.sqrt (ns j) then u_seq j w else 0
  have hu_split : ∀ j w, u_seq j w = u_loc j w + u_tail j w := by
    intro j w
    by_cases hw : ‖w‖ < δ₁ * Real.sqrt (ns j) <;> simp [u_loc, u_tail, hw]
  have hns_atTop : Tendsto (fun j => (ns j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop
  have hsqrt_ns_atTop : Tendsto (fun j => Real.sqrt (ns j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hns_atTop
  have hinv_sqrt_zero : Tendsto (fun j => (Real.sqrt (ns j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_ns_atTop
  have hu_pt : ∀ w : EuclideanSpace ℝ (Fin k),
      Tendsto (fun j => u_seq j w) atTop
        (𝓝 (prior θ₀ * Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2))) := by
    intro w
    have hshift_lim : Tendsto (fun j => a_seq j - (Real.sqrt (ns j))⁻¹ • w) atTop (𝓝 θ₀) := by
      simpa using ha_lim.sub (hinv_sqrt_zero.smul_const w)
    have hlog_lim : Tendsto (fun j =>
        ℓ_seq j (a_seq j - (Real.sqrt (ns j))⁻¹ • w) - ℓ_seq j (a_seq j))
        atTop (𝓝 (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set η_ε : ℝ := ε / (‖w‖ ^ 2 + 1)
      have hη_ε_pos : 0 < η_ε := by dsimp [η_ε]; positivity
      obtain ⟨r_ε, hr_ε_pos, hr_ε⟩ :=
        Metric.continuousAt_iff.mp hH_cont (η_ε / 2) (half_pos hη_ε_pos)
      set r₀ : ℝ := min (2 * δ) r_ε
      have hr₀_pos : 0 < r₀ := lt_min (by positivity) hr_ε_pos
      have hev_a : ∀ᶠ j in atTop, ‖a_seq j - θ₀‖ < r₀ / 2 := by
        simpa [dist_eq_norm] using ha_lim.eventually (Metric.ball_mem_nhds θ₀ (half_pos hr₀_pos))
      have hev_v : ∀ᶠ j in atTop, ‖(Real.sqrt (ns j))⁻¹ • w‖ < r₀ / 2 := by
        have h0 : Tendsto (fun j => (Real.sqrt (ns j))⁻¹ • w) atTop (𝓝 0) := by
          simpa using hinv_sqrt_zero.smul_const w
        simpa [dist_eq_norm] using h0.eventually (Metric.ball_mem_nhds 0 (half_pos hr₀_pos))
      have hev_Δ : ∀ᶠ j in atTop, |Δ_seq j| < η_ε / 2 := by
        simpa [Real.dist_eq] using hΔ_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hη_ε_pos))
      have hev_n1 : ∀ᶠ j in atTop, 1 ≤ ns j :=
        hns.tendsto_atTop.eventually (eventually_ge_atTop 1)
      filter_upwards [hev_reg, hev_a, hev_v, hev_Δ, hev_n1] with
        j ⟨_, hC2_j, hcrit_j, hHbd_j⟩ ha_j hv_j hΔ_j hn1_j
      have hns_pos : (0 : ℝ) < ns j := by exact_mod_cast hn1_j
      set v : EuclideanSpace ℝ (Fin k) := -(Real.sqrt (ns j))⁻¹ • w
      have hv_norm : ‖v‖ < r₀ / 2 := by
        simpa [v, neg_smul, norm_neg] using hv_j
      have hseg_r₀ : ∀ t ∈ Icc (0 : ℝ) 1, a_seq j + t • v ∈ Metric.ball θ₀ r₀ := by
        intro t ht
        rw [Metric.mem_ball, dist_eq_norm]
        calc
          ‖a_seq j + t • v - θ₀‖ = ‖(a_seq j - θ₀) + t • v‖ := by congr 1; abel
          _ ≤ ‖a_seq j - θ₀‖ + ‖t • v‖ := norm_add_le _ _
          _ = ‖a_seq j - θ₀‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
          _ ≤ ‖a_seq j - θ₀‖ + 1 * ‖v‖ := by gcongr; exact ht.2
          _ < r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := add_halves r₀
      have hseg_B : ∀ t ∈ Icc (0 : ℝ) 1, a_seq j + t • v ∈ Metric.ball θ₀ (2 * δ) :=
        fun t ht => Metric.ball_subset_ball (min_le_left _ _) (hseg_r₀ t ht)
      have hquad_v : v.ofLp ⬝ᵥ ((ns j : ℝ) • I) *ᵥ v.ofLp = w.ofLp ⬝ᵥ I *ᵥ w.ofLp :=
        quad_neg_inv_sqrt_smul hns_pos I w
      have htaylor := taylor_quad_bound_at_critical Metric.isOpen_ball hC2_j hseg_B hcrit_j
        ((ns j : ℝ) • I) (M := η_ε * ‖w‖ ^ 2) (by positivity) (fun t ht => ?_)
      · have hav : a_seq j + v = a_seq j - (Real.sqrt (ns j))⁻¹ • w := by
          ext i; simp [v]; ring
        rw [hav, hquad_v] at htaylor
        rw [Real.dist_eq, show -(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2 = -(1 / 2) * (w.ofLp ⬝ᵥ I *ᵥ w.ofLp)
          from by ring]
        calc
          |ℓ_seq j (a_seq j - (Real.sqrt (ns j))⁻¹ • w) - ℓ_seq j (a_seq j) -
              -(1 / 2) * (w.ofLp ⬝ᵥ I *ᵥ w.ofLp)|
            ≤ η_ε * ‖w‖ ^ 2 := htaylor
          _ < η_ε * (‖w‖ ^ 2 + 1) := by gcongr; linarith
          _ = ε := by dsimp [η_ε]; field_simp
      · set θ_t := a_seq j + t • v
        have hθ_r₀ : θ_t ∈ Metric.ball θ₀ r₀ := hseg_r₀ t ht
        have hθ_B : θ_t ∈ Metric.ball θ₀ (2 * δ) := hseg_B t ht
        have hθ_rε : dist θ_t θ₀ < r_ε :=
          (Metric.mem_ball.mp hθ_r₀).trans_le (min_le_right _ _)
        have hHI : ‖H θ_t - I‖ < η_ε / 2 := by
          have hd := hr_ε hθ_rε
          rwa [hH_θ₀, dist_eq_norm] at hd
        have hscale : v.ofLp ⬝ᵥ (hessianMatrix (ℓ_seq j) θ_t + (ns j : ℝ) • I) *ᵥ v.ofLp =
            w.ofLp ⬝ᵥ ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I) *ᵥ w.ofLp := by
          have hmat : hessianMatrix (ℓ_seq j) θ_t + (ns j : ℝ) • I =
              (ns j : ℝ) • ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I) := by
            rw [smul_add, smul_smul, mul_inv_cancel₀ hns_pos.ne', one_smul]
          rw [hmat]
          exact quad_neg_inv_sqrt_smul hns_pos _ w
        rw [hscale]
        have hnorm_sum : ‖(ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I‖ ≤ η_ε := by
          have hsplit_M : (ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I =
              ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + H θ_t) - (H θ_t - I) := by abel
          rw [hsplit_M]
          have h1 := norm_sub_le ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + H θ_t) (H θ_t - I)
          have h2 := hHbd_j θ_t hθ_B
          have h3 := le_abs_self (Δ_seq j)
          linarith [hHI.le]
        exact (abs_dotProduct_mulVec_le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right hnorm_sum (sq_nonneg ‖w‖))
    have hprod_lim : Tendsto (fun j =>
        Real.exp (ℓ_seq j (a_seq j - (Real.sqrt (ns j))⁻¹ • w) - ℓ_seq j (a_seq j)) *
          prior (a_seq j - (Real.sqrt (ns j))⁻¹ • w))
        atTop (𝓝 (Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2) * prior θ₀)) :=
      (Real.continuous_exp.tendsto _).comp hlog_lim |>.mul (hprior_cont.tendsto.comp hshift_lim)
    rw [mul_comm (prior θ₀)]
    refine hprod_lim.congr' ?_
    have hev_in_Θ : ∀ᶠ j in atTop, a_seq j - (Real.sqrt (ns j))⁻¹ • w ∈ Θ := by
      have hmem : Metric.ball θ₀ (2 * δ) ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ (by positivity)
      filter_upwards [hshift_lim.eventually hmem] with j hj
      exact hB_sub hj
    filter_upwards [hev_in_Θ] with j hj
    simp [u_seq, hj]
  have hu_loc_pt : ∀ w : EuclideanSpace ℝ (Fin k),
      Tendsto (fun j => u_loc j w) atTop
        (𝓝 (prior θ₀ * Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2))) := by
    intro w
    refine (hu_pt w).congr' ?_
    have hev_w : ∀ᶠ j in atTop, ‖w‖ < δ₁ * Real.sqrt (ns j) := by
      have htop : Tendsto (fun j => δ₁ * Real.sqrt (ns j)) atTop atTop :=
        hsqrt_ns_atTop.const_mul_atTop hδ₁_pos
      exact htop.eventually (eventually_gt_atTop ‖w‖)
    filter_upwards [hev_w] with j hj
    simp [u_loc, hj]
  have hev_dom : ∀ᶠ j in atTop,
      AEStronglyMeasurable (u_loc j) volume ∧
      (∀ w : EuclideanSpace ℝ (Fin k),
        0 ≤ u_loc j w ∧
        u_loc j w ≤ (2 * prior θ₀) * Real.exp (-(c_I / 4) * ‖w‖ ^ 2)) := by
    have hev_a : ∀ᶠ j in atTop, ‖a_seq j - θ₀‖ < δ₁ := by
      simpa [dist_eq_norm] using ha_lim.eventually (Metric.ball_mem_nhds θ₀ hδ₁_pos)
    have hev_Δ : ∀ᶠ j in atTop, Δ_seq j ≤ c_I / 8 := by
      have hlt : ∀ᶠ j in atTop, |Δ_seq j| < c_I / 8 := by
        simpa [Real.dist_eq] using hΔ_lim.eventually (Metric.ball_mem_nhds 0 (by positivity))
      filter_upwards [hlt] with j hj using (le_abs_self _).trans hj.le
    have hev_n1 : ∀ᶠ j in atTop, 1 ≤ ns j :=
      hns.tendsto_atTop.eventually (eventually_ge_atTop 1)
    filter_upwards [hev_reg, hev_a, hev_Δ, hev_n1] with
      j ⟨hcont_j, hC2_j, hcrit_j, hHbd_j⟩ ha_j hΔ_j hn1_j
    have hns_pos : (0 : ℝ) < ns j := by exact_mod_cast hn1_j
    have hu_aesm : AEStronglyMeasurable (u_loc j) volume := by
      let T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
        fun w => a_seq j - (Real.sqrt (ns j))⁻¹ • w
      have hT_cont : Continuous T :=
        continuous_const.sub
          ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin k) =>
            (Real.sqrt (ns j))⁻¹).smul continuous_id)
      have hT_qmp : Measure.QuasiMeasurePreserving T volume volume := by
        refine ⟨hT_cont.measurable, ?_⟩
        have hmap : Measure.map T volume =
            ENNReal.ofReal ((ns j : ℝ) ^ ((k : ℝ) / 2)) • volume :=
          map_recenter_volume hn1_j (a_seq j)
        rw [hmap]
        exact Measure.AbsolutelyContinuous.rfl.smul_left _
      have hℓ_aesm : AEStronglyMeasurable (Θ.indicator (ℓ_seq j)) volume :=
        (aestronglyMeasurable_indicator_iff hΘ_meas).mpr (hcont_j.aestronglyMeasurable hΘ_meas)
      have hg_aesm : AEStronglyMeasurable
          (Θ.indicator fun θ => Real.exp (Θ.indicator (ℓ_seq j) θ - ℓ_seq j (a_seq j)) * prior θ)
          volume :=
        ((Real.continuous_exp.comp_aestronglyMeasurable
          (hℓ_aesm.sub aestronglyMeasurable_const)).mul hprior_meas.aestronglyMeasurable).indicator
          hΘ_meas
      have hu_seq_eq : u_seq j = fun w =>
          Θ.indicator (fun θ => Real.exp (Θ.indicator (ℓ_seq j) θ - ℓ_seq j (a_seq j)) * prior θ)
            (T w) := by
        ext w
        by_cases hw : T w ∈ Θ
        · simp [u_seq, T, hw]
        · simp [u_seq, T, hw]
      have hu_loc_eq : u_loc j =
          {w : EuclideanSpace ℝ (Fin k) | ‖w‖ < δ₁ * Real.sqrt (ns j)}.indicator (u_seq j) := by
        ext w
        by_cases hw : ‖w‖ < δ₁ * Real.sqrt (ns j) <;> simp [u_loc, hw]
      rw [hu_loc_eq, hu_seq_eq]
      exact (hg_aesm.comp_quasiMeasurePreserving hT_qmp).indicator
        (measurableSet_lt measurable_norm measurable_const)
    refine ⟨hu_aesm, fun w => ?_⟩
    by_cases hw : ‖w‖ < δ₁ * Real.sqrt (ns j)
    · dsimp only [u_loc]
      rw [ite_eq_left hw]
      set v : EuclideanSpace ℝ (Fin k) := -(Real.sqrt (ns j))⁻¹ • w
      have hv_lt : ‖v‖ < δ₁ := by
        have hsq_pos : 0 < Real.sqrt (ns j) := Real.sqrt_pos.mpr hns_pos
        dsimp [v]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hsq_pos),
          inv_mul_lt_iff₀ hsq_pos, mul_comm]
        exact hw
      have hseg_B₁ : ∀ t ∈ Icc (0 : ℝ) 1, a_seq j + t • v ∈ Metric.ball θ₀ (2 * δ₁) := by
        intro t ht
        rw [Metric.mem_ball, dist_eq_norm]
        calc
          ‖a_seq j + t • v - θ₀‖ = ‖(a_seq j - θ₀) + t • v‖ := by congr 1; abel
          _ ≤ ‖a_seq j - θ₀‖ + t * ‖v‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_of_nonneg ht.1]
          _ ≤ ‖a_seq j - θ₀‖ + 1 * ‖v‖ := by gcongr; exact ht.2
          _ < δ₁ + δ₁ := by linarith
          _ = 2 * δ₁ := by ring
      have hTw_B₁ : a_seq j - (Real.sqrt (ns j))⁻¹ • w ∈ Metric.ball θ₀ (2 * δ₁) := by
        have h1 := hseg_B₁ 1 ⟨zero_le_one, le_rfl⟩
        have hav : a_seq j + (1 : ℝ) • v = a_seq j - (Real.sqrt (ns j))⁻¹ • w := by
          ext i; simp [v]; ring
        rwa [hav] at h1
      have hTw_Θ : a_seq j - (Real.sqrt (ns j))⁻¹ • w ∈ Θ := hB₁_sub_Θ hTw_B₁
      dsimp only [u_seq]
      rw [ite_eq_left hTw_Θ]
      refine ⟨mul_nonneg (Real.exp_pos _).le (hprior_nn _ hTw_Θ), ?_⟩
      have htaylor := taylor_quad_bound_at_critical Metric.isOpen_ball hC2_j
        (fun t ht => hB₁_sub_B (hseg_B₁ t ht)) hcrit_j
        ((ns j : ℝ) • I) (M := (c_I / 4) * ‖w‖ ^ 2) (by positivity) (fun t ht => ?_)
      · have hav : a_seq j + v = a_seq j - (Real.sqrt (ns j))⁻¹ • w := by
          ext i; simp [v]; ring
        have hquad_v : v.ofLp ⬝ᵥ ((ns j : ℝ) • I) *ᵥ v.ofLp = w.ofLp ⬝ᵥ I *ᵥ w.ofLp :=
          quad_neg_inv_sqrt_smul hns_pos I w
        rw [hav, hquad_v] at htaylor
        have hup : ℓ_seq j (a_seq j - (Real.sqrt (ns j))⁻¹ • w) - ℓ_seq j (a_seq j) ≤
            -(c_I / 4) * ‖w‖ ^ 2 := by
          have hray := hc_I_bd w
          have habs := (abs_le.mp htaylor).2
          linarith
        calc
          Real.exp (ℓ_seq j (a_seq j - (Real.sqrt (ns j))⁻¹ • w) - ℓ_seq j (a_seq j)) *
              prior (a_seq j - (Real.sqrt (ns j))⁻¹ • w)
            ≤ Real.exp (-(c_I / 4) * ‖w‖ ^ 2) * (2 * prior θ₀) :=
              mul_le_mul (Real.exp_le_exp.mpr hup) (hprior_le_B₁ _ hTw_B₁)
                (hprior_nn _ hTw_Θ) (Real.exp_pos _).le
          _ = (2 * prior θ₀) * Real.exp (-(c_I / 4) * ‖w‖ ^ 2) := mul_comm _ _
      · set θ_t := a_seq j + t • v
        have hθ_B₁ : θ_t ∈ Metric.ball θ₀ (2 * δ₁) := hseg_B₁ t ht
        have hθ_B : θ_t ∈ Metric.ball θ₀ (2 * δ) := hB₁_sub_B hθ_B₁
        have hscale : v.ofLp ⬝ᵥ (hessianMatrix (ℓ_seq j) θ_t + (ns j : ℝ) • I) *ᵥ v.ofLp =
            w.ofLp ⬝ᵥ ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I) *ᵥ w.ofLp := by
          have hmat : hessianMatrix (ℓ_seq j) θ_t + (ns j : ℝ) • I =
              (ns j : ℝ) • ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I) := by
            rw [smul_add, smul_smul, mul_inv_cancel₀ hns_pos.ne', one_smul]
          rw [hmat]
          exact quad_neg_inv_sqrt_smul hns_pos _ w
        rw [hscale]
        have hnorm_sum : ‖(ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I‖ ≤ c_I / 4 := by
          have hsplit_M : (ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + I =
              ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + H θ_t) - (H θ_t - I) := by abel
          rw [hsplit_M]
          have h1 := norm_sub_le ((ns j : ℝ)⁻¹ • hessianMatrix (ℓ_seq j) θ_t + H θ_t) (H θ_t - I)
          have h2 := hHbd_j θ_t hθ_B
          have h3 := hH_le_B₁ θ_t hθ_B₁
          linarith
        exact (abs_dotProduct_mulVec_le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right hnorm_sum (sq_nonneg ‖w‖))
    · simp only [u_loc, ite_eq_right hw]
      exact ⟨le_rfl, by positivity⟩
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev_dom
  obtain ⟨hint_env0, hint_env1⟩ := integrable_exp_neg_mul_norm_sq (k := k) (α := c_I / 4) (by positivity)
  obtain ⟨hint_gauss, hval_gauss, hodd_gauss⟩ := gaussian_precision_integral hI
  have hloc_int_lim : Tendsto (fun j => ∫ w, u_loc j w) atTop
      (𝓝 (prior θ₀ * ((2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2)))) := by
    rw [← tendsto_add_atTop_iff_nat J₀]
    have hlim_fn : (∫ w : EuclideanSpace ℝ (Fin k),
        prior θ₀ * Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) =
        prior θ₀ * ((2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2)) := by
      rw [integral_const_mul, hval_gauss]
    rw [← hlim_fn]
    refine tendsto_integral_of_dominated_convergence
      (fun w => (2 * prior θ₀) * Real.exp (-(c_I / 4) * ‖w‖ ^ 2))
      (fun j => (hJ₀ (j + J₀) (Nat.le_add_left J₀ j)).1)
      (hint_env0.const_mul (2 * prior θ₀))
      (fun j => ae_of_all _ fun w => ?_)
      (ae_of_all _ fun w => (hu_loc_pt w).comp (tendsto_add_atTop_nat J₀))
    obtain ⟨h0, hle⟩ := (hJ₀ (j + J₀) (Nat.le_add_left J₀ j)).2 w
    rwa [Real.norm_of_nonneg h0]
  have hloc_vec_lim : Tendsto (fun j => ∫ w, u_loc j w • w) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat J₀]
    have hlim_fn : (∫ w : EuclideanSpace ℝ (Fin k),
        (prior θ₀ * Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) • w) = 0 := by
      have hrw : (fun w : EuclideanSpace ℝ (Fin k) =>
          (prior θ₀ * Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2)) • w) =
          fun w => prior θ₀ • (Real.exp (-(w.ofLp ⬝ᵥ I *ᵥ w.ofLp) / 2) • w) :=
        funext fun w => mul_smul _ _ _
      rw [hrw, integral_smul, hodd_gauss, smul_zero]
    rw [← hlim_fn]
    refine tendsto_integral_of_dominated_convergence
      (fun w => (2 * prior θ₀) * (‖w‖ * Real.exp (-(c_I / 4) * ‖w‖ ^ 2)))
      (fun j => ((hJ₀ (j + J₀) (Nat.le_add_left J₀ j)).1).smul continuous_id.aestronglyMeasurable)
      (hint_env1.const_mul (2 * prior θ₀))
      (fun j => ae_of_all _ fun w => ?_)
      (ae_of_all _ fun w => ((hu_loc_pt w).comp (tendsto_add_atTop_nat J₀)).smul_const w)
    obtain ⟨h0, hle⟩ := (hJ₀ (j + J₀) (Nat.le_add_left J₀ j)).2 w
    rw [norm_smul, Real.norm_of_nonneg h0]
    calc
      u_loc (j + J₀) w * ‖w‖ ≤ ((2 * prior θ₀) * Real.exp (-(c_I / 4) * ‖w‖ ^ 2)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg w)
      _ = (2 * prior θ₀) * (‖w‖ * Real.exp (-(c_I / 4) * ‖w‖ ^ 2)) := by ring
  obtain ⟨c_out, hc_out_pos, hev_out⟩ := houter (δ₁ / 2) (half_pos hδ₁_pos)
  obtain ⟨R_Θ, hR_Θ⟩ := hΘ_compact.isBounded.exists_norm_le
  set M_diam : ℝ := ‖θ₀‖ + δ₁ + max R_Θ 0 + 1
  have hM_diam_pos : 0 < M_diam := by dsimp [M_diam]; positivity
  have hev_tail : ∀ᶠ j in atTop,
      Integrable (u_tail j) volume ∧
      Integrable (fun w => u_tail j w • w) volume ∧
      0 ≤ ∫ w, u_tail j w ∧
      (∫ w, u_tail j w) ≤ (ns j : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-c_out * (ns j : ℝ)) ∧
      ‖∫ w, u_tail j w • w‖ ≤
        M_diam * ((ns j : ℝ) ^ (((k : ℝ) + 1) / 2) * Real.exp (-c_out * (ns j : ℝ))) := by
    have hev_a2 : ∀ᶠ j in atTop, ‖a_seq j - θ₀‖ < δ₁ / 2 := by
      simpa [dist_eq_norm] using ha_lim.eventually (Metric.ball_mem_nhds θ₀ (half_pos hδ₁_pos))
    have hev_n1 : ∀ᶠ j in atTop, 1 ≤ ns j :=
      hns.tendsto_atTop.eventually (eventually_ge_atTop 1)
    filter_upwards [hev_reg, hev_out, hev_a2, hev_n1] with
      j ⟨hcont_j, _, _, _⟩ hout_j ha2_j hn1_j
    have hns_pos : (0 : ℝ) < ns j := by exact_mod_cast hn1_j
    have hsq_pos : 0 < Real.sqrt (ns j) := Real.sqrt_pos.mpr hns_pos
    let g_tail : EuclideanSpace ℝ (Fin k) → ℝ := fun θ =>
      if ¬ ‖Real.sqrt (ns j) • (a_seq j - θ)‖ < δ₁ * Real.sqrt (ns j) then
        if θ ∈ Θ then Real.exp (ℓ_seq j θ - ℓ_seq j (a_seq j)) * prior θ else 0
      else 0
    have hut_eq : u_tail j = fun w => g_tail (a_seq j - (Real.sqrt (ns j))⁻¹ • w) := by
      ext w
      dsimp [u_tail, u_seq, g_tail]
      have harg : Real.sqrt (ns j) • (a_seq j - (a_seq j - (Real.sqrt (ns j))⁻¹ • w)) = w := by
        ext i; simp [smul_smul, hsq_pos.ne']
      rw [harg]
    have hg_bd : ∀ θ : EuclideanSpace ℝ (Fin k),
        0 ≤ g_tail θ ∧ g_tail θ ≤ Real.exp (-c_out * (ns j : ℝ)) * Θ.indicator prior θ := by
      intro θ
      dsimp only [g_tail]
      by_cases hnorm : ¬ ‖Real.sqrt (ns j) • (a_seq j - θ)‖ < δ₁ * Real.sqrt (ns j)
      · rw [ite_eq_left hnorm]
        by_cases hθ : θ ∈ Θ
        · rw [ite_eq_left hθ, indicator_of_mem hθ]
          refine ⟨mul_nonneg (Real.exp_pos _).le (hprior_nn θ hθ), ?_⟩
          have hnorm_ge : δ₁ ≤ ‖a_seq j - θ‖ := by
            have h1 : δ₁ * Real.sqrt (ns j) ≤ ‖Real.sqrt (ns j) • (a_seq j - θ)‖ := not_lt.mp hnorm
            rw [norm_smul, Real.norm_of_nonneg hsq_pos.le, mul_comm (Real.sqrt (ns j))] at h1
            exact le_of_mul_le_mul_right h1 hsq_pos
          have hdist_θ₀ : δ₁ / 2 ≤ ‖θ - θ₀‖ := by
            have htri : ‖a_seq j - θ‖ ≤ ‖a_seq j - θ₀‖ + ‖θ - θ₀‖ := by
              have hsub := norm_sub_le_norm_sub_add_norm_sub (a_seq j) θ₀ θ
              rwa [norm_sub_rev θ₀ θ] at hsub
            linarith
          have hnot_ball : θ ∉ Metric.ball θ₀ (δ₁ / 2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact not_lt.mpr hdist_θ₀
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (hout_j θ ⟨hθ, hnot_ball⟩)) (hprior_nn θ hθ)
        · rw [ite_eq_right hθ, indicator_of_notMem hθ, mul_zero]
          exact ⟨le_rfl, le_rfl⟩
      · rw [ite_eq_right hnorm]
        refine ⟨le_rfl, ?_⟩
        by_cases hθ : θ ∈ Θ
        · rw [indicator_of_mem hθ]
          exact mul_nonneg (Real.exp_pos _).le (hprior_nn θ hθ)
        · rw [indicator_of_notMem hθ, mul_zero]
    have hg_aesm : AEStronglyMeasurable g_tail volume := by
      have hℓ_aesm : AEStronglyMeasurable (Θ.indicator (ℓ_seq j)) volume :=
        (aestronglyMeasurable_indicator_iff hΘ_meas).mpr (hcont_j.aestronglyMeasurable hΘ_meas)
      let S_tail : Set (EuclideanSpace ℝ (Fin k)) :=
        {θ | ¬ ‖Real.sqrt (ns j) • (a_seq j - θ)‖ < δ₁ * Real.sqrt (ns j)}
      have hS_meas : MeasurableSet S_tail :=
        (measurableSet_lt
          (((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin k) => Real.sqrt (ns j)).smul
            (continuous_const.sub continuous_id)).norm.measurable)
          measurable_const).compl
      have hg_rw : g_tail = S_tail.indicator
          (Θ.indicator fun u => Real.exp (Θ.indicator (ℓ_seq j) u - ℓ_seq j (a_seq j)) * prior u) := by
        ext θ
        by_cases hs : θ ∈ S_tail
        · have hs' : ¬ ‖Real.sqrt (ns j) • (a_seq j - θ)‖ < δ₁ * Real.sqrt (ns j) := hs
          rw [indicator_of_mem hs]
          dsimp only [g_tail]
          rw [ite_eq_left hs']
          by_cases hθ : θ ∈ Θ
          · rw [ite_eq_left hθ, indicator_of_mem hθ, indicator_of_mem hθ]
          · rw [ite_eq_right hθ, indicator_of_notMem hθ]
        · have hs' : ¬ ¬ ‖Real.sqrt (ns j) • (a_seq j - θ)‖ < δ₁ * Real.sqrt (ns j) := hs
          rw [indicator_of_notMem hs]
          dsimp only [g_tail]
          rw [ite_eq_right hs']
      rw [hg_rw]
      exact (((Real.continuous_exp.comp_aestronglyMeasurable
        (hℓ_aesm.sub aestronglyMeasurable_const)).mul
        hprior_meas.aestronglyMeasurable).indicator hΘ_meas).indicator hS_meas
    have hprior_ind_int : Integrable (Θ.indicator prior) volume :=
      (integrable_indicator_iff hΘ_meas).mpr hprior_int
    have hg_int : Integrable g_tail volume := by
      refine (hprior_ind_int.const_mul (Real.exp (-c_out * (ns j : ℝ)))).mono'
        hg_aesm (ae_of_all _ fun θ => ?_)
      rw [Real.norm_of_nonneg (hg_bd θ).1]
      exact (hg_bd θ).2
    have hut_int : Integrable (u_tail j) volume := by
      rw [hut_eq, integrable_recenter_iff hn1_j (a_seq j) g_tail]
      exact hg_int
    let g_tail_vec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
      fun θ => g_tail θ • (Real.sqrt (ns j) • (a_seq j - θ))
    have hut_vec_eq : (fun w => u_tail j w • w) =
        fun w => g_tail_vec (a_seq j - (Real.sqrt (ns j))⁻¹ • w) := by
      ext w
      dsimp only [g_tail_vec]
      have hut_w : u_tail j w = g_tail (a_seq j - (Real.sqrt (ns j))⁻¹ • w) :=
        congrFun hut_eq w
      have harg : Real.sqrt (ns j) • (a_seq j - (a_seq j - (Real.sqrt (ns j))⁻¹ • w)) = w := by
        ext r; simp [smul_smul, hsq_pos.ne']
      rw [hut_w, harg]
    have hg_vec_bd : ∀ θ : EuclideanSpace ℝ (Fin k),
        ‖g_tail_vec θ‖ ≤
          (M_diam * Real.sqrt (ns j) * Real.exp (-c_out * (ns j : ℝ))) *
            Θ.indicator prior θ := by
      intro θ
      dsimp only [g_tail_vec]
      rw [norm_smul, Real.norm_of_nonneg (hg_bd θ).1, norm_smul, Real.norm_of_nonneg hsq_pos.le]
      by_cases hθ : θ ∈ Θ
      · have hnorm_diff : ‖a_seq j - θ‖ ≤ M_diam := by
          have h1 : ‖a_seq j - θ‖ ≤ ‖a_seq j - θ₀‖ + ‖θ₀‖ + ‖θ‖ := by
            have ha1 := norm_sub_le ((a_seq j - θ₀) + θ₀) θ
            have ha2 := norm_add_le (a_seq j - θ₀) θ₀
            have ha0 : (a_seq j - θ₀) + θ₀ - θ = a_seq j - θ := by abel
            rw [ha0] at ha1
            linarith
          have h2 : ‖θ‖ ≤ max R_Θ 0 := (hR_Θ θ hθ).trans (le_max_left _ _)
          dsimp [M_diam]
          linarith
        calc
          g_tail θ * (Real.sqrt (ns j) * ‖a_seq j - θ‖)
            ≤ (Real.exp (-c_out * (ns j : ℝ)) * Θ.indicator prior θ) *
                (Real.sqrt (ns j) * M_diam) :=
              mul_le_mul (hg_bd θ).2
                (mul_le_mul_of_nonneg_left hnorm_diff hsq_pos.le)
                (by positivity) (by rw [indicator_of_mem hθ]; exact mul_nonneg (Real.exp_pos _).le (hprior_nn θ hθ))
          _ = (M_diam * Real.sqrt (ns j) * Real.exp (-c_out * (ns j : ℝ))) *
                Θ.indicator prior θ := by ring
      · have hg0 : g_tail θ = 0 := by simp [g_tail, hθ]
        simp [hg0, hθ]
    have hg_vec_int : Integrable g_tail_vec volume := by
      refine (hprior_ind_int.const_mul
          (M_diam * Real.sqrt (ns j) * Real.exp (-c_out * (ns j : ℝ)))).mono'
        (hg_aesm.smul
          (((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin k) => Real.sqrt (ns j)).smul
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (ae_of_all _ hg_vec_bd)
    have hut_vec_int : Integrable (fun w => u_tail j w • w) volume := by
      rw [hut_vec_eq, integrable_recenter_iff hn1_j (a_seq j) g_tail_vec]
      exact hg_vec_int
    have hint_prior_one : ∫ θ, Θ.indicator prior θ = 1 := by
      rw [integral_indicator hΘ_meas, hprior_one]
    have hut_int_le : (∫ w, u_tail j w) ≤
        (ns j : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-c_out * (ns j : ℝ)) := by
      have hrec := integral_recenter_eq hn1_j (a_seq j) g_tail
      simp only [smul_eq_mul] at hrec
      have hinv_rec : ∫ w, u_tail j w = (ns j : ℝ) ^ ((k : ℝ) / 2) * ∫ θ, g_tail θ := by
        rw [hut_eq]
        have hneg_k2 : (ns j : ℝ) ^ (-(k : ℝ) / 2) = ((ns j : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
          rw [neg_div, Real.rpow_neg hns_pos.le]
        rw [hrec, hneg_k2, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hns_pos _).ne', one_mul]
      rw [hinv_rec]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hns_pos _).le
      calc
        ∫ θ, g_tail θ ≤ ∫ θ, Real.exp (-c_out * (ns j : ℝ)) * Θ.indicator prior θ :=
          integral_mono hg_int (hprior_ind_int.const_mul _) (fun θ => (hg_bd θ).2)
        _ = Real.exp (-c_out * (ns j : ℝ)) := by
          rw [integral_const_mul, hint_prior_one, mul_one]
    have hut_vec_le : ‖∫ w, u_tail j w • w‖ ≤
        M_diam * ((ns j : ℝ) ^ (((k : ℝ) + 1) / 2) * Real.exp (-c_out * (ns j : ℝ))) := by
      have hrec := integral_recenter_eq hn1_j (a_seq j) g_tail_vec
      have hneg_k2 : (ns j : ℝ) ^ (-(k : ℝ) / 2) = ((ns j : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
        rw [neg_div, Real.rpow_neg hns_pos.le]
      have hinv_rec : ∫ w, u_tail j w • w = (ns j : ℝ) ^ ((k : ℝ) / 2) • ∫ θ, g_tail_vec θ := by
        rw [hut_vec_eq, hrec, hneg_k2, smul_smul,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hns_pos _).ne', one_smul]
      rw [hinv_rec, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hns_pos _).le]
      have hnorm_g : ‖∫ θ, g_tail_vec θ‖ ≤
          M_diam * Real.sqrt (ns j) * Real.exp (-c_out * (ns j : ℝ)) := by
        calc
          ‖∫ θ, g_tail_vec θ‖ ≤ ∫ θ, ‖g_tail_vec θ‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ θ, (M_diam * Real.sqrt (ns j) * Real.exp (-c_out * (ns j : ℝ))) *
                Θ.indicator prior θ :=
              integral_mono hg_vec_int.norm (hprior_ind_int.const_mul _) hg_vec_bd
          _ = M_diam * Real.sqrt (ns j) * Real.exp (-c_out * (ns j : ℝ)) := by
              rw [integral_const_mul, hint_prior_one, mul_one]
      calc
        (ns j : ℝ) ^ ((k : ℝ) / 2) * ‖∫ θ, g_tail_vec θ‖
          ≤ (ns j : ℝ) ^ ((k : ℝ) / 2) *
              (M_diam * Real.sqrt (ns j) * Real.exp (-c_out * (ns j : ℝ))) :=
            mul_le_mul_of_nonneg_left hnorm_g (Real.rpow_pos_of_pos hns_pos _).le
        _ = M_diam * (((ns j : ℝ) ^ ((k : ℝ) / 2) * (ns j : ℝ) ^ ((1 : ℝ) / 2)) *
              Real.exp (-c_out * (ns j : ℝ))) := by
            rw [Real.sqrt_eq_rpow]
            ring
        _ = M_diam * ((ns j : ℝ) ^ (((k : ℝ) + 1) / 2) * Real.exp (-c_out * (ns j : ℝ))) := by
            rw [← Real.rpow_add hns_pos]
            congr 3; ring
    have hut_nonneg : 0 ≤ ∫ w, u_tail j w :=
      integral_nonneg fun w => by
        rw [hut_eq]; exact (hg_bd _).1
    exact ⟨hut_int, hut_vec_int, hut_nonneg, hut_int_le, hut_vec_le⟩
  have htail_int_lim : Tendsto (fun j => ∫ w, u_tail j w) atTop (𝓝 0) := by
    have hupper : Tendsto (fun j => (ns j : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-c_out * (ns j : ℝ)))
        atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2) c_out hc_out_pos).comp hns_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hev_tail.mono fun _ h => h.2.2.1) (hev_tail.mono fun _ h => h.2.2.2.1)
  have htail_vec_lim : Tendsto (fun j => ∫ w, u_tail j w • w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto
        (fun j => M_diam * ((ns j : ℝ) ^ (((k : ℝ) + 1) / 2) * Real.exp (-c_out * (ns j : ℝ))))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (((k : ℝ) + 1) / 2) c_out hc_out_pos).comp hns_atTop).const_mul M_diam
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => norm_nonneg _)
      (hev_tail.mono fun _ h => h.2.2.2.2)
  have hev_loc_int : ∀ᶠ j in atTop,
      Integrable (u_loc j) volume ∧ Integrable (fun w => u_loc j w • w) volume := by
    filter_upwards [hev_dom] with j ⟨hasm, hbd⟩
    refine ⟨?_, ?_⟩
    · refine (hint_env0.const_mul (2 * prior θ₀)).mono' hasm (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (hbd w).1]
      exact (hbd w).2
    · refine (hint_env1.const_mul (2 * prior θ₀)).mono'
        (hasm.smul continuous_id.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hbd w).1]
      calc
        u_loc j w * ‖w‖ ≤ ((2 * prior θ₀) * Real.exp (-(c_I / 4) * ‖w‖ ^ 2)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hbd w).2 (norm_nonneg w)
        _ = (2 * prior θ₀) * (‖w‖ * Real.exp (-(c_I / 4) * ‖w‖ ^ 2)) := by ring
  set Z_lim : ℝ := prior θ₀ * ((2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2))
  have hZ_lim_pos : 0 < Z_lim := by
    dsimp [Z_lim]
    exact mul_pos hprior_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos hI.det_pos _))
  have hu_int_lim : Tendsto (fun j => ∫ w, u_seq j w) atTop (𝓝 Z_lim) := by
    have hsum := hloc_int_lim.add htail_int_lim
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hev_loc_int, hev_tail] with j ⟨hloc_i, _⟩ ⟨htail_i, _, _, _, _⟩
    simp_rw [hu_split j]
    exact (integral_add hloc_i htail_i).symm
  have hu_vec_lim : Tendsto (fun j => ∫ w, u_seq j w • w) atTop (𝓝 0) := by
    have hsum := hloc_vec_lim.add htail_vec_lim
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hev_loc_int, hev_tail] with j ⟨_, hloc_vi⟩ ⟨_, htail_vi, _, _, _⟩
    have hrw : (fun w => u_seq j w • w) = fun w => u_loc j w • w + u_tail j w • w := by
      ext w; rw [hu_split j w, add_smul]
    rw [hrw]
    exact (integral_add hloc_vi htail_vi).symm
  have hev_u_pos : ∀ᶠ j in atTop, 0 < ∫ w, u_seq j w :=
    hu_int_lim.eventually (lt_mem_nhds hZ_lim_pos)
  have hev_n1 : ∀ᶠ j in atTop, 1 ≤ ns j :=
    hns.tendsto_atTop.eventually (eventually_ge_atTop 1)
  refine ⟨fun ζ => ?_, ?_⟩
  · have hdiv_lim : Tendsto (fun j => u_seq j ζ / ∫ w, u_seq j w) atTop
        (𝓝 ((prior θ₀ * Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2)) / Z_lim)) :=
      (hu_pt ζ).div hu_int_lim hZ_lim_pos.ne'
    have htarget_eq :
        (prior θ₀ * Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2)) / Z_lim =
          (2 * Real.pi) ^ (-(k : ℝ) / 2) * I.det ^ ((1 : ℝ) / 2) *
            Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2) := by
      dsimp [Z_lim]
      have h1 : ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ (-(k : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg (by positivity)]
      have h2 : (I.det ^ (-(1 : ℝ) / 2))⁻¹ = I.det ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_neg hI.det_pos.le, show -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 from by ring]
      calc
        prior θ₀ * Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2) /
            (prior θ₀ * ((2 * Real.pi) ^ ((k : ℝ) / 2) * I.det ^ (-(1 : ℝ) / 2)))
          = ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * (I.det ^ (-(1 : ℝ) / 2))⁻¹ *
              Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2) := by
            field_simp [hprior_pos.ne',
              (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) ((k : ℝ) / 2)).ne',
              (Real.rpow_pos_of_pos hI.det_pos (-(1 : ℝ) / 2)).ne']
        _ = (2 * Real.pi) ^ (-(k : ℝ) / 2) * I.det ^ ((1 : ℝ) / 2) *
              Real.exp (-(ζ.ofLp ⬝ᵥ I *ᵥ ζ.ofLp) / 2) := by rw [h1, h2]
    rw [htarget_eq] at hdiv_lim
    refine hdiv_lim.congr' ?_
    filter_upwards [hev_reg, hev_u_pos, hev_n1] with j ⟨hcont_j, _, _, _⟩ hu_pos_j hn1_j
    exact ((recenter_ratio_and_mean_eq hΘ_compact (hL_exp j) hcont_j hprior_int
      hn1_j hu_pos_j).2.1 ζ).symm
  · have hmean_lim : Tendsto (fun j => -((∫ w, u_seq j w)⁻¹ • ∫ w, u_seq j w • w))
        atTop (𝓝 (-((Z_lim)⁻¹ • (0 : EuclideanSpace ℝ (Fin k))))) :=
      ((hu_int_lim.inv₀ hZ_lim_pos.ne').smul hu_vec_lim).neg
    simp only [smul_zero, neg_zero] at hmean_lim
    refine hmean_lim.congr' ?_
    filter_upwards [hev_reg, hev_u_pos, hev_n1] with j ⟨hcont_j, _, _, _⟩ hu_pos_j hn1_j
    exact (recenter_ratio_and_mean_eq hΘ_compact (hL_exp j) hcont_j hprior_int
      hn1_j hu_pos_j).2.2.symm

end Hansen_PSE.Ch16
