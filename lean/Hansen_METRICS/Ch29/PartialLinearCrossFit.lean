/-
ECON Theorem 29.6. The fold Gram matrices are entrywise close to the
population Gram, which transfers the restricted-eigenvalue bound to every
training sample and bounds the held-out prediction norms. On the fold score
events the per-fold remainders are of the sparse rate. Summing over the
finitely many folds and the treatment-error weak law along `K * m` give the
inputs of `partialLinear_ratio_of_oracle`.
-/

import Hansen_METRICS.Ch29.PartialLinearVarianceInputs
import Hansen_METRICS.Ch29.PartialLinearCrossFitEvents

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology InnerProductSpace

open Hansen_PSE.Common

namespace Hansen_METRICS.Ch29
def foldDesign {Ω Ζ : Type*} (Z : ℕ → Ω → Ζ) {p : ℕ → ℕ}
    (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))) (N m : ℕ)
    (index : Fin m → ℕ) (ω : Ω) : Matrix (Fin m) (Fin (p N)) ℝ :=
  Matrix.of fun i j => (x N (Z (index i) ω)).ofLp j

def foldResponses {Ω Ζ : Type*} (Z : ℕ → Ω → Ζ) (e V : Ζ → ℝ)
    {p : ℕ → ℕ} (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ : ℝ) (N m : ℕ)
    (index : Fin m → ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  let X := foldDesign Z x N m index ω
  let D := designMap X (γ N) + WithLp.toLp 2 (fun i => V (Z (index i) ω))
  let Y := θ • D + designMap X (β N) + WithLp.toLp 2 (fun i => e (Z (index i) ω))
  (D, Y)


def foldFitL1 {Ω Ζ : Type*} {p : ℕ → ℕ}
    (Z : ℕ → Ω → Ζ) (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ : ℝ) {K : ℕ}
    (train : ∀ (m : ℕ), Fin K → Fin ((K - 1) * m) ↪ Fin (K * m))
    (fitγ fitη : ∀ (m : ℕ), Fin K →
      Matrix (Fin ((K - 1) * m)) (Fin (p (K * m))) ℝ →
      EuclideanSpace ℝ (Fin ((K - 1) * m)) → EuclideanSpace ℝ (Fin (p (K * m))))
    (m : ℕ) (ω : Ω) (k : Fin K) : ℝ :=
  let n₀ := (K - 1) * m
  let index := fun i => (train m k i).val
  let X := foldDesign Z x (K * m) n₀ index ω
  let z := foldResponses Z e V x β γ θ (K * m) n₀ index ω
  l1Norm (fitγ m k X z.1 - γ (K * m)) +
    l1Norm (fitη m k X z.2 - (β (K * m) + θ • γ (K * m)))

private theorem foldFitL1_nonneg {Ω Ζ : Type*} {p : ℕ → ℕ}
    (Z : ℕ → Ω → Ζ) (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ : ℝ) {K : ℕ}
    (train : ∀ (m : ℕ), Fin K → Fin ((K - 1) * m) ↪ Fin (K * m))
    (fitγ fitη : ∀ (m : ℕ), Fin K →
      Matrix (Fin ((K - 1) * m)) (Fin (p (K * m))) ℝ →
      EuclideanSpace ℝ (Fin ((K - 1) * m)) → EuclideanSpace ℝ (Fin (p (K * m))))
    (m : ℕ) (ω : Ω) (k : Fin K) :
    0 ≤ foldFitL1 Z e V x β γ θ train fitγ fitη m ω k :=
  add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _)


/-- ECON Theorem 29.6. Helper: the held-out indices of a fold lie in the full sample. -/
theorem pl_heldout_lt {K m : ℕ} (k : Fin K) (i : Fin m) : k.val * m + i.val < K * m :=
  calc k.val * m + i.val < k.val * m + m := by have := i.isLt; omega
    _ = (k.val + 1) * m := by ring
    _ ≤ K * m := Nat.mul_le_mul_right m k.isLt

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 29.6. Helper: on the full-sample restricted-eigenvalue and Gram events
and the fold events, the held-out fitted denominator and score of one fold are within the
sparse rate of their oracle values. -/
theorem pl_cf_fold_step {n₀ m d N : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m) (hmn : m ≤ n₀)
    (hd : 2 ≤ d) (Xf : Matrix (Fin N) (Fin d) ℝ) (Xtr : Matrix (Fin n₀) (Fin d) ℝ)
    (Xte : Matrix (Fin m) (Fin d) ℝ) (Gp : Fin d → Fin d → ℝ)
    (γ0 β0 g h : EuclideanSpace ℝ (Fin d)) (Vtr etr : EuclideanSpace ℝ (Fin n₀))
    (Vte ete : EuclideanSpace ℝ (Fin m)) {θ c Cγ Cη s τ : ℝ}
    (hc : 0 < c) (hCγ : 0 < Cγ) (hCη : 0 < Cη) (hτ : 0 ≤ τ)
    (hsγ : ((coefficientSupport γ0).card : ℝ) ≤ s)
    (hsη : ((coefficientSupport (β0 + θ • γ0)).card : ℝ) ≤ s)
    (hsmall : 32 * (τ * s) ≤ c ^ 2 / 2)
    (hRE1 : RestrictedEigenvalue Xf (coefficientSupport γ0) (c ^ 2) 3)
    (hRE2 : RestrictedEigenvalue Xf (coefficientSupport (β0 + θ • γ0)) (c ^ 2) 3)
    (hf : ∀ j l, |(N : ℝ)⁻¹ * ∑ r : Fin N, Xf r j * Xf r l - Gp j l| ≤ τ)
    (htr : ∀ j l, |(n₀ : ℝ)⁻¹ * ∑ r : Fin n₀, Xtr r j * Xtr r l - Gp j l| ≤ τ)
    (hte : ∀ j l, |(m : ℝ)⁻¹ * ∑ r : Fin m, Xte r j * Xte r l - Gp j l| ≤ τ)
    (hV : linfNorm (designMap Xtrᵀ Vtr) ≤ Cγ * Real.sqrt ((n₀ : ℝ) * Real.log d) / 4)
    (heV : linfNorm (designMap Xtrᵀ (etr + θ • Vtr)) ≤
      Cη * Real.sqrt ((n₀ : ℝ) * Real.log d) / 4)
    (hVte : linfNorm (designMap Xteᵀ Vte) ≤ Cγ * Real.sqrt ((m : ℝ) * Real.log d) / 4)
    (hete : linfNorm (designMap Xteᵀ ete) ≤ Cη * Real.sqrt ((m : ℝ) * Real.log d) / 4)
    (hg : IsLassoEstimator Xtr (designMap Xtr γ0 + Vtr)
      (Cγ * Real.sqrt ((n₀ : ℝ) * Real.log d) / (2 * n₀)) g)
    (hh : IsLassoEstimator Xtr (θ • (designMap Xtr γ0 + Vtr) + designMap Xtr β0 + etr)
      (Cη * Real.sqrt ((n₀ : ℝ) * Real.log d) / (2 * n₀)) h) :
    |⟪(designMap Xte γ0 + Vte) - designMap Xte g,
        (designMap Xte γ0 + Vte) - designMap Xte g⟫_ℝ - ⟪Vte, Vte⟫_ℝ| ≤
      ((3 * Cγ ^ 2 + 9 / 4 * Cγ ^ 2) / (c ^ 2 / 2)) * (s * Real.log d) +
        (72 * Cγ ^ 2 / (c ^ 2 / 2) ^ 2) * (τ * s ^ 2 * Real.log d) ∧
    |⟪(designMap Xte γ0 + Vte) - designMap Xte g,
        (θ • (designMap Xte γ0 + Vte) + designMap Xte β0 + ete) - designMap Xte h⟫_ℝ -
        θ * ⟪(designMap Xte γ0 + Vte) - designMap Xte g,
          (designMap Xte γ0 + Vte) - designMap Xte g⟫_ℝ - ⟪Vte, ete⟫_ℝ| ≤
      ((3 * Cγ * Cη + 3 / 2 * |θ| * Cγ ^ 2 + 9 / 8 * (Cγ ^ 2 + Cη ^ 2) +
        9 / 4 * |θ| * Cγ ^ 2) / (c ^ 2 / 2)) * (s * Real.log d) +
        ((36 * (Cγ ^ 2 + Cη ^ 2) + 72 * |θ| * Cγ ^ 2) / (c ^ 2 / 2) ^ 2) *
          (τ * s ^ 2 * Real.log d) := by
  have hsm : ∀ S : Finset (Fin d), (S.card : ℝ) ≤ s → 32 * (S.card : ℝ) * τ ≤ c ^ 2 / 2 :=
    fun S hS => by nlinarith [mul_le_mul_of_nonneg_right hS hτ]
  exact pl_cf_event_estimates hn₀ hm hmn hd Xtr Xte γ0 β0 g h Vtr etr Vte ete hc hCγ hCη hτ
    hsγ hsη (pl_re_transfer Xtr Xf Gp _ hτ htr hf (hsm _ hsγ) hRE1)
    (pl_re_transfer Xtr Xf Gp _ hτ htr hf (hsm _ hsη) hRE2) hV heV hVte hete
    (fun v => pl_heldout_prediction Xtr Xte Gp htr hte v) hg hh

set_option maxHeartbeats 8000000 in
/-- ECON Theorem 29.6. The foldwise coefficient errors and the four inputs of `partialLinear_ratio_of_oracle` for the
equal-fold cross-fitted estimator. -/
theorem pl_cross_fit_inputs_with_l1 {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (K : ℕ) (hK : 2 ≤ K)
    (train : ∀ (m : ℕ), Fin K → Fin ((K - 1) * m) ↪ Fin (K * m))
    (_hTrain : ∀ (m : ℕ) (k : Fin K) (j : Fin (K * m)),
      j ∈ Set.range (train m k) ↔ j.val / m ≠ k.val)
    (fitγ fitη : ∀ (m : ℕ), Fin K →
      Matrix (Fin ((K - 1) * m)) (Fin (p (K * m))) ℝ →
      EuclideanSpace ℝ (Fin ((K - 1) * m)) → EuclideanSpace ℝ (Fin (p (K * m))))
    (hMeasγ : ∀ m k, Measurable (Function.uncurry (fitγ m k)))
    (hMeasη : ∀ m k, Measurable (Function.uncurry (fitη m k)))
    (hFit : ∀ (m : ℕ), 0 < m → ∀ (k : Fin K), ∀ᵐ ω ∂μ,
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let X := foldDesign Z x (K * m) n₀ index ω
      let z := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      IsLassoEstimator X z.1 (Cγ * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitγ m k X z.1) ∧
      IsLassoEstimator X z.2 (Cη * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitη m k X z.2)) :
    let resid := fun (m : ℕ) (ω : Ω) (k : Fin K) =>
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let Xtrain := foldDesign Z x (K * m) n₀ index ω
      let zTrain := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      let heldout := fun i : Fin m => k.val * m + i.val
      let Xtest := foldDesign Z x (K * m) m heldout ω
      let zTest := foldResponses Z e V x β γ θ (K * m) m heldout ω
      (zTest.1 - designMap Xtest (fitγ m k Xtrain zTrain.1), zTest.2 - designMap Xtest (fitη m k Xtrain zTrain.2))
    let θhat := fun (m : ℕ) (ω : Ω) =>
      (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ) /
        (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ)
    let N (m : ℕ) := K*m
    let T (m : ℕ) (ω : Ω) := Real.sqrt (N m) * (θhat m ω - θ)
    let J (m : ℕ) (ω : Ω) := (N m : ℝ)⁻¹ * ∑ j : Fin K, ⟪(resid m ω j).1, (resid m ω j).1⟫_ℝ
    let D (m : ℕ) (ω : Ω) := if J m ω = 0 then 1 else J m ω
    let U (m : ℕ) (ω : Ω) := D m ω * T m ω
    (∀ m, AEMeasurable (U m) μ) ∧ (∀ m, AEMeasurable (D m) μ) ∧
      TendstoInMeasure μ
        (U - fun m ω => (Real.sqrt (N m))⁻¹ * ∑ i ∈ Finset.range (N m), V (Z i ω) * e (Z i ω))
        atTop 0 ∧ TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ) ∧
      TendstoInMeasure μ (fun m ω => ∑ k, foldFitL1 Z e V x β γ θ train fitγ fitη m ω k)
        atTop (fun _ => 0) := by
  intro resid θhat N T J D U
  have hK0 : 0 < K := by omega
  have hK1 : 0 < K - 1 := by omega
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [eventually_ge_atTop a] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left _ hK0)
  -- abbreviations
  let trIdx : ∀ m, Fin K → Fin ((K - 1) * m) → ℕ := fun m k i => (train m k i).val
  let teIdx : ∀ m, Fin K → Fin m → ℕ := fun m k i => k.val * m + i.val
  let L : ℕ → ℝ := fun m => Real.log (p (K * m))
  let s : ℕ → ℝ := fun m =>
    (((coefficientSupport (β (K * m))).card + (coefficientSupport (γ (K * m))).card : ℕ) : ℝ)
  let r : ℕ → ℝ := fun m => s m * L m / Real.sqrt ((K * m : ℕ) : ℝ)
  let τ : ℕ → ℝ := fun m => Real.sqrt (6 * L m / m)
  let bV : ℝ := ∫ ω, V (Z 0 ω) ^ 2 ∂μ
  let Avg : ℕ → Ω → ℝ := fun m ω =>
    (N m : ℝ)⁻¹ * ∑ i ∈ Finset.range (N m), (V (Z i ω)) ^ 2
  let O : ℕ → Ω → ℝ := fun m ω =>
    (Real.sqrt (N m))⁻¹ * ∑ i ∈ Finset.range (N m), V (Z i ω) * e (Z i ω)
  let Gp : ∀ m, Fin (p (K * m)) → Fin (p (K * m)) → ℝ := fun m j l =>
    ∫ ω', (x (K * m) (Z 0 ω')).ofLp j * (x (K * m) (Z 0 ω')).ofLp l ∂μ
  let Kd1 : ℝ := (3 * Cγ ^ 2 + 9 / 4 * Cγ ^ 2) / (c ^ 2 / 2)
  let Kd2 : ℝ := 72 * Cγ ^ 2 / (c ^ 2 / 2) ^ 2
  let Kn1 : ℝ := (3 * Cγ * Cη + 3 / 2 * |θ| * Cγ ^ 2 + 9 / 8 * (Cγ ^ 2 + Cη ^ 2) +
    9 / 4 * |θ| * Cγ ^ 2) / (c ^ 2 / 2)
  let Kn2 : ℝ := (36 * (Cγ ^ 2 + Cη ^ 2) + 72 * |θ| * Cγ ^ 2) / (c ^ 2 / 2) ^ 2
  let ρ1 : ℕ → ℝ := fun m => (K : ℝ) * (Kn1 * r m + Kn2 * Real.sqrt (6 * K) * r m ^ 2)
  let ρ2 : ℕ → ℝ := fun m => (K : ℝ) * (Kd1 * r m + Kd2 * Real.sqrt (6 * K) * r m ^ 2)
  let Xf : ∀ m, Ω → Matrix (Fin (K * m)) (Fin (p (K * m))) ℝ := fun m ω =>
    Matrix.of fun (i : Fin (K * m)) (j : Fin (p (K * m))) => (x (K * m) (Z i.val ω)).ofLp j
  let Xtr : ∀ m, Fin K → Ω → Matrix (Fin ((K - 1) * m)) (Fin (p (K * m))) ℝ :=
    fun m k ω => foldDesign Z x (K * m) ((K - 1) * m) (trIdx m k) ω
  let Xte : ∀ m, Fin K → Ω → Matrix (Fin m) (Fin (p (K * m))) ℝ :=
    fun m k ω => foldDesign Z x (K * m) m (teIdx m k) ω
  let Vtr : ∀ m, Fin K → Ω → EuclideanSpace ℝ (Fin ((K - 1) * m)) := fun m k ω =>
    WithLp.toLp 2 (fun i => V (Z (trIdx m k i) ω))
  let etr : ∀ m, Fin K → Ω → EuclideanSpace ℝ (Fin ((K - 1) * m)) := fun m k ω =>
    WithLp.toLp 2 (fun i => e (Z (trIdx m k i) ω))
  let Vte : ∀ m, Fin K → Ω → EuclideanSpace ℝ (Fin m) := fun m k ω =>
    WithLp.toLp 2 (fun i => V (Z (teIdx m k i) ω))
  let ete : ∀ m, Fin K → Ω → EuclideanSpace ℝ (Fin m) := fun m k ω =>
    WithLp.toLp 2 (fun i => e (Z (teIdx m k i) ω))
  -- events
  let E1 : ℕ → Set Ω := fun m =>
    {ω | RestrictedEigenvalue (Xf m ω) (coefficientSupport (γ (K * m))) (c ^ 2) 3}
  let E2 : ℕ → Set Ω := fun m =>
    {ω | RestrictedEigenvalue (Xf m ω) (coefficientSupport (β (K * m) + θ • γ (K * m))) (c ^ 2) 3}
  let E3 : ℕ → Set Ω := fun m => {ω | ∀ j l : Fin (p (K * m)),
    |((K * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (K * m),
      (x (K * m) (Z i.val ω)).ofLp j * (x (K * m) (Z i.val ω)).ofLp l - Gp m j l| ≤ τ m}
  let A : ℕ → Set Ω := fun m => {ω | dist (Avg m ω) bV < bV / 2}
  let Ftr : ℕ → Fin K → Set Ω := fun m k => {ω | ∀ j l : Fin (p (K * m)),
    |(((K - 1) * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin ((K - 1) * m),
      (x (K * m) (Z (trIdx m k i) ω)).ofLp j * (x (K * m) (Z (trIdx m k i) ω)).ofLp l -
        Gp m j l| ≤ τ m}
  let Fte : ℕ → Fin K → Set Ω := fun m k => {ω | ∀ j l : Fin (p (K * m)),
    |(m : ℝ)⁻¹ * ∑ i : Fin m,
      (x (K * m) (Z (teIdx m k i) ω)).ofLp j * (x (K * m) (Z (teIdx m k i) ω)).ofLp l -
        Gp m j l| ≤ τ m}
  let S1 : ℕ → Fin K → Set Ω := fun m k => {ω | linfNorm (designMap (Xtr m k ω)ᵀ (Vtr m k ω)) ≤
    Cγ * Real.sqrt ((((K - 1) * m : ℕ) : ℝ) * Real.log (p (K * m))) / 4}
  let S2 : ℕ → Fin K → Set Ω := fun m k =>
    {ω | linfNorm (designMap (Xtr m k ω)ᵀ (etr m k ω + θ • Vtr m k ω)) ≤
      Cη * Real.sqrt ((((K - 1) * m : ℕ) : ℝ) * Real.log (p (K * m))) / 4}
  let S3 : ℕ → Fin K → Set Ω := fun m k => {ω | linfNorm (designMap (Xte m k ω)ᵀ (Vte m k ω)) ≤
    Cγ * Real.sqrt ((m : ℝ) * Real.log (p (K * m))) / 4}
  let S4 : ℕ → Fin K → Set Ω := fun m k => {ω | linfNorm (designMap (Xte m k ω)ᵀ (ete m k ω)) ≤
    Cη * Real.sqrt ((m : ℝ) * Real.log (p (K * m))) / 4}
  let F : ℕ → Fin K → Set Ω := fun m k => {ω |
    IsLassoEstimator (Xtr m k ω) (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω)
      (Cγ * Real.sqrt ((((K - 1) * m : ℕ) : ℝ) * Real.log (p (K * m))) /
        (2 * (((K - 1) * m : ℕ) : ℝ)))
      (fitγ m k (Xtr m k ω) (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω)) ∧
    IsLassoEstimator (Xtr m k ω)
      (θ • (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) + designMap (Xtr m k ω) (β (K * m)) +
        etr m k ω)
      (Cη * Real.sqrt ((((K - 1) * m : ℕ) : ℝ) * Real.log (p (K * m))) /
        (2 * (((K - 1) * m : ℕ) : ℝ)))
      (fitη m k (Xtr m k ω) (θ • (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) +
        designMap (Xtr m k ω) (β (K * m)) + etr m k ω))}
  let Fold : ℕ → Fin K → Set Ω := fun m k =>
    Ftr m k ∩ Fte m k ∩ S1 m k ∩ S2 m k ∩ S3 m k ∩ S4 m k ∩ F m k
  let G : ℕ → Set Ω := fun m => E1 m ∩ E2 m ∩ E3 m ∩ A m ∩ ⋂ k, Fold m k
  -- basic facts
  have hr : Tendsto r atTop (𝓝 0) := by exact hModel.sparse.comp hN
  have hb : 0 < bV := hModel.treatment_nonzero
  have hc : 0 < c := hModel.first_stage_RE.constant_pos
  have hσ0 : (0 : ℝ) ≤ σ2 := σ2.coe_nonneg
  have hAvg : TendstoInMeasure μ Avg atTop (fun _ => bV) :=
    partialLinear_oracle_jacobian hModel hN
  have hP : Tendsto (fun m => p (K * m)) atTop atTop := by
    exact hModel.dimension_grows.comp hN
  have hρ1 : Tendsto ρ1 atTop (𝓝 0) := by
    have h := ((hr.const_mul Kn1).add ((hr.pow 2).const_mul (Kn2 * Real.sqrt (6 * K)))).const_mul
      (K : ℝ)
    rw [show (K : ℝ) * (Kn1 * 0 + Kn2 * Real.sqrt (6 * K) * 0 ^ 2) = 0 by ring] at h
    exact h
  have hρ2 : Tendsto ρ2 atTop (𝓝 0) := by
    have h := ((hr.const_mul Kd1).add ((hr.pow 2).const_mul (Kd2 * Real.sqrt (6 * K)))).const_mul
      (K : ℝ)
    rw [show (K : ℝ) * (Kd1 * 0 + Kd2 * Real.sqrt (6 * K) * 0 ^ 2) = 0 by ring] at h
    exact h
  have hKd1 : 0 ≤ Kd1 := by show 0 ≤ (3 * Cγ ^ 2 + 9 / 4 * Cγ ^ 2) / (c ^ 2 / 2); positivity
  have hKd2 : 0 ≤ Kd2 := by show 0 ≤ 72 * Cγ ^ 2 / (c ^ 2 / 2) ^ 2; positivity
  have hKn1 : 0 ≤ Kn1 := by
    show 0 ≤ (3 * Cγ * Cη + 3 / 2 * |θ| * Cγ ^ 2 + 9 / 8 * (Cγ ^ 2 + Cη ^ 2) +
      9 / 4 * |θ| * Cγ ^ 2) / (c ^ 2 / 2)
    positivity
  have hKn2 : 0 ≤ Kn2 := by
    show 0 ≤ (36 * (Cγ ^ 2 + Cη ^ 2) + 72 * |θ| * Cγ ^ 2) / (c ^ 2 / 2) ^ 2
    positivity
  -- measurability
  have hXf (m : ℕ) : Measurable (Xf m) :=
    pl_design_measurable hModel.sample_measurable hModel.covariate_measurable (K * m)
  have hXtr (m : ℕ) (k : Fin K) : Measurable (Xtr m k) := by
    exact pl_fold_design_measurable hModel.sample_measurable hModel.covariate_measurable
      (K * m) ((K - 1) * m) (trIdx m k)
  have hXte (m : ℕ) (k : Fin K) : Measurable (Xte m k) := by
    exact pl_fold_design_measurable hModel.sample_measurable hModel.covariate_measurable
      (K * m) m (teIdx m k)
  have hVtr (m : ℕ) (k : Fin K) : Measurable (Vtr m k) :=
    pl_fold_vec_measurable hModel.treatment_error_measurable hModel.sample_measurable _ _
  have hetr (m : ℕ) (k : Fin K) : Measurable (etr m k) :=
    pl_fold_vec_measurable hModel.outcome_error_measurable hModel.sample_measurable _ _
  have hVte (m : ℕ) (k : Fin K) : Measurable (Vte m k) :=
    pl_fold_vec_measurable hModel.treatment_error_measurable hModel.sample_measurable _ _
  have hete (m : ℕ) (k : Fin K) : Measurable (ete m k) :=
    pl_fold_vec_measurable hModel.outcome_error_measurable hModel.sample_measurable _ _
  have hz1 (m : ℕ) (k : Fin K) :
      Measurable fun ω => designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω :=
    (pl_designMap_measurable (hXtr m k) measurable_const).add (hVtr m k)
  have hz2 (m : ℕ) (k : Fin K) : Measurable fun ω =>
      θ • (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) + designMap (Xtr m k ω) (β (K * m)) +
        etr m k ω :=
    (((hz1 m k).const_smul θ).add (pl_designMap_measurable (hXtr m k) measurable_const)).add
      (hetr m k)
  have hgm (m : ℕ) (k : Fin K) : Measurable fun ω =>
      fitγ m k (Xtr m k ω) (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) :=
    (hMeasγ m k).comp ((hXtr m k).prodMk (hz1 m k))
  have hhm (m : ℕ) (k : Fin K) : Measurable fun ω =>
      fitη m k (Xtr m k ω) (θ • (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) +
        designMap (Xtr m k ω) (β (K * m)) + etr m k ω) :=
    (hMeasη m k).comp ((hXtr m k).prodMk (hz2 m k))
  have hr1 (m : ℕ) (k : Fin K) : Measurable fun ω => (resid m ω k).1 := by
    have h : Measurable fun ω => (designMap (Xte m k ω) (γ (K * m)) + Vte m k ω) -
        designMap (Xte m k ω)
          (fitγ m k (Xtr m k ω) (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω)) :=
      ((pl_designMap_measurable (hXte m k) measurable_const).add (hVte m k)).sub
        (pl_designMap_measurable (hXte m k) (hgm m k))
    exact h
  have hr2 (m : ℕ) (k : Fin K) : Measurable fun ω => (resid m ω k).2 := by
    have h : Measurable fun ω => (θ • (designMap (Xte m k ω) (γ (K * m)) + Vte m k ω) +
        designMap (Xte m k ω) (β (K * m)) + ete m k ω) -
        designMap (Xte m k ω) (fitη m k (Xtr m k ω)
          (θ • (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) +
            designMap (Xtr m k ω) (β (K * m)) + etr m k ω)) :=
      (((((pl_designMap_measurable (hXte m k) measurable_const).add (hVte m k)).const_smul θ).add
        (pl_designMap_measurable (hXte m k) measurable_const)).add (hete m k)).sub
        (pl_designMap_measurable (hXte m k) (hhm m k))
    exact h
  have hQm (m : ℕ) : Measurable fun ω => ∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ :=
    Finset.measurable_sum _ fun k _ =>
      continuous_inner.measurable.comp ((hr1 m k).prodMk (hr1 m k))
  have hPm (m : ℕ) : Measurable fun ω => ∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ :=
    Finset.measurable_sum _ fun k _ =>
      continuous_inner.measurable.comp ((hr1 m k).prodMk (hr2 m k))
  have hJm (m : ℕ) : Measurable (J m) := (hQm m).const_mul _
  have hθm (m : ℕ) : Measurable (θhat m) := (hPm m).div (hQm m)
  have hTm (m : ℕ) : Measurable (T m) := measurable_const.mul ((hθm m).sub measurable_const)
  have hDmeas (m : ℕ) : Measurable (D m) :=
    Measurable.ite (measurableSet_eq_fun (hJm m) measurable_const) measurable_const (hJm m)
  have hUm (m : ℕ) : Measurable (U m) := (hDmeas m).mul (hTm m)
  -- event probabilities
  have hE1 : Tendsto (fun m => μ (E1 m)ᶜ) atTop (𝓝 0) :=
    pl_compl_tendsto (s := E1) (fun m => measurableSet_restrictedEigenvalue (hXf m) _ _ _)
      (by exact hModel.first_stage_RE.restricted_eigenvalue_probability.comp hN)
  have hE2 : Tendsto (fun m => μ (E2 m)ᶜ) atTop (𝓝 0) :=
    pl_compl_tendsto (s := E2) (fun m => measurableSet_restrictedEigenvalue (hXf m) _ _ _)
      (by exact hModel.reduced_form_RE.restricted_eigenvalue_probability.comp hN)
  have hE3 : Tendsto (fun m => μ (E3 m)ᶜ) atTop (𝓝 0) := by
    refine (pl_gram_event_tendsto hModel hK0 (q := fun m => K * m)
      (fun m => Nat.le_mul_of_pos_left m hK0) (fun m i => i.val)
      (fun m => Fin.val_injective)).congr fun m => ?_
    congr 1
    ext ω
    simp only [E3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
    rfl
  have hA : Tendsto (fun m => μ (A m)ᶜ) atTop (𝓝 0) := by
    refine ((tendstoInMeasure_iff_dist.1 hAvg) (bV / 2) (half_pos hb)).congr fun m => ?_
    congr 1
    ext ω
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hFold (k : Fin K) : Tendsto (fun m => μ (Fold m k)ᶜ) atTop (𝓝 0) := by
    have hFtr : Tendsto (fun m => μ (Ftr m k)ᶜ) atTop (𝓝 0) := by
      refine (pl_gram_event_tendsto hModel hK0 (q := fun m => (K - 1) * m)
        (fun m => Nat.le_mul_of_pos_left m hK1) (fun m i => (train m k i).val)
        (fun m _ _ h => (train m k).injective (Fin.ext h))).congr fun m => ?_
      congr 1
      ext ω
      simp only [Ftr, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
      rfl
    have hFte : Tendsto (fun m => μ (Fte m k)ᶜ) atTop (𝓝 0) := by
      refine (pl_gram_event_tendsto hModel hK0 (q := fun m => m)
        (fun m => le_refl m) (fun m i => k.val * m + i.val)
        (fun m _ _ h => Fin.ext (Nat.add_left_cancel h))).congr fun m => ?_
      congr 1
      ext ω
      simp only [Fte, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
      rfl
    have hS1 : Tendsto (fun m => μ (S1 m k)ᶜ) atTop (𝓝 0) := by
      refine (pl_sub_score_tendsto hModel hσ hK0 (q := fun m => (K - 1) * m)
        (fun m hm => Nat.mul_pos hK1 hm) (fun m => train m k) (fun m => (train m k).injective)
        0 1 Cγ hCγ (by norm_num) (by norm_num; linarith)).congr fun m => ?_
      congr 1
      ext ω
      simp only [S1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, zero_smul, zero_add, one_smul]
      rfl
    have hS2 : Tendsto (fun m => μ (S2 m k)ᶜ) atTop (𝓝 0) := by
      refine (pl_sub_score_tendsto hModel hσ hK0 (q := fun m => (K - 1) * m)
        (fun m hm => Nat.mul_pos hK1 hm) (fun m => train m k) (fun m => (train m k).injective)
        1 θ Cη hCη (by positivity)
        (by rw [show (32 : ℝ) * ((1 ^ 2 + θ ^ 2) * σ2) = 32 * (1 + θ ^ 2) * σ2 by ring]
            exact hTuneη)).congr fun m => ?_
      congr 1
      ext ω
      simp only [S2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, one_smul]
      rfl
    have hS3 : Tendsto (fun m => μ (S3 m k)ᶜ) atTop (𝓝 0) := by
      refine (pl_sub_score_tendsto hModel hσ hK0 (q := fun m => m) (fun m hm => hm)
        (fun m i => ⟨k.val * m + i.val, pl_heldout_lt k i⟩)
        (fun m _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
        0 1 Cγ hCγ (by norm_num) (by norm_num; linarith)).congr fun m => ?_
      congr 1
      ext ω
      simp only [S3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, zero_smul, zero_add, one_smul]
      rfl
    have hS4 : Tendsto (fun m => μ (S4 m k)ᶜ) atTop (𝓝 0) := by
      refine (pl_sub_score_tendsto hModel hσ hK0 (q := fun m => m) (fun m hm => hm)
        (fun m i => ⟨k.val * m + i.val, pl_heldout_lt k i⟩)
        (fun m _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
        1 0 Cη hCη (by norm_num) (by nlinarith [mul_nonneg (sq_nonneg θ) hσ0])).congr
        fun m => ?_
      congr 1
      ext ω
      simp only [S4, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, zero_smul, add_zero, one_smul]
      rfl
    have hF : Tendsto (fun m => μ (F m k)ᶜ) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      have h := hFit m hm k
      rw [ae_iff] at h
      exact h.symm
    exact pl_inter_compl_tendsto (pl_inter_compl_tendsto (pl_inter_compl_tendsto
      (pl_inter_compl_tendsto (pl_inter_compl_tendsto (pl_inter_compl_tendsto hFtr hFte) hS1)
        hS2) hS3) hS4) hF
  have hG : Tendsto (fun m => μ (G m)ᶜ) atTop (𝓝 0) :=
    pl_inter_compl_tendsto (pl_inter_compl_tendsto (pl_inter_compl_tendsto
      (pl_inter_compl_tendsto hE1 hE2) hE3) hA)
      (pl_iInter_compl_tendsto (A := fun k m => Fold m k) hFold)
  -- eventual conditions
  have hsm1 : ∀ᶠ m in atTop, 32 * (Real.sqrt (6 * K) * r m) < c ^ 2 / 2 := by
    have h := hr.const_mul (32 * Real.sqrt (6 * K))
    rw [mul_zero] at h
    filter_upwards [(tendsto_order.1 h).2 _ (half_pos (pow_pos hc 2))] with m hm
    linarith
  have hsm2 : ∀ᶠ m in atTop, ρ2 m < bV / 2 := (tendsto_order.1 hρ2).2 _ (half_pos hb)
  have key : ∀ᶠ m in atTop, ∀ ω ∈ G m,
      J m ω ≠ 0 ∧ |U m ω - O m ω| ≤ ρ1 m ∧ |J m ω - Avg m ω| ≤ ρ2 m := by
    filter_upwards [eventually_gt_atTop 0, hP.eventually_ge_atTop 4, hsm1, hsm2]
      with m hm hp4 hs1 hs2
    intro ω hω
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h7⟩, hfold⟩ := hω
    have hfold' := Set.mem_iInter.1 hfold
    have hKm0 : 0 < K * m := Nat.mul_pos hK0 hm
    have hd2 : 2 ≤ p (K * m) := by omega
    have hL1 : 1 ≤ L m := pl_log_ge_one hp4
    have hτ0 : 0 ≤ τ m := Real.sqrt_nonneg _
    have hs0 : 0 ≤ s m := Nat.cast_nonneg _
    have hsτ : τ m * s m ≤ Real.sqrt (6 * K) * r m :=
      pl_cf_tau_le (s := s m) (L := L m) hK0 hm hs0 hL1
    have hsmall : 32 * (τ m * s m) ≤ c ^ 2 / 2 := by linarith
    have hsγ : ((coefficientSupport (γ (K * m))).card : ℝ) ≤ s m := by
      simp only [s]
      push_cast
      linarith [(Nat.cast_nonneg ((coefficientSupport (β (K * m))).card) : (0 : ℝ) ≤ _)]
    have hsη : ((coefficientSupport (β (K * m) + θ • γ (K * m))).card : ℝ) ≤ s m :=
      pl_support_add_card _ _ _
    have hfb : ∀ k : Fin K,
        |⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ - ⟪Vte m k ω, Vte m k ω⟫_ℝ| ≤
          Kd1 * (s m * Real.log (p (K * m))) + Kd2 * (τ m * s m ^ 2 * Real.log (p (K * m))) ∧
        |⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ - θ * ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ -
          ⟪Vte m k ω, ete m k ω⟫_ℝ| ≤
          Kn1 * (s m * Real.log (p (K * m))) + Kn2 * (τ m * s m ^ 2 * Real.log (p (K * m))) := by
      intro k
      obtain ⟨⟨⟨⟨⟨⟨hFtr, hFte⟩, hS1⟩, hS2⟩, hS3⟩, hS4⟩, hF⟩ := hfold' k
      exact pl_cf_fold_step (Nat.mul_pos hK1 hm) hm (Nat.le_mul_of_pos_left m hK1) hd2
        (Xf m ω) (Xtr m k ω) (Xte m k ω) (Gp m) (γ (K * m)) (β (K * m))
        (fitγ m k (Xtr m k ω) (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω))
        (fitη m k (Xtr m k ω) (θ • (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) +
          designMap (Xtr m k ω) (β (K * m)) + etr m k ω))
        (Vtr m k ω) (etr m k ω) (Vte m k ω) (ete m k ω) hc hCγ hCη hτ0 hsγ hsη hsmall h1 h2
        h3 hFtr hFte hS1 hS2 hS3 hS4 hF.1 hF.2
    obtain ⟨hsd, hsn⟩ := pl_cf_sum_bounds
      (fun k => ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ)
      (fun k => ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ)
      (fun k => ⟪Vte m k ω, Vte m k ω⟫_ℝ) (fun k => ⟪Vte m k ω, ete m k ω⟫_ℝ) θ _ _
      (fun k => (hfb k).1) (fun k => (hfb k).2)
    have hVV : ∑ k : Fin K, ⟪Vte m k ω, Vte m k ω⟫_ℝ =
        ∑ i ∈ Finset.range (K * m), V (Z i ω) ^ 2 := by
      rw [← pl_fold_sum (fun i => V (Z i ω) ^ 2) K m]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (pl_toLp_inner _ _).trans (Finset.sum_congr rfl fun i _ => (sq _).symm)
    have hVE : ∑ k : Fin K, ⟪Vte m k ω, ete m k ω⟫_ℝ =
        ∑ i ∈ Finset.range (K * m), V (Z i ω) * e (Z i ω) := by
      rw [← pl_fold_sum (fun i => V (Z i ω) * e (Z i ω)) K m]
      exact Finset.sum_congr rfl fun k _ => pl_toLp_inner _ _
    have hNR : (0 : ℝ) < ((K * m : ℕ) : ℝ) := Nat.cast_pos.mpr hKm0
    have hsq : 0 < Real.sqrt ((K * m : ℕ) : ℝ) := Real.sqrt_pos.mpr hNR
    have hsq1 : 1 ≤ Real.sqrt ((K * m : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hKm0)
    have hinv : ((K * m : ℕ) : ℝ)⁻¹ ≤ (Real.sqrt ((K * m : ℕ) : ℝ))⁻¹ := by
      rw [inv_le_inv₀ hNR hsq]
      have hss : Real.sqrt ((K * m : ℕ) : ℝ) * Real.sqrt ((K * m : ℕ) : ℝ) = ((K * m : ℕ) : ℝ) :=
        Real.mul_self_sqrt hNR.le
      nlinarith
    have hL0 : 0 ≤ Real.log (p (K * m)) := by
      have : 0 ≤ L m := by linarith
      exact this
    have hBd : 0 ≤ (K : ℝ) * (Kd1 * (s m * Real.log (p (K * m))) +
        Kd2 * (τ m * s m ^ 2 * Real.log (p (K * m)))) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hKd1 (mul_nonneg hs0 hL0))
        (mul_nonneg hKd2 (mul_nonneg (mul_nonneg hτ0 (sq_nonneg _)) hL0)))
    have hJA : |J m ω - Avg m ω| ≤ ρ2 m := by
      have e1 : J m ω - Avg m ω = ((K * m : ℕ) : ℝ)⁻¹ *
          (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ -
            ∑ k : Fin K, ⟪Vte m k ω, Vte m k ω⟫_ℝ) := by
        rw [hVV, mul_sub]
      rw [e1, abs_mul, abs_inv, abs_of_pos hNR]
      calc _ ≤ ((K * m : ℕ) : ℝ)⁻¹ * ((K : ℝ) * (Kd1 * (s m * Real.log (p (K * m))) +
            Kd2 * (τ m * s m ^ 2 * Real.log (p (K * m))))) :=
            mul_le_mul_of_nonneg_left hsd (inv_nonneg.2 hNR.le)
        _ ≤ (Real.sqrt ((K * m : ℕ) : ℝ))⁻¹ * ((K : ℝ) * (Kd1 * (s m * Real.log (p (K * m))) +
            Kd2 * (τ m * s m ^ 2 * Real.log (p (K * m))))) :=
            mul_le_mul_of_nonneg_right hinv hBd
        _ ≤ ρ2 m := pl_cf_rate (A := Kd1) hK0 hm hs0 hL1 hKd2
    have hJpos : 0 < J m ω := by
      have h7' : |Avg m ω - bV| < bV / 2 := by rw [← Real.dist_eq]; exact h7
      have ha := abs_lt.1 h7'
      have hj := abs_le.1 hJA
      linarith
    have hJne : J m ω ≠ 0 := hJpos.ne'
    have hD : D m ω = J m ω := by simp [D, hJne]
    have hQ : ∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ ≠ 0 := by
      intro h0
      apply hJne
      show ((K * m : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ = 0
      rw [h0, mul_zero]
    have hUO : U m ω - O m ω = (Real.sqrt ((K * m : ℕ) : ℝ))⁻¹ *
        (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ -
          θ * ∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ -
          ∑ k : Fin K, ⟪Vte m k ω, ete m k ω⟫_ℝ) := by
      have e1 : U m ω - O m ω =
          (((K * m : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ) *
            (Real.sqrt ((K * m : ℕ) : ℝ) *
              ((∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ) /
                (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ) - θ)) -
          (Real.sqrt ((K * m : ℕ) : ℝ))⁻¹ *
            ∑ i ∈ Finset.range (K * m), V (Z i ω) * e (Z i ω) := by
        show D m ω * T m ω - O m ω = _
        rw [hD]
      rw [e1, pl_ratio_identity hKm0 θ _ hQ, mul_inv_cancel_left₀ hsq.ne', ← hVE]
    have hUOb : |U m ω - O m ω| ≤ ρ1 m := by
      rw [hUO, abs_mul, abs_inv, abs_of_pos hsq]
      calc _ ≤ (Real.sqrt ((K * m : ℕ) : ℝ))⁻¹ * ((K : ℝ) * (Kn1 * (s m * Real.log (p (K * m))) +
            Kn2 * (τ m * s m ^ 2 * Real.log (p (K * m))))) :=
            mul_le_mul_of_nonneg_left hsn (inv_nonneg.2 hsq.le)
        _ ≤ ρ1 m := pl_cf_rate (A := Kn1) hK0 hm hs0 hL1 hKn2
    exact ⟨hJne, hUOb, hJA⟩
  refine ⟨fun m => (hUm m).aemeasurable, fun m => (hDmeas m).aemeasurable, ?_, ?_, ?_⟩
  · have hzero : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop 0 := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      simp [not_le.mpr hε]
    refine pl_tendstoInMeasure_of_close hρ1 hG ?_ hzero
    filter_upwards [key] with m hm ω hω
    obtain ⟨-, h2, -⟩ := hm ω hω
    change |U m ω - O m ω - 0| ≤ ρ1 m
    rw [sub_zero]
    exact h2
  · refine pl_tendstoInMeasure_of_close (g := Avg) hρ2 hG ?_ hAvg
    filter_upwards [key] with m hm ω hω
    obtain ⟨h1, -, h3⟩ := hm ω hω
    have hD : D m ω = J m ω := by simp [D, h1]
    rw [hD]
    exact h3

  · let C := (6 * Cγ / (c^2 / 2) + 6 * Cη / (c^2 / 2)) * Real.sqrt (K : ℝ)
    have hR : Tendsto (fun m => ((K : ℝ) * C) * r m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.const_mul ((K : ℝ) * C)
    have hzero : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop 0 := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      simp [not_le.mpr hε]
    refine pl_tendstoInMeasure_of_close hR hG ?_ hzero
    filter_upwards [eventually_gt_atTop 0, hP.eventually_ge_atTop 4, hsm1] with m hm hp hs1
    intro ω hω
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, hfold⟩ := hω
    have hL1 : 1 ≤ L m := pl_log_ge_one hp
    have hτ0 : 0 ≤ τ m := Real.sqrt_nonneg _
    have hs0 : 0 ≤ s m := Nat.cast_nonneg _
    have hsτ : τ m * s m ≤ Real.sqrt (6 * K) * r m :=
      pl_cf_tau_le (s := s m) (L := L m) hK0 hm hs0 hL1
    have hsmall : 32 * (τ m * s m) ≤ c ^ 2 / 2 := by linarith
    have hsγ : ((coefficientSupport (γ (K * m))).card : ℝ) ≤ s m := by
      simp only [s]
      push_cast
      linarith [(Nat.cast_nonneg ((coefficientSupport (β (K * m))).card) : (0 : ℝ) ≤ _)]
    have hsη : ((coefficientSupport (β (K * m) + θ • γ (K * m))).card : ℝ) ≤ s m :=
      pl_support_add_card _ _ _
    have hsm : ∀ S : Finset (Fin (p (K * m))), (S.card : ℝ) ≤ s m →
        32 * (S.card : ℝ) * τ m ≤ c ^ 2 / 2 :=
      fun S hS => by nlinarith [mul_le_mul_of_nonneg_right hS hτ0]
    have hn₀ : 0 < (K - 1) * m := Nat.mul_pos hK1 hm
    have hmroot : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hm)
    have hKroot : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hK0)
    have hLt : (m : ℝ) ≤ ↑((K - 1) * m) := by
      exact_mod_cast Nat.le_mul_of_pos_left m hK1
    have hRat : s m * L m / Real.sqrt ((K - 1) * m : ℕ) ≤ Real.sqrt (K : ℝ) * r m := by
      calc
        _ ≤ s m * L m / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hs0 (by linarith)) hmroot (Real.sqrt_le_sqrt hLt)
        _ = _ := by
          change _ = Real.sqrt (K : ℝ) * (s m * L m / Real.sqrt (K * m : ℕ))
          rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
          field_simp [hKroot.ne', hmroot.ne']
    have hk (k : Fin K) : foldFitL1 Z e V x β γ θ train fitγ fitη m ω k ≤ C * r m := by
      obtain ⟨⟨⟨⟨⟨⟨hFtr, -⟩, hS1⟩, hS2⟩, -⟩, -⟩, hF⟩ := Set.mem_iInter.1 hfold k
      let g := fitγ m k (Xtr m k ω) (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω)
      let h := fitη m k (Xtr m k ω) (θ • (designMap (Xtr m k ω) (γ (K * m)) + Vtr m k ω) +
        designMap (Xtr m k ω) (β (K * m)) + etr m k ω)
      have hREγ := pl_re_transfer (Xtr m k ω) (Xf m ω) (Gp m) _ hτ0 hFtr h3 (hsm _ hsγ) h1
      have hREη := pl_re_transfer (Xtr m k ω) (Xf m ω) (Gp m) _ hτ0 hFtr h3 (hsm _ hsη) h2
      have hγ := pl_lasso_l1_rate hn₀ hp (by positivity : 0 < c ^ 2 / 2) hCγ hsγ hREγ hS1 hF.1
      have hy := (pl_residual_identity (Xtr m k ω) (γ (K * m)) (β (K * m)) g h
        (Vtr m k ω) (etr m k ω) θ).2.2
      have fitη : IsLassoEstimator (Xtr m k ω)
          (designMap (Xtr m k ω) (β (K * m) + θ • γ (K * m)) + (etr m k ω + θ • Vtr m k ω))
          (Cη * Real.sqrt ((((K - 1) * m : ℕ) : ℝ) * Real.log (p (K * m))) /
            (2 * (((K - 1) * m : ℕ) : ℝ))) h := by
        rw [← hy]
        exact hF.2
      have hη := pl_lasso_l1_rate hn₀ hp (by positivity : 0 < c ^ 2 / 2) hCη hsη hREη hS2 fitη
      change l1Norm (g - γ (K * m)) + l1Norm (h - (β (K * m) + θ • γ (K * m))) ≤ _
      calc
        _ ≤ _ := add_le_add hγ hη
        _ = (6 * Cγ / (c ^ 2 / 2) + 6 * Cη / (c ^ 2 / 2)) *
            (s m * L m / Real.sqrt ((K - 1) * m : ℕ)) := by
          change _ * (s m * L m / Real.sqrt ((K - 1) * m : ℕ)) +
            _ * (s m * L m / Real.sqrt ((K - 1) * m : ℕ)) = _
          ring
        _ ≤ (6 * Cγ / (c ^ 2 / 2) + 6 * Cη / (c ^ 2 / 2)) *
            (Real.sqrt (K : ℝ) * r m) := mul_le_mul_of_nonneg_left hRat (by positivity)
        _ = C * r m := by dsimp only [C]; ring
    change |(∑ k, foldFitL1 Z e V x β γ θ train fitγ fitη m ω k) - 0| ≤ _
    rw [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ => foldFitL1_nonneg
      Z e V x β γ θ train fitγ fitη m ω k)]
    calc
      _ ≤ ∑ _k : Fin K, C * r m := Finset.sum_le_sum fun k _ => hk k
      _ = _ := by simp [mul_assoc]

/-- ECON Theorem 29.6. The four inputs of the cross-fitted Gaussian ratio limit. -/
theorem pl_cross_fit_inputs {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (K : ℕ) (hK : 2 ≤ K)
    (train : ∀ (m : ℕ), Fin K → Fin ((K - 1) * m) ↪ Fin (K * m))
    (_hTrain : ∀ (m : ℕ) (k : Fin K) (j : Fin (K * m)),
      j ∈ Set.range (train m k) ↔ j.val / m ≠ k.val)
    (fitγ fitη : ∀ (m : ℕ), Fin K →
      Matrix (Fin ((K - 1) * m)) (Fin (p (K * m))) ℝ →
      EuclideanSpace ℝ (Fin ((K - 1) * m)) → EuclideanSpace ℝ (Fin (p (K * m))))
    (hMeasγ : ∀ m k, Measurable (Function.uncurry (fitγ m k)))
    (hMeasη : ∀ m k, Measurable (Function.uncurry (fitη m k)))
    (hFit : ∀ (m : ℕ), 0 < m → ∀ (k : Fin K), ∀ᵐ ω ∂μ,
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let X := foldDesign Z x (K * m) n₀ index ω
      let z := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      IsLassoEstimator X z.1 (Cγ * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitγ m k X z.1) ∧
      IsLassoEstimator X z.2 (Cη * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitη m k X z.2)) :
    let resid := fun (m : ℕ) (ω : Ω) (k : Fin K) =>
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let Xtrain := foldDesign Z x (K * m) n₀ index ω
      let zTrain := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      let heldout := fun i : Fin m => k.val * m + i.val
      let Xtest := foldDesign Z x (K * m) m heldout ω
      let zTest := foldResponses Z e V x β γ θ (K * m) m heldout ω
      (zTest.1 - designMap Xtest (fitγ m k Xtrain zTrain.1), zTest.2 - designMap Xtest (fitη m k Xtrain zTrain.2))
    let θhat := fun (m : ℕ) (ω : Ω) =>
      (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ) /
        (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ)
    let N (m : ℕ) := K*m
    let T (m : ℕ) (ω : Ω) := Real.sqrt (N m) * (θhat m ω - θ)
    let J (m : ℕ) (ω : Ω) := (N m : ℝ)⁻¹ * ∑ j : Fin K, ⟪(resid m ω j).1, (resid m ω j).1⟫_ℝ
    let D (m : ℕ) (ω : Ω) := if J m ω = 0 then 1 else J m ω
    let U (m : ℕ) (ω : Ω) := D m ω * T m ω
    (∀ m, AEMeasurable (U m) μ) ∧ (∀ m, AEMeasurable (D m) μ) ∧
      TendstoInMeasure μ
        (U - fun m ω => (Real.sqrt (N m))⁻¹ * ∑ i ∈ Finset.range (N m), V (Z i ω) * e (Z i ω))
        atTop 0 ∧ TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ) := by
  intro resid θhat N T J D U
  obtain ⟨hUm, hDm, hU, hD, -⟩ := pl_cross_fit_inputs_with_l1 μ p Z e V x β γ θ c σ2 hσ
    hModel Cγ Cη hCγ hCη hTuneγ hTuneη K hK train _hTrain fitγ fitη hMeasγ hMeasη hFit
  exact ⟨hUm, hDm, hU, hD⟩

set_option maxHeartbeats 800000 in
/-- ECON Theorem 29.6. Equal-fold cross-fitted partially linear regression
has the same Gaussian limit as the same-sample post-regularization estimator. -/
theorem theorem_29_6 {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (K : ℕ) (hK : 2 ≤ K)
    (train : ∀ (m : ℕ), Fin K → Fin ((K - 1) * m) ↪ Fin (K * m))
    (hTrain : ∀ (m : ℕ) (k : Fin K) (j : Fin (K * m)),
      j ∈ Set.range (train m k) ↔ j.val / m ≠ k.val)
    (fitγ fitη : ∀ (m : ℕ), Fin K →
      Matrix (Fin ((K - 1) * m)) (Fin (p (K * m))) ℝ →
      EuclideanSpace ℝ (Fin ((K - 1) * m)) → EuclideanSpace ℝ (Fin (p (K * m))))
    (hMeasγ : ∀ m k, Measurable (Function.uncurry (fitγ m k)))
    (hMeasη : ∀ m k, Measurable (Function.uncurry (fitη m k)))
    (hFit : ∀ (m : ℕ), 0 < m → ∀ (k : Fin K), ∀ᵐ ω ∂μ,
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let X := foldDesign Z x (K * m) n₀ index ω
      let z := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      IsLassoEstimator X z.1 (Cγ * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitγ m k X z.1) ∧
      IsLassoEstimator X z.2 (Cη * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitη m k X z.2)) :
    let resid := fun (m : ℕ) (ω : Ω) (k : Fin K) =>
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let Xtrain := foldDesign Z x (K * m) n₀ index ω
      let zTrain := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      let heldout := fun i : Fin m => k.val * m + i.val
      let Xtest := foldDesign Z x (K * m) m heldout ω
      let zTest := foldResponses Z e V x β γ θ (K * m) m heldout ω
      (zTest.1 - designMap Xtest (fitγ m k Xtrain zTrain.1), zTest.2 - designMap Xtest (fitη m k Xtrain zTrain.2))
    let θhat := fun (m : ℕ) (ω : Ω) =>
      (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ) /
        (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ)
    TendstoInDistribution (fun m ω => Real.sqrt (K * m : ℕ) * (θhat m ω - θ))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 (partialLinearLimitVariance μ Z e V)) := by
  intro resid θhat
  let N (m : ℕ) := K*m
  let T (m : ℕ) (ω : Ω) := Real.sqrt (N m) * (θhat m ω - θ)
  let J (m : ℕ) (ω : Ω) := (N m : ℝ)⁻¹ * ∑ j : Fin K, ⟪(resid m ω j).1, (resid m ω j).1⟫_ℝ
  let D (m : ℕ) (ω : Ω) := if J m ω = 0 then 1 else J m ω
  let U (m : ℕ) (ω : Ω) := D m ω * T m ω
  have hD₀ (m : ℕ) (ω : Ω) : D m ω ≠ 0 := by
    by_cases h : J m ω = 0 <;> simp [D, h]
  have hEq (m : ℕ) (ω : Ω) : U m ω / D m ω = T m ω := by
    change D m ω * T m ω / D m ω = _
    exact mul_div_cancel_left₀ _ (hD₀ m ω)
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [eventually_ge_atTop a] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left _ (by omega))
  suffices hInputs : (∀ m, AEMeasurable (U m) μ) ∧ (∀ m, AEMeasurable (D m) μ) ∧
      TendstoInMeasure μ
        (U - fun m ω => (Real.sqrt (N m))⁻¹ * ∑ i ∈ Finset.range (N m), V (Z i ω) * e (Z i ω))
        atTop 0 ∧ TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ) by
    have hLimit := partialLinear_ratio_of_oracle hModel hN
      hInputs.1 hInputs.2.1 hInputs.2.2.1 hInputs.2.2.2
    simpa only [hEq, T, N] using hLimit
  exact pl_cross_fit_inputs μ p Z e V x β γ θ c σ2 hσ hModel Cγ Cη hCγ hCη hTuneγ hTuneη K hK
    train hTrain fitγ fitη hMeasγ hMeasη hFit



set_option maxHeartbeats 4500000 in
/-- ECON Theorem 29.6. The usual HC0 estimator pooling the held-out residuals
converges in probability to the stated asymptotic variance. -/
theorem theorem_29_6_variance_consistent {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (K : ℕ) (hK : 2 ≤ K)
    (train : ∀ (m : ℕ), Fin K → Fin ((K - 1) * m) ↪ Fin (K * m))
    (hTrain : ∀ (m : ℕ) (k : Fin K) (j : Fin (K * m)),
      j ∈ Set.range (train m k) ↔ j.val / m ≠ k.val)
    (fitγ fitη : ∀ (m : ℕ), Fin K →
      Matrix (Fin ((K - 1) * m)) (Fin (p (K * m))) ℝ →
      EuclideanSpace ℝ (Fin ((K - 1) * m)) → EuclideanSpace ℝ (Fin (p (K * m))))
    (hMeasγ : ∀ m k, Measurable (Function.uncurry (fitγ m k)))
    (hMeasη : ∀ m k, Measurable (Function.uncurry (fitη m k)))
    (hFit : ∀ (m : ℕ), 0 < m → ∀ (k : Fin K), ∀ᵐ ω ∂μ,
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let X := foldDesign Z x (K * m) n₀ index ω
      let z := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      IsLassoEstimator X z.1 (Cγ * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitγ m k X z.1) ∧
      IsLassoEstimator X z.2 (Cη * Real.sqrt ((n₀ : ℝ) * Real.log (p (K * m))) / (2 * n₀))
        (fitη m k X z.2)) :
    let resid := fun (m : ℕ) (ω : Ω) (k : Fin K) =>
      let n₀ := (K - 1) * m
      let index := fun i => (train m k i).val
      let Xtrain := foldDesign Z x (K * m) n₀ index ω
      let zTrain := foldResponses Z e V x β γ θ (K * m) n₀ index ω
      let heldout := fun i : Fin m => k.val * m + i.val
      let Xtest := foldDesign Z x (K * m) m heldout ω
      let zTest := foldResponses Z e V x β γ θ (K * m) m heldout ω
      (zTest.1 - designMap Xtest (fitγ m k Xtrain zTrain.1), zTest.2 - designMap Xtest (fitη m k Xtrain zTrain.2))
    let θhat := fun (m : ℕ) (ω : Ω) =>
      (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).2⟫_ℝ) /
        (∑ k : Fin K, ⟪(resid m ω k).1, (resid m ω k).1⟫_ℝ)
    TendstoInMeasure μ (fun m ω =>
      partialLinearHC0 (fun i : Fin K × Fin m => (resid m ω i.1).1.ofLp i.2)
        (fun i => (resid m ω i.1).2.ofLp i.2) (θhat m ω))
      atTop (fun _ => (partialLinearLimitVariance μ Z e V : ℝ)) := by
  intro resid θhat
  let N (m : ℕ) := K * m
  let J (m : ℕ) (ω : Ω) := (N m : ℝ)⁻¹ * ∑ j : Fin K, ⟪(resid m ω j).1, (resid m ω j).1⟫_ℝ
  let D (m : ℕ) (ω : Ω) := if J m ω = 0 then 1 else J m ω
  let U (m : ℕ) (ω : Ω) := D m ω * (Real.sqrt (N m) * (θhat m ω - θ))
  have hKpos : 0 < K := by omega
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left _ hKpos)
  obtain ⟨-, -, hU, hD, hL⟩ := pl_cross_fit_inputs_with_l1 μ p Z e V x β γ θ c σ2 hσ
    hModel Cγ Cη hCγ hCη hTuneγ hTuneη K hK train hTrain fitγ fitη hMeasγ hMeasη hFit
  have hθ : TendstoInMeasure μ (fun m ω => θhat m ω - θ) atTop (fun _ => 0) := by
    refine partialLinear_parameter_consistent hModel hN (D := D) (U := U) hD hU ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm ω
    have hd : D m ω ≠ 0 := by by_cases hJ : J m ω = 0 <;> simp [D, hJ]
    have hs : Real.sqrt (N m) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.mul_pos hKpos hm))).ne'
    change (Real.sqrt (N m))⁻¹ * (D m ω * (Real.sqrt (N m) * (θhat m ω - θ))) / D m ω = _
    field_simp [hs, hd]
  let A (m : ℕ) (ω : Ω) := (1 + |θ|) * ∑ k, foldFitL1 Z e V x β γ θ train fitγ fitη m ω k
  have hA : TendstoInMeasure μ A atTop (fun _ => 0) := by
    simpa only [A, mul_zero] using
      tendstoInMeasure_comp_continuousAt_const (h := fun t : ℝ => (1 + |θ|) * t)
        (by fun_prop) hL
  let index (m : ℕ) : (Fin K × Fin m) ≃ Fin (N m) :=
    finProdFinEquiv
  have hindex (m : ℕ) (i : Fin K × Fin m) : (index m i).val = i.1.val * m + i.2.val := by
    change i.2.val + m * i.1.val = i.1.val * m + i.2.val
    ac_rfl
  refine partialLinearHC0_of_prediction hModel hN index
    (fun m ω i => (resid m ω i.1).1.ofLp i.2) (fun m ω i => (resid m ω i.1).2.ofLp i.2)
    θhat A hθ hA ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  filter_upwards [ae_all_iff.mpr fun i : Fin K × Fin m =>
    pl_covariate_bounded hModel (Nat.mul_pos hKpos hm) (i.1.val * m + i.2.val)]
    with ω hω i
  let k := i.1
  let Xtr := foldDesign Z x (N m) ((K - 1) * m) (fun j => (train m k j).val) ω
  let zTr := foldResponses Z e V x β γ θ (N m) ((K - 1) * m) (fun j => (train m k j).val) ω
  let Xte := foldDesign Z x (N m) m (fun j => k.val * m + j.val) ω
  let Vte := WithLp.toLp 2 (fun j : Fin m => V (Z (k.val * m + j.val) ω))
  let ete := WithLp.toLp 2 (fun j : Fin m => e (Z (k.val * m + j.val) ω))
  have hb := pl_partial_linear_prediction_bounds Xte (γ (N m)) (β (N m))
    (fitγ m k Xtr zTr.1) (fitη m k Xtr zTr.2) Vte ete θ i.2 (hω i)
  have hL' : (1 + |θ|) * foldFitL1 Z e V x β γ θ train fitγ fitη m ω k ≤ A m ω :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ =>
      foldFitL1_nonneg Z e V x β γ θ train fitγ fitη m ω j) (Finset.mem_univ k)) (by positivity)
  rw [hindex]
  exact ⟨hb.1.trans hL', hb.2.trans hL'⟩

end Hansen_METRICS.Ch29
