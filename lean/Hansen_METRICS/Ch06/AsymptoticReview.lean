import Hansen_PSE.Common.TendstoInMeasure
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.StochasticOrder
import Hansen_PSE.Ch07.ConvergenceAndWeakLaws
import Hansen_PSE.Ch08.CLTAndContinuousMapping
import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Hansen_PSE.Ch08.StochasticOrders
import Hansen_PSE.Ch09.LindebergAndMultivariate
import Hansen_PSE.Ch09.UniformIntegrabilityAndMoments

/-!
ECON Chapter 6: A Review of Large Sample Asymptotics.

Formalizes all 19 results of Bruce E. Hansen (2022), *Econometrics*, Chapter 6:
* `result_6_2_componentwise_convergence_probability`: coordinatewise characterization of
  convergence in probability in `EuclideanSpace ℝ (Fin k)` (including non-constant random limits).
* `theorem_6_1`, `theorem_6_2`: vector Weak Laws of Large Numbers.
* `theorem_6_3` (+ `theorem_6_3_sampleMean`), `result_6_4_singular_covariance_clt`:
  Multivariate Lindeberg-Lévy CLT (allowing singular covariance matrices).
* `theorem_6_4` (+ `theorem_6_4_factor`), `theorem_6_5`: Multivariate Lindeberg and Lyapunov CLTs.
* `theorem_6_6`, `theorem_6_7`: Continuous Mapping Theorems in probability and in distribution.
* `theorem_6_8`: Multivariate Delta Method (`A = G'` and normal limit covariance `A V Aᵀ`).
* `theorem_6_9`, `theorem_6_10`: consistency and asymptotic normality of smooth-function plug-in
  estimators.
* `result_6_7_comparison_stochastic_orders`, `theorem_6_11`,
  `result_6_7_stochastic_order_arithmetic`: stochastic order (`O_p` / `o_p`) comparison, `δ`-moment
  Markov bounds, and the six sum/product arithmetic rules.
* `theorem_6_12`, `AsympUI`, `asympUI_iff_uniformIntegrable`, `theorem_6_13`
  (+ `theorem_6_13_varying`), `theorem_6_14`, `theorem_6_15` (+ `theorem_6_15_uniformIntegrable`):
  expected-norm lower semicontinuity, `limsup` uniform integrability `AsympUI` and its equivalence
  to `UniformIntegrable`, `(1 + δ)`-moment UI, weak-convergence moment limits, and sample-maximum
  `o_p(n^{1/r})` convergence.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset BoundedContinuousFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

namespace Hansen_METRICS.Ch06

open Hansen_PSE.Common

/-! ### Sections 6.2-6.3: Convergence in Probability and Weak Laws of Large Numbers -/

/-- ECON Result (6.2 componentwise convergence in probability).
For random vectors `Z n` and `Z_inf` in `EuclideanSpace ℝ (Fin k)` on a common space `(Ω, P)`,
`Z n` converges in probability (`TendstoInMeasure`) to `Z_inf` if and only if each coordinate
`fun n ω => Z n ω j` converges in probability to `fun ω => Z_inf ω j`. -/
theorem result_6_2_componentwise_convergence_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Z_inf : Ω → EuclideanSpace ℝ (Fin k)} :
    TendstoInMeasure P Z atTop Z_inf ↔
      ∀ j : Fin k, TendstoInMeasure P (fun n ω => Z n ω j) atTop (fun ω => Z_inf ω j) := by
  have hvec : TendstoInMeasure P Z atTop Z_inf ↔
      TendstoInMeasure P (fun n ω => Z n ω - Z_inf ω) atTop (fun _ => 0) := by
    simp only [tendstoInMeasure_iff_norm, sub_zero]
  rw [hvec, tendstoInMeasure_euclideanSpace_iff_coord]
  refine forall_congr' fun j => ?_
  simp only [tendstoInMeasure_iff_norm, PiLp.sub_apply, PiLp.zero_apply, sub_zero]

/-- ECON Theorem 6.1.
Weak Law of Large Numbers (WLLN): for i.i.d. integrable random vectors
`X : ℕ → Ω → EuclideanSpace ℝ (Fin k)`, the sample mean `(n : ℝ)⁻¹ • ∑_{i < n} X_i` converges in
probability to `P[X 0]`. -/
theorem theorem_6_1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => P[X 0]) :=
  Hansen_PSE.Ch07.theorem_7_6 hindep hident hint

/-- ECON Theorem 6.1.
Weak Law of Large Numbers under pairwise independence (the remark's "pairwise independence with
identical distribution suffices"): for pairwise independent, identically distributed, integrable
random vectors `X : ℕ → Ω → EuclideanSpace ℝ (Fin k)`, `(n : ℝ)⁻¹ • ∑_{i < n} X_i →_p P[X 0]`. -/
theorem theorem_6_1_pairwise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => P[X 0]) := by
  have hae := ProbabilityTheory.strong_law_ae X hint hindep hident
  have hX_ae : ∀ i, AEStronglyMeasurable (X i) P :=
    fun i => (hident i).aestronglyMeasurable_fst
  have hf_ae : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) P := fun n =>
    ((Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hX_ae i).congr
      (Filter.Eventually.of_forall fun ω => Finset.sum_apply ω _ X)).fun_const_smul (n : ℝ)⁻¹
  exact tendstoInMeasure_of_tendsto_ae hf_ae hae

/-- ECON Theorem 6.2.
Weak Law of Large Numbers for transformed i.i.d. random vectors: if `Y_i` are i.i.d. in `ℝ^k` and
`h : ℝ^k → ℝ^q` is Borel measurable with `Integrable (h ∘ Y 0) P`, then the sample mean
`(n : ℝ)⁻¹ • ∑_{i < n} h(Y_i)` converges in probability to `P[h ∘ Y 0]`. -/
theorem theorem_6_2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k q : ℕ}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hh : Measurable h)
    (hint : Integrable (h ∘ Y 0) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, h (Y i ω))
      atTop (fun _ => P[h ∘ Y 0]) :=
  theorem_6_1 (hindep.comp (fun _ => h) (fun _ => hh)) (fun i => (hident i).comp hh) hint

/-! ### Section 6.4: Central Limit Theorems -/

/-- ECON Theorem 6.3.
Multivariate Lindeberg-Lévy Central Limit Theorem: if `X_i` are i.i.d. in `EuclideanSpace ℝ (Fin k)`
with `MemLp (X 0) 2 P` and `Y` has law `multivariateGaussian 0 (covMatrix (X 0) P)` (positive
semidefinite, possibly singular), then `(√n)⁻¹ • (∑_{i < n} X_i - n • P[X 0])` converges in
distribution to `Y`. -/
theorem theorem_6_3
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (X 0) P)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • (∑ i ∈ Finset.range n, X i ω - n • P[X 0]))
      atTop Y (fun _ => P) P' :=
  Hansen_PSE.Ch08.theorem_8_5 hindep hident hL2 hY

/-- ECON Theorem 6.3.
Sample-mean formulation `√n • (X̄_n - P[X 0]) →_d N(0, V)` of the Multivariate Lindeberg-Lévy CLT. -/
theorem theorem_6_3_sampleMean
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (X 0) P)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - P[X 0]))
      atTop Y (fun _ => P) P' := by
  have hclt := theorem_6_3 hindep hident hL2 hY
  have heq :
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, X i ω - n • P[X 0])) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - P[X 0]) := by
    ext n ω j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, nsmul_eq_mul]
      field_simp [hn_pos.ne', hsn_ne]
      rw [hsq]
  rwa [heq] at hclt

/-- ECON Result (6.4 singular covariance in the CLT).
Under `MemLp (X 0) 2 P` alone (with no positive-definiteness or nonsingularity assumption on
`covMatrix (X 0) P`), `covMatrix (X 0) P` is positive semidefinite so `multivariateGaussian 0 V`
is well-defined even when `V` is singular, and Theorem 6.3 holds verbatim. -/
theorem result_6_4_singular_covariance_clt
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (X 0) P)) P') :
    (covMatrix (X 0) P).PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • (∑ i ∈ Finset.range n, X i ω - n • P[X 0]))
        atTop Y (fun _ => P) P' :=
  ⟨covMatrix_posSemidef hL2, theorem_6_3 hindep hident hL2 hY⟩

/-- ECON Theorem 6.4.
Multivariate Lindeberg Central Limit Theorem (general matrix square-root factor `B_n B_nᵀ = V̄_n`,
with row sum upper limit `r_n`): for row-wise independent, mean-zero, square-integrable vectors
`Y n : Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)` satisfying `ν_n > 0`,
`∀ v, ν_n² ‖v‖² ≤ vᵀ V̄_n v`, and Lindeberg condition `(6.2)`, `B_n⁻¹ *ᵥ ∑_{i < r_n} Y_{n,i}`
converges in distribution to `N(0, I_k)`. -/
theorem theorem_6_4_factor
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {r : ℕ → ℕ}
    {Y : ∀ n, Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {ν : ℕ → ℝ} {B : ℕ → Matrix (Fin k) (Fin k) ℝ}
    (hmeas : ∀ n i, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n i, MemLp (Y n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, Y n i ω ∂(P n)) = 0)
    (hν_pos : ∀ n, 0 < ν n)
    (hν_eig : ∀ n (v : EuclideanSpace ℝ (Fin k)),
      (ν n) ^ 2 * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (Y n j) (P n)) *ᵥ v.ofLp)
    (hB : ∀ n, B n * (B n)ᵀ = ∑ j : Fin (r n), covMatrix (Y n j) (P n))
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖Y n i ω‖ ^ 2},
          ‖Y n i ω‖ ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P') :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2 ((B n)⁻¹ *ᵥ (∑ i : Fin (r n), Y n i ω).ofLp))
      atTop Z P P' :=
  Hansen_PSE.Ch09.theorem_9_3_factor hmeas hindep hL2 hmean hν_pos hν_eig hB hlin hZ

/-- ECON Theorem 6.4.
Multivariate Lindeberg Central Limit Theorem (using the symmetric positive semidefinite square root
`CFC.sqrt V̄_n` where `V̄_n = ∑_{j < r_n} covMatrix (Y n j) (P n)`): `(CFC.sqrt V̄_n)⁻¹ *ᵥ ∑_i Y_{n,i}`
converges in distribution to `N(0, I_k)`. -/
theorem theorem_6_4
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {r : ℕ → ℕ}
    {Y : ∀ n, Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {ν : ℕ → ℝ}
    (hmeas : ∀ n i, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n i, MemLp (Y n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, Y n i ω ∂(P n)) = 0)
    (hν_pos : ∀ n, 0 < ν n)
    (hν_eig : ∀ n (v : EuclideanSpace ℝ (Fin k)),
      (ν n) ^ 2 * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (Y n j) (P n)) *ᵥ v.ofLp)
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖Y n i ω‖ ^ 2},
          ‖Y n i ω‖ ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P') :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2
        ((CFC.sqrt (∑ j : Fin (r n), covMatrix (Y n j) (P n)))⁻¹ *ᵥ
          (∑ i : Fin (r n), Y n i ω).ofLp))
      atTop Z P P' :=
  Hansen_PSE.Ch09.theorem_9_3 hmeas hindep hL2 hmean hν_pos hν_eig hlin hZ

/-- ECON Theorem 6.4.
Multivariate Lindeberg CLT under the remark's guard "`ν_n² = λ_min(V̄_n) > 0` for all sufficiently
large `n`": the positivity and eigenvalue bound are required only eventually, so arrays whose early
rows have singular `V̄_n` are covered. The conclusion is that of `theorem_6_4`. -/
theorem theorem_6_4_eventually
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {r : ℕ → ℕ}
    {Y : ∀ n, Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {ν : ℕ → ℝ}
    (hmeas : ∀ n i, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n i, MemLp (Y n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, Y n i ω ∂(P n)) = 0)
    (hν : ∀ᶠ n in atTop, 0 < ν n ∧ ∀ v : EuclideanSpace ℝ (Fin k),
      (ν n) ^ 2 * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (Y n j) (P n)) *ᵥ v.ofLp)
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖Y n i ω‖ ^ 2},
          ‖Y n i ω‖ ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P') :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2
        ((CFC.sqrt (∑ j : Fin (r n), covMatrix (Y n j) (P n)))⁻¹ *ᵥ
          (∑ i : Fin (r n), Y n i ω).ofLp))
      atTop Z P P' := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hν
  have hshift := theorem_6_4 (Ω := fun n => Ω (n + N)) (P := fun n => P (n + N))
    (r := fun n => r (n + N)) (Y := fun n => Y (n + N)) (ν := fun n => ν (n + N))
    (fun n i => hmeas (n + N) i) (fun n => hindep (n + N)) (fun n i => hL2 (n + N) i)
    (fun n i => hmean (n + N) i) (fun n => (hN (n + N) (Nat.le_add_left N n)).1)
    (fun n v => (hN (n + N) (Nat.le_add_left N n)).2 v)
    (fun ε hε => (hlin ε hε).comp (tendsto_add_atTop_nat N)) hZ
  refine
    { forall_aemeasurable := fun n => ?_
      aemeasurable_limit := hshift.aemeasurable_limit
      tendsto := ?_ }
  · have hS : Measurable (fun ω => ∑ i : Fin (r n), Y n i ω) :=
      Finset.measurable_sum Finset.univ (fun i _ => hmeas n i)
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin k) =>
        WithLp.toLp 2 ((CFC.sqrt (∑ j : Fin (r n), covMatrix (Y n j) (P n)))⁻¹ *ᵥ v.ofLp)) := by
      fun_prop
    exact (hc.measurable.comp hS).aemeasurable
  · refine (tendsto_add_atTop_iff_nat N).mp ?_
    exact hshift.tendsto

/-- ECON Theorem 6.5.
Multivariate Lyapunov Central Limit Theorem: if `Y n : Fin n → Ω n → EuclideanSpace ℝ (Fin k)` are
row-wise independent with mean `0`, `∫⁻ ω, ‖Y n i ω‖ₑ ^ (2 + δ) ∂(P n) ≤ ENNReal.ofReal B` for
some `δ > 0`, and `n⁻¹ • ∑_{i < n} covMatrix (Y n i) (P n) → V` with `V.PosSemidef` (including
strictly positive definite `V.PosDef`), then `√n • Ȳ_n` converges in distribution to
`multivariateGaussian 0 V`. -/
theorem theorem_6_5
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {Y : ∀ n : ℕ, Fin n → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {δ B : ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hδ : 0 < δ) (hV : V.PosSemidef)
    (hmeas : ∀ n i, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hB : ∀ n (i : Fin n), (∫⁻ ω, ‖Y n i ω‖ₑ ^ (2 + δ) ∂(P n)) ≤ ENNReal.ofReal B)
    (hmean : ∀ n i, (∫ ω, Y n i ω ∂(P n)) = 0)
    (hcov_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i : Fin n, covMatrix (Y n i) (P n))
      atTop (𝓝 V))
    (hZ : HasLaw Z (multivariateGaussian 0 V) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, Y n i ω))
      atTop Z P P' := by
  have hp_pos : 0 < 2 + δ := by linarith
  have hlint_eq : ∀ n (i : Fin n) (ω : Ω n),
      ‖‖Y n i ω‖ ^ (2 + δ)‖ₑ = ‖Y n i ω‖ₑ ^ (2 + δ) := by
    intro n i ω
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  have hint : ∀ n (i : Fin n), Integrable (fun ω => ‖Y n i ω‖ ^ (2 + δ)) (P n) := by
    intro n i
    have hcont : Continuous (fun u : ℝ => u ^ (2 + δ)) :=
      continuous_id.rpow_const fun _ => Or.inr hp_pos.le
    refine ⟨hcont.measurable.comp (hmeas n i).norm |>.aestronglyMeasurable, ?_⟩
    change (∫⁻ ω, ‖‖Y n i ω‖ ^ (2 + δ)‖ₑ ∂(P n)) < ⊤
    simp_rw [hlint_eq]
    exact lt_of_le_of_lt (hB n i) ENNReal.ofReal_lt_top
  have hB_boch : ∀ n (i : Fin n), (∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂(P n)) ≤ max B 0 := by
    intro n i
    have h1 := ofReal_integral_norm_eq_lintegral_enorm (hint n i)
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hlint_eq] at h1
    have hle : ENNReal.ofReal (∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂(P n)) ≤ ENNReal.ofReal (max B 0) := by
      rw [h1]
      exact (hB n i).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right B 0)).mp hle
  exact Hansen_PSE.Ch09.theorem_9_4 hδ hV hmeas hindep hint hB_boch hmean hcov_lim hZ

/-! ### Sections 6.5-6.6: Continuous Mapping, Delta Method, and Plug-In Estimators -/

/-- ECON Theorem 6.6.
Continuous Mapping Theorem (convergence in probability): if `Z_n →_p c` between pseudo-metric spaces
and `g` is continuous at `c`, then `g(Z_n) →_p g(c)`. -/
theorem theorem_6_6
    {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {Z : ℕ → Ω → E} {c : E} {g : E → F}
    (hg : ContinuousAt g c) (hZ : TendstoInMeasure P Z atTop (fun _ => c)) :
    TendstoInMeasure P (fun n ω => g (Z n ω)) atTop (fun _ => g c) :=
  tendstoInMeasure_comp_continuousAt_const hg hZ

/-- ECON Theorem 6.6.
Continuous Mapping Theorem for convergence in probability to a constant on sample-size-indexed
spaces `(Ω n, P n)` (the remark's setting): if `∀ δ > 0, P n [δ ≤ dist (Z n) c] → 0` and `g` is
continuous at `c`, then `∀ ε > 0, P n [ε ≤ dist (g (Z n)) (g c)] → 0`. -/
theorem theorem_6_6_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {Z : ∀ n, Ω n → E} {c : E} {g : E → F}
    (hg : ContinuousAt g c)
    (hZ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P n {ω | δ ≤ dist (Z n ω) c}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε ≤ dist (g (Z n ω)) (g c)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ δ hδ)
    (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  exact absurd hω (not_le.mpr (hδε (not_le.mp h)))

/-- ECON Theorem 6.7.
Continuous Mapping Theorem (convergence in distribution): if `Z_n →_d Z_inf`, `g : E → F` is Borel
measurable, and `g` is continuous at `Z_inf` `P'`-almost everywhere, then `g(Z_n) →_d g(Z_inf)`. -/
theorem theorem_6_7
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → E} {Z_inf : Ω' → E} {g : E → F}
    (hZ : TendstoInDistribution Z atTop Z_inf P P')
    (hg_meas : Measurable g)
    (hg_cont : ∀ᵐ ω' ∂P', ContinuousAt g (Z_inf ω')) :
    TendstoInDistribution (fun n ω => g (Z n ω)) atTop (fun ω' => g (Z_inf ω')) P P' :=
  tendstoInDistribution_comp_of_ae_continuousAt hZ hg_meas hg_cont

/-- ECON Theorem 6.8.
Delta Method: if `√n • (μ̂_n - μ) →_d ξ` in `ℝ^k` and `HasFDerivAt g A μ` (`A = G'` in Hansen's
transposed-Jacobian notation) for Borel-measurable `g : ℝ^k → ℝ^q`, then `(6.4)`
`√n • (g(μ̂_n) - g(μ)) →_d A(ξ)`, and `(6.5)` when `ξ ~ N(0, V)` (`V.PosSemidef`), `A(ξ)` has law
`multivariateGaussian 0 (clmToMatrix A * V * (clmToMatrix A)ᵀ)`. -/
theorem theorem_6_8
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} {μ_hat : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)}
    (hμ_aem : ∀ n, AEMeasurable (μ_hat n) (P n))
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hg_meas : Measurable g)
    {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)}
    {μ : EuclideanSpace ℝ (Fin k)} (hg_deriv : HasFDerivAt g A μ)
    {ξ : Ω' → EuclideanSpace ℝ (Fin k)}
    (hconv : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (μ_hat n ω - μ))
      atTop ξ P P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (g (μ_hat n ω) - g μ))
        atTop (fun ω' => A (ξ ω')) P P' ∧
      (∀ {V : Matrix (Fin k) (Fin k) ℝ}, V.PosSemidef →
        HasLaw ξ (multivariateGaussian 0 V) P' →
        HasLaw (fun ω' => A (ξ ω'))
          (multivariateGaussian 0 (clmToMatrix A * V * (clmToMatrix A)ᵀ)) P') :=
  Hansen_PSE.Ch08.theorem_8_8 hμ_aem hg_meas hg_deriv hconv

/-- ECON Theorem 6.9.
Consistency of smooth-function plug-in estimators: if `Y_i` are i.i.d. in `ℝ^m`, `h : ℝ^m → ℝ^k`
is Borel measurable with `Integrable (h ∘ Y 0) P`, and `g : ℝ^k → F` is continuous at
`μ := P[h ∘ Y 0]`, then `g(n⁻¹ • ∑_{i < n} h(Y_i)) →_p g(μ)`. -/
theorem theorem_6_9
    {Ω F : Type*} [MeasurableSpace Ω] [PseudoMetricSpace F]
    {P : Measure Ω} {m k : ℕ}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)} (hh : Measurable h)
    (hint : Integrable (h ∘ Y 0) P)
    {g : EuclideanSpace ℝ (Fin k) → F} (hg : ContinuousAt g (P[h ∘ Y 0])) :
    TendstoInMeasure P (fun (n : ℕ) ω => g ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, h (Y i ω)))
      atTop (fun _ => g (P[h ∘ Y 0])) :=
  Hansen_PSE.Ch07.theorem_7_8 hindep hident hh hint hg

/-- ECON Theorem 6.10.
Asymptotic normality of smooth-function plug-in estimators: if `Y_i` are i.i.d. in `ℝ^m`,
`h : ℝ^m → ℝ^k` is Borel measurable with `MemLp (fun ω => h (Y 0 ω)) 2 P`, and `g : ℝ^k → ℝ^q` is
Borel measurable with `HasFDerivAt g A (P[fun ω => h (Y 0 ω)])`, then
`√n • (g(n⁻¹ • ∑_{i < n} h(Y_i)) - g(P[h ∘ Y 0]))` converges in distribution to
`multivariateGaussian 0 (clmToMatrix A * covMatrix (h ∘ Y 0) P * (clmToMatrix A)ᵀ)`. -/
theorem theorem_6_10
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m k q : ℕ} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    (hL2 : MemLp (fun ω => h (Y 0 ω)) 2 P)
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hg_meas : Measurable g)
    {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)}
    (hg_deriv : HasFDerivAt g A (P[fun ω => h (Y 0 ω)]))
    {Z : Ω' → EuclideanSpace ℝ (Fin q)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (clmToMatrix A * covMatrix (fun ω => h (Y 0 ω)) P * (clmToMatrix A)ᵀ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (g ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, h (Y i ω)) - g (P[fun ω => h (Y 0 ω)])))
      atTop Z (fun _ => P) P' :=
  Hansen_PSE.Ch08.theorem_8_9 hindep hident hh_meas hL2 hg_meas hg_deriv hZ

/-! ### Section 6.7: Stochastic Order Symbols -/

/-- ECON Result (6.7 comparison of stochastic orders).
`Z_n = o_p(1)` implies `Z_n = O_p(1)`, and `Z_n = O_p(a_n)` with `b_n > 0` eventually and
`a_n / b_n → 0` implies `Z_n = o_p(b_n)`. -/
theorem result_6_7_comparison_stochastic_orders
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E} :
    (IsLittleOpF μ Z atTop 1 → BoundedInProbability μ Z atTop 1) ∧
      (∀ {a b : ℕ → ℝ},
        BoundedInProbability μ Z atTop a →
        (∀ᶠ n in atTop, 0 < b n) →
        Tendsto (fun n => a n / b n) atTop (𝓝 0) →
        IsLittleOpF μ Z atTop b) :=
  Hansen_PSE.Ch08.result_8_14_comparison_stochastic_orders

/-- ECON Result (6.7 comparison of stochastic orders).
Rate change under the remark's guard `b_n ≠ 0` eventually (any sign): if `Z_n = O_p(a_n)` and
`a_n / b_n → 0`, then `Z_n = o_p(b_n)`. -/
theorem result_6_7_comparison_stochastic_orders_ne
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E} {a b : ℕ → ℝ}
    (hZ : BoundedInProbability μ Z atTop a)
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hratio : Tendsto (fun n => a n / b n) atTop (𝓝 0)) :
    IsLittleOpF μ Z atTop b :=
  Hansen_PSE.Ch08.result_8_14_comparison_stochastic_orders_part2_ne hZ hb hratio

/-- ECON Result (6.7 comparison of stochastic orders).
"But not the reverse": the deterministic sequence `Z_n ≡ 1` on any probability space is `O_p(1)`
but not `o_p(1)`. -/
theorem result_6_7_comparison_stochastic_orders_converse_false
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    BoundedInProbability (fun _ : ℕ => P) (fun _ _ => (1 : ℝ)) atTop 1 ∧
      ¬ IsLittleOpF (fun _ : ℕ => P) (fun _ _ => (1 : ℝ)) atTop 1 :=
  Hansen_PSE.Ch08.result_8_14_comparison_stochastic_orders_converse_false P

/-- ECON Theorem 6.11.
Markov `δ`-moment stochastic-order bounds (`δ > 0`, `a_n > 0` eventually): an `O(a_n)` upper bound
on `∫⁻ ‖Z_n‖ₑ ^ δ` implies `Z_n = O_p(a_n^{1/δ})`, and an `o(a_n)` bound implies
`Z_n = o_p(a_n^{1/δ})`. -/
theorem theorem_6_11
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) :
    ((∃ C : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ‖Z n ω‖ₑ ^ δ ∂(P n) ≤ ENNReal.ofReal (C * a n)) →
        BoundedInProbability P Z atTop (fun n => (a n) ^ (1 / δ))) ∧
      ((∀ c : ℝ, 0 < c →
          ∀ᶠ n in atTop, ∫⁻ ω, ‖Z n ω‖ₑ ^ δ ∂(P n) ≤ ENNReal.ofReal (c * a n)) →
        IsLittleOpF P Z atTop (fun n => (a n) ^ (1 / δ))) :=
  Hansen_PSE.Ch08.theorem_8_12 hZ hδ ha

/-- ECON Result (6.7 stochastic order arithmetic).
The six arithmetic rules for sums and products of `o_p(1)` and `O_p(1)` sequences at rate `1`:
`o_p(1) + o_p(1) = o_p(1)`, `o_p(1) + O_p(1) = O_p(1)`, `O_p(1) + O_p(1) = O_p(1)`,
`o_p(1) * o_p(1) = o_p(1)`, `o_p(1) * O_p(1) = o_p(1)`, and `O_p(1) * O_p(1) = O_p(1)`. -/
theorem result_6_7_stochastic_order_arithmetic
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {R : Type*} [SeminormedRing R]
    (μ : ∀ n, Measure (Ω n)) :
    (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → IsLittleOpF μ Y atTop 1 →
        IsLittleOpF μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        BoundedInProbability μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → IsLittleOpF μ Y atTop 1 →
        IsLittleOpF μ (fun n ω => X n ω * Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        IsLittleOpF μ (fun n ω => X n ω * Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        BoundedInProbability μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω * Y n ω) atTop 1) :=
  Hansen_PSE.Ch08.result_8_14_sums_products_stochastic_orders μ

/-- ECON Result (6.7 stochastic order arithmetic).
The three sum rules for random vectors (any seminormed group `E`, such as
`EuclideanSpace ℝ (Fin k)`): `o_p(1) + o_p(1) = o_p(1)`, `o_p(1) + O_p(1) = O_p(1)` and
`O_p(1) + O_p(1) = O_p(1)`. -/
theorem result_6_7_stochastic_order_arithmetic_add
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    (μ : ∀ n, Measure (Ω n)) :
    (∀ {X Y : ∀ n, Ω n → E},
        IsLittleOpF μ X atTop 1 → IsLittleOpF μ Y atTop 1 →
        IsLittleOpF μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → E},
        IsLittleOpF μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → E},
        BoundedInProbability μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1) :=
  ⟨fun hX hY => hX.add hY, fun hX hY => hX.add_boundedInProbability hY,
    fun hX hY => hX.add hY⟩

/-! ### Section 6.8: Convergence of Moments and Asymptotic Uniform Integrability (`AsympUI`) -/

/-- ECON Theorem 6.12.
Lower semicontinuity of expected norm under weak convergence: if `Z_n →_d Z_inf` and
`∀ n, ∫⁻ ‖Z_n‖ₑ ∂(μ n) ≤ C`, then `∫⁻ ‖Z_inf‖ₑ ∂μ' ≤ C`. -/
theorem theorem_6_12
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ω n → E} {Z_inf : Ω' → E} {C : ℝ≥0∞}
    (hZ : TendstoInDistribution Z atTop Z_inf μ μ')
    (hC : ∀ n, (∫⁻ ω, ‖Z n ω‖ₑ ∂(μ n)) ≤ C) :
    (∫⁻ ω', ‖Z_inf ω'‖ₑ ∂μ') ≤ C :=
  Hansen_PSE.Ch09.theorem_9_8 hZ hC

/-- ECON Theorem 6.12.
`liminf` form stated in the remark: if `Z_n →_d Z_inf` and
`liminf_{n → ∞} ∫⁻ ‖Z_n‖ₑ ∂(μ n) ≤ C`, then `∫⁻ ‖Z_inf‖ₑ ∂μ' ≤ C`. -/
theorem theorem_6_12_liminf
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ω n → E} {Z_inf : Ω' → E} {C : ℝ≥0∞}
    (hZ : TendstoInDistribution Z atTop Z_inf μ μ')
    (hC : Filter.liminf (fun n => ∫⁻ ω, ‖Z n ω‖ₑ ∂(μ n)) atTop ≤ C) :
    (∫⁻ ω', ‖Z_inf ω'‖ₑ ∂μ') ≤ C :=
  Hansen_PSE.Ch09.theorem_9_8_liminf hZ hC

/-- ECON Theorem 6.13.
Asymptotic uniform integrability (Definition 6.4, `limsup` `lintegral` form across sample spaces
`(Ω n, μ n)` that may differ):
`lim_{M → ∞} limsup_{n → ∞} ∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n) = 0`. -/
def AsympUI
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    (μ : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → E) : Prop :=
  Tendsto (fun M : ℝ =>
    Filter.limsup (fun n : ℕ => ∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n)) atTop)
    atTop (𝓝 0)

private lemma eLpNorm_tail_indicator_eq_setLIntegral
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f P) (M_nn : ℝ≥0) :
    eLpNorm ({ω : Ω | M_nn ≤ ‖f ω‖₊}.indicator f) 1 P =
      ∫⁻ ω in {ω : Ω | (M_nn : ℝ) ≤ ‖f ω‖}, ‖f ω‖ₑ ∂P := by
  let g := hf.mk f
  have hg_ae : f =ᵐ[P] g := hf.ae_eq_mk
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hset_g : MeasurableSet {ω : Ω | (M_nn : ℝ) ≤ ‖g ω‖} :=
    measurableSet_le measurable_const hg_sm.norm.measurable
  have hset_ae : ({ω : Ω | (M_nn : ℝ) ≤ ‖f ω‖} : Set Ω) =ᵐ[P] {ω : Ω | (M_nn : ℝ) ≤ ‖g ω‖} :=
    hg_ae.mono fun ω hω => propext (by simp [hω])
  have h_nnnorm_eq : {ω : Ω | M_nn ≤ ‖f ω‖₊} = {ω : Ω | (M_nn : ℝ) ≤ ‖f ω‖} := by
    ext ω
    exact NNReal.coe_le_coe.symm
  have hind_vec_ae : ({ω' : Ω | (M_nn : ℝ) ≤ ‖f ω'‖}.indicator f) =ᵐ[P]
      ({ω' : Ω | (M_nn : ℝ) ≤ ‖g ω'‖}.indicator g) := by
    filter_upwards [hg_ae] with ω hω
    by_cases h : (M_nn : ℝ) ≤ ‖g ω‖
    · have hf_mem : ω ∈ {ω' : Ω | (M_nn : ℝ) ≤ ‖f ω'‖} := by simpa [hω] using h
      have hg_mem : ω ∈ {ω' : Ω | (M_nn : ℝ) ≤ ‖g ω'‖} := h
      rw [Set.indicator_of_mem hf_mem, Set.indicator_of_mem hg_mem, hω]
    · have hf_nmem : ω ∉ {ω' : Ω | (M_nn : ℝ) ≤ ‖f ω'‖} := by simpa [hω] using h
      have hg_nmem : ω ∉ {ω' : Ω | (M_nn : ℝ) ≤ ‖g ω'‖} := h
      rw [Set.indicator_of_notMem hf_nmem, Set.indicator_of_notMem hg_nmem]
  have hind_aem : AEStronglyMeasurable ({ω : Ω | (M_nn : ℝ) ≤ ‖f ω‖}.indicator f) P :=
    (hg_sm.indicator hset_g).aestronglyMeasurable.congr hind_vec_ae.symm
  rw [h_nnnorm_eq, eLpNorm_one_eq_lintegral_enorm hind_aem]
  have hind_ae : (fun ω => ‖({ω' : Ω | (M_nn : ℝ) ≤ ‖f ω'‖}.indicator f) ω‖ₑ) =ᵐ[P]
      {ω' : Ω | (M_nn : ℝ) ≤ ‖g ω'‖}.indicator (fun ω' => ‖g ω'‖ₑ) := by
    filter_upwards [hind_vec_ae] with ω hω
    rw [hω]
    by_cases h : ω ∈ {ω' : Ω | (M_nn : ℝ) ≤ ‖g ω'‖}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, enorm_zero]
  rw [lintegral_congr_ae hind_ae, lintegral_indicator hset_g]
  have hrest_ae : (fun ω => ‖g ω‖ₑ) =ᵐ[P.restrict {ω : Ω | (M_nn : ℝ) ≤ ‖g ω‖}]
      (fun ω => ‖f ω‖ₑ) :=
    ae_restrict_of_ae (hg_ae.symm.mono fun _ h => by simp [h])
  rw [lintegral_congr_ae hrest_ae, Measure.restrict_congr_set hset_ae.symm]

/-- ECON Theorem 6.13.
Equivalence on a common finite-measure space `(Ω, P)` between Hansen's `limsup` uniform
integrability predicate `AsympUI (fun _ => P) Z` and Mathlib's `UniformIntegrable Z 1 P` for
individually integrable sequences (`∀ n, Integrable (Z n) P`). -/
theorem asympUI_iff_uniformIntegrable
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : ℕ → Ω → E}
    (hint : ∀ n, Integrable (Z n) P) :
    AsympUI (fun _ => P) Z ↔ UniformIntegrable Z 1 P := by
  constructor
  · intro hAUI
    refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun n => (hint n).aestronglyMeasurable) ?_
    intro ε hε
    have hε2 : (0 : ℝ≥0∞) < min (ε / 2) 1 :=
      lt_min (ENNReal.div_pos hε.ne' (by norm_num)) zero_lt_one
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hAUI.eventually (Iio_mem_nhds hε2))
    have hls := hM₁ (max M₁ 0) (le_max_left M₁ 0)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hls)
    have hfin_UI : UniformIntegrable (fun i : Fin N => Z i) 1 P :=
      uniformIntegrable_finite le_rfl ENNReal.one_ne_top
        (fun i => memLp_one_iff_integrable.mpr (hint i))
    obtain ⟨M_fin, hM_fin⟩ := hfin_UI.spec one_ne_zero ENNReal.one_ne_top hε2
    set M_val : ℝ := max (max M₁ 0) (M_fin : ℝ) + 1
    have hM_nn_nonneg : 0 ≤ M_val := by positivity
    let M_nn : ℝ≥0 := ⟨M_val, hM_nn_nonneg⟩
    refine ⟨M_nn, fun n => ?_⟩
    rw [eLpNorm_tail_indicator_eq_setLIntegral (hint n).aestronglyMeasurable M_nn]
    by_cases hn : n < N
    · have hsub : {ω : Ω | (M_nn : ℝ) ≤ ‖Z n ω‖} ⊆ {ω : Ω | (M_fin : ℝ) ≤ ‖Z n ω‖} := by
        intro ω hω
        change M_val ≤ ‖Z n ω‖ at hω
        have hle : (M_fin : ℝ) ≤ M_val :=
          (le_max_right (max M₁ 0) (M_fin : ℝ)).trans (by linarith)
        exact hle.trans hω
      have hi := hM_fin ⟨n, hn⟩
      rw [eLpNorm_tail_indicator_eq_setLIntegral (hint n).aestronglyMeasurable M_fin] at hi
      exact (lintegral_mono_set hsub).trans (hi.trans ((min_le_left _ _).trans ENNReal.half_le_self))
    · have hn_ge : N ≤ n := not_lt.mp hn
      have hsub : {ω : Ω | (M_nn : ℝ) ≤ ‖Z n ω‖} ⊆ {ω : Ω | max M₁ 0 < ‖Z n ω‖} := by
        intro ω hω
        change M_val ≤ ‖Z n ω‖ at hω
        have hlt : max M₁ 0 < M_val :=
          lt_of_le_of_lt (le_max_left (max M₁ 0) (M_fin : ℝ)) (by linarith)
        exact lt_of_lt_of_le hlt hω
      exact (lintegral_mono_set hsub).trans
        ((hN n hn_ge).le.trans ((min_le_left _ _).trans ENNReal.half_le_self))
  · intro hUI
    rw [AsympUI, ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨M_nn, hM_spec⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top hε
    refine ⟨(M_nn : ℝ), fun M hM => ?_⟩
    have hall : ∀ n : ℕ, (∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂P) ≤ ε := by
      intro n
      have hsub : {ω : Ω | M < ‖Z n ω‖} ⊆ {ω : Ω | (M_nn : ℝ) ≤ ‖Z n ω‖} :=
        fun ω hω => hM.trans (le_of_lt hω)
      calc (∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂P)
          ≤ ∫⁻ ω in {ω | (M_nn : ℝ) ≤ ‖Z n ω‖}, ‖Z n ω‖ₑ ∂P := lintegral_mono_set hsub
        _ = eLpNorm ({ω : Ω | M_nn ≤ ‖Z n ω‖₊}.indicator (Z n)) 1 P :=
            (eLpNorm_tail_indicator_eq_setLIntegral (hint n).aestronglyMeasurable M_nn).symm
        _ ≤ ε := hM_spec n
    exact (limsup_le_limsup (Eventually.of_forall hall)).trans (by simp)

/-- ECON Theorem 6.13.
Bounded `(1 + δ)`-th moments across possibly varying sample spaces `(Ω n, μ n)` imply asymptotic
uniform integrability `AsympUI μ Z`. -/
theorem theorem_6_13_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ n, AEStronglyMeasurable (Z n) (μ n))
    {C : ℝ≥0∞} (hC_fin : C ≠ ⊤)
    (hC : ∀ n, (∫⁻ ω, ‖Z n ω‖ₑ ^ (1 + δ) ∂(μ n)) ≤ C) :
    AsympUI μ Z := by
  rw [AsympUI, ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hlim : Tendsto (fun M : ℝ => C / (ENNReal.ofReal M) ^ δ) atTop (𝓝 0) := by
    have hreal_lim : Tendsto (fun M : ℝ => C.toReal * M ^ (-δ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hδ).const_mul C.toReal
    have hofReal_lim : Tendsto (fun M : ℝ => ENNReal.ofReal (C.toReal * M ^ (-δ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hreal_lim
    refine hofReal_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hMδ_pos : 0 < M ^ δ := Real.rpow_pos_of_pos hM_pos δ
    rw [Real.rpow_neg hM_pos.le, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hMδ_pos,
      ENNReal.ofReal_toReal hC_fin, ← ENNReal.ofReal_rpow_of_pos hM_pos]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right M₀ 1).trans hM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_enn_pos : (0 : ℝ≥0∞) < (ENNReal.ofReal M) ^ δ :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hM_pos) ENNReal.ofReal_ne_top
  have hM_enn_top : (ENNReal.ofReal M) ^ δ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hδ.le ENNReal.ofReal_ne_top
  have hall : ∀ n : ℕ,
      (∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n)) ≤ C / (ENNReal.ofReal M) ^ δ := by
    intro n
    let g := (hZ n).mk (Z n)
    have hg_ae : Z n =ᵐ[μ n] g := (hZ n).ae_eq_mk
    have hset_g : MeasurableSet {ω : Ω n | M < ‖g ω‖} :=
      measurableSet_lt measurable_const (hZ n).stronglyMeasurable_mk.norm.measurable
    have hset_ae : ({ω : Ω n | M < ‖Z n ω‖} : Set (Ω n)) =ᵐ[μ n] {ω : Ω n | M < ‖g ω‖} :=
      hg_ae.mono fun ω hω => propext (by simp [hω])
    have heq_int : (∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n)) =
        ∫⁻ ω, {ω' : Ω n | M < ‖g ω'‖}.indicator (fun ω' => ‖g ω'‖ₑ) ω ∂(μ n) := by
      rw [lintegral_indicator hset_g, Measure.restrict_congr_set hset_ae.symm]
      exact lintegral_congr_ae (ae_restrict_of_ae (hg_ae.mono fun _ h => by simp [h]))
    have heq_rpow : (∫⁻ ω, ‖g ω‖ₑ ^ (1 + δ) ∂(μ n)) = ∫⁻ ω, ‖Z n ω‖ₑ ^ (1 + δ) ∂(μ n) :=
      lintegral_congr_ae (hg_ae.symm.mono fun _ h => by simp [h])
    have hmul_le : (ENNReal.ofReal M) ^ δ *
        (∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n)) ≤ C := by
      rw [heq_int, ← lintegral_const_mul' _ _ hM_enn_top]
      refine (lintegral_mono fun ω => ?_).trans ((le_of_eq heq_rpow).trans (hC n))
      by_cases hω : ω ∈ {ω' : Ω n | M < ‖g ω'‖}
      · rw [Set.indicator_of_mem hω]
        have hgt : M < ‖g ω‖ := hω
        have hge_enn : ENNReal.ofReal M ≤ ‖g ω‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hgt.le
        have hpos_g : ‖g ω‖ₑ ≠ 0 := by
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_pos.mpr (lt_trans hM_pos hgt)).ne'
        have hrpow_le : (ENNReal.ofReal M) ^ δ ≤ ‖g ω‖ₑ ^ δ :=
          ENNReal.rpow_le_rpow hge_enn hδ.le
        calc (ENNReal.ofReal M) ^ δ * ‖g ω‖ₑ
            ≤ ‖g ω‖ₑ ^ δ * ‖g ω‖ₑ := mul_le_mul_of_nonneg_right hrpow_le zero_le
          _ = ‖g ω‖ₑ ^ δ * ‖g ω‖ₑ ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = ‖g ω‖ₑ ^ (1 + δ) := by
              rw [← ENNReal.rpow_add δ 1 hpos_g (enorm_ne_top), add_comm]
      · rw [Set.indicator_of_notMem hω, mul_zero]
        exact zero_le
    exact (ENNReal.le_div_iff_mul_le (Or.inl hM_enn_pos.ne') (Or.inl hM_enn_top)).mpr
      (by rwa [mul_comm])
  have hconst_ls : Filter.limsup (fun _ : ℕ => C / (ENNReal.ofReal M) ^ δ) atTop =
      C / (ENNReal.ofReal M) ^ δ := limsup_const _
  exact (limsup_le_limsup (Eventually.of_forall hall)).trans
    (hconst_ls.le.trans (hM₀ M ((le_max_left M₀ 1).trans hM)).le)

/-- ECON Theorem 6.13.
If `δ > 0` and `∀ n, ∫⁻ ω, ‖Z n ω‖ₑ ^ (1 + δ) ∂μ ≤ C` with `C ≠ ⊤` on a finite-measure space
`(Ω, μ)`, then `Z` is uniformly integrable in both Mathlib's `UniformIntegrable Z 1 μ` sense and
Hansen's `AsympUI (fun _ => μ) Z` sense. -/
theorem theorem_6_13
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : ℕ → Ω → E}
    {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ n, AEStronglyMeasurable (Z n) μ)
    {C : ℝ≥0∞} (hC_fin : C ≠ ⊤)
    (hC : ∀ n, (∫⁻ ω, ‖Z n ω‖ₑ ^ (1 + δ) ∂μ) ≤ C) :
    UniformIntegrable Z 1 μ ∧ AsympUI (fun _ => μ) Z := by
  have hAUI : AsympUI (fun _ => μ) Z := theorem_6_13_varying hδ hZ hC_fin hC
  have hint : ∀ n, Integrable (Z n) μ := by
    intro n
    refine ⟨hZ n, ?_⟩
    have hpt : ∀ ω, ‖Z n ω‖ₑ ≤ 1 + ‖Z n ω‖ₑ ^ (1 + δ) := by
      intro ω
      by_cases h1 : ‖Z n ω‖ₑ ≤ 1
      · exact h1.trans le_self_add
      · have hgt : 1 < ‖Z n ω‖ₑ := not_le.mp h1
        have hp : ‖Z n ω‖ₑ ^ (1 : ℝ) ≤ ‖Z n ω‖ₑ ^ (1 + δ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
        rw [ENNReal.rpow_one] at hp
        exact hp.trans le_add_self
    calc (∫⁻ ω, ‖Z n ω‖ₑ ∂μ)
        ≤ ∫⁻ ω, (1 + ‖Z n ω‖ₑ ^ (1 + δ)) ∂μ := lintegral_mono hpt
      _ = (∫⁻ _ω, (1 : ℝ≥0∞) ∂μ) + ∫⁻ ω, ‖Z n ω‖ₑ ^ (1 + δ) ∂μ :=
          lintegral_add_left measurable_const _
      _ ≤ μ Set.univ + C := by
          rw [lintegral_const, one_mul]
          exact add_le_add le_rfl (hC n)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top μ Set.univ, lt_top_iff_ne_top.mpr hC_fin⟩
  exact ⟨(asympUI_iff_uniformIntegrable hint).mp hAUI, hAUI⟩

/-- ECON Theorem 6.13.
`limsup` form stated in the remark: if `δ > 0` and
`limsup_{n → ∞} ∫⁻ ‖Z_n‖ₑ ^ (1 + δ) ∂(μ n) < ∞`, then `AsympUI μ Z` (Definition 6.4). -/
theorem theorem_6_13_limsup
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ n, AEStronglyMeasurable (Z n) (μ n))
    (hC : Filter.limsup (fun n => ∫⁻ ω, ‖Z n ω‖ₑ ^ (1 + δ) ∂(μ n)) atTop < ⊤) :
    AsympUI μ Z := by
  set L := Filter.limsup (fun n => ∫⁻ ω, ‖Z n ω‖ₑ ^ (1 + δ) ∂(μ n)) atTop with hL
  have hLC : L < L + 1 := ENNReal.lt_add_right hC.ne one_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hLC)
  let Z' : ∀ n, Ω n → E := fun n => if N ≤ n then Z n else 0
  have hZ' : ∀ n, AEStronglyMeasurable (Z' n) (μ n) := by
    intro n
    by_cases h : N ≤ n
    · simp only [Z', h, ↓reduceIte]
      exact hZ n
    · simp only [Z', h, ↓reduceIte]
      exact aestronglyMeasurable_const
  have h0 : (0 : ℝ≥0∞) ^ (1 + δ) = 0 := ENNReal.zero_rpow_of_pos (by linarith)
  have hC' : ∀ n, (∫⁻ ω, ‖Z' n ω‖ₑ ^ (1 + δ) ∂(μ n)) ≤ L + 1 := by
    intro n
    by_cases h : N ≤ n
    · simp only [Z', h, ↓reduceIte]
      exact (hN n h).le
    · have hz : ∀ ω, ‖Z' n ω‖ₑ ^ (1 + δ) = 0 := by
        intro ω
        simp only [Z', h, ↓reduceIte, Pi.zero_apply]
        rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero, h0]
      simp only [hz, lintegral_zero, zero_le]
  have hAUI' : AsympUI μ Z' :=
    theorem_6_13_varying hδ hZ' (ENNReal.add_ne_top.mpr ⟨hC.ne, ENNReal.one_ne_top⟩) hC'
  unfold AsympUI at hAUI' ⊢
  refine hAUI'.congr fun M => ?_
  refine Filter.limsup_congr (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  simp only [Z', hn, ↓reduceIte]

private lemma theorem_6_14_scalar
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : ∀ n, Ω n → ℝ} {W_inf : Ω' → ℝ}
    (hW : TendstoInDistribution W atTop W_inf μ μ')
    (hint : ∀ᶠ n in atTop, Integrable (W n) (μ n))
    (hUI : AsympUI μ W) :
    Integrable W_inf μ' ∧
      Tendsto (fun n => ∫ ω, W n ω ∂(μ n)) atTop (𝓝 (∫ ω', W_inf ω' ∂μ')) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hUI.eventually (Iio_mem_nhds zero_lt_one))
  set K₀ : ℝ := max M₀ 0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (hM₀ K₀ (le_max_left M₀ 0)))
  have hshift_dist : TendstoInDistribution (fun k => W (k + N₀)) atTop W_inf
      (fun k => μ (k + N₀)) μ' :=
    ⟨fun k => hW.forall_aemeasurable (k + N₀), hW.aemeasurable_limit,
      (tendsto_add_atTop_iff_nat N₀).mpr hW.tendsto⟩
  have hL1_shift : ∀ k : ℕ,
      (∫⁻ ω, ‖W (k + N₀) ω‖ₑ ∂(μ (k + N₀))) ≤ ENNReal.ofReal K₀ + 1 := by
    intro k
    set n := k + N₀
    let g := (hW.forall_aemeasurable n).mk (W n)
    have hg_ae : W n =ᵐ[μ n] g := (hW.forall_aemeasurable n).ae_eq_mk
    have hset_g : MeasurableSet {ω : Ω n | K₀ < ‖g ω‖} :=
      measurableSet_lt measurable_const (hW.forall_aemeasurable n).measurable_mk.norm
    have hset_ae : ({ω : Ω n | K₀ < ‖W n ω‖} : Set (Ω n)) =ᵐ[μ n] {ω : Ω n | K₀ < ‖g ω‖} :=
      hg_ae.mono fun ω hω => propext (by simp [hω])
    have hind_eq : (∫⁻ ω, {ω' : Ω n | K₀ < ‖g ω'‖}.indicator (fun ω' => ‖g ω'‖ₑ) ω ∂(μ n)) =
        ∫⁻ ω in {ω | K₀ < ‖W n ω‖}, ‖W n ω‖ₑ ∂(μ n) := by
      rw [lintegral_indicator hset_g, Measure.restrict_congr_set hset_ae.symm]
      exact lintegral_congr_ae (ae_restrict_of_ae (hg_ae.symm.mono fun _ h => by simp [h]))
    have hpt : ∀ ω, ‖g ω‖ₑ ≤
        ENNReal.ofReal K₀ + {ω' : Ω n | K₀ < ‖g ω'‖}.indicator (fun ω' => ‖g ω'‖ₑ) ω := by
      intro ω
      by_cases h : ω ∈ {ω' : Ω n | K₀ < ‖g ω'‖}
      · rw [Set.indicator_of_mem h]
        exact le_add_self
      · rw [Set.indicator_of_notMem h, add_zero, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (not_lt.mp h)
    calc (∫⁻ ω, ‖W n ω‖ₑ ∂(μ n))
        = ∫⁻ ω, ‖g ω‖ₑ ∂(μ n) := lintegral_congr_ae (hg_ae.mono fun _ h => by simp [h])
      _ ≤ ∫⁻ ω, (ENNReal.ofReal K₀ +
            {ω' : Ω n | K₀ < ‖g ω'‖}.indicator (fun ω' => ‖g ω'‖ₑ) ω) ∂(μ n) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal K₀ +
            ∫⁻ ω, {ω' : Ω n | K₀ < ‖g ω'‖}.indicator (fun ω' => ‖g ω'‖ₑ) ω ∂(μ n) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal K₀ + 1 := by
          rw [hind_eq]
          exact add_le_add le_rfl (hN₀ n (Nat.le_add_left N₀ k)).le
  have hW_inf_lint := theorem_6_12 hshift_dist hL1_shift
  have hW_inf_int : Integrable W_inf μ' :=
    ⟨hW.aemeasurable_limit.aestronglyMeasurable,
      lt_of_le_of_lt hW_inf_lint (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)⟩
  refine ⟨hW_inf_int, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3_pos : 0 < ε / 3 := by positivity
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hUI.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε3_pos)))
  have hW0_tail : Tendsto (fun M : ℝ =>
      ∫ ω', (if M < |W_inf ω'| then |W_inf ω'| else 0) ∂μ') atTop (𝓝 0) := by
    have hmeas_M : ∀ M : ℝ, AEStronglyMeasurable
        (fun ω' => if M < |W_inf ω'| then |W_inf ω'| else 0) μ' := fun M =>
      ((Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
        measurable_id.abs measurable_const).comp_aemeasurable
          hW_inf_int.aemeasurable).aestronglyMeasurable
    have hdom_M : ∀ M : ℝ, ∀ᵐ ω' ∂μ',
        ‖if M < |W_inf ω'| then |W_inf ω'| else 0‖ ≤ |W_inf ω'| := fun M =>
      ae_of_all μ' fun ω' => by split_ifs <;> simp
    have hpt_lim : ∀ᵐ ω' ∂μ',
        Tendsto (fun M : ℝ => if M < |W_inf ω'| then |W_inf ω'| else 0) atTop (𝓝 0) := by
      refine ae_of_all μ' fun ω' => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |W_inf ω'|] with M hM
      simp [not_lt.mpr hM]
    simpa using tendsto_integral_filter_of_dominated_convergence (fun ω' => |W_inf ω'|)
      (Eventually.of_forall hmeas_M) (Eventually.of_forall hdom_M) hW_inf_int.abs hpt_lim
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hW0_tail.eventually (Iio_mem_nhds hε3_pos))
  set M : ℝ := max (max M₁ M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hM_ge1 : M₁ ≤ M := (le_max_left M₁ M₂).trans (le_max_left _ 1)
  have hM_ge2 : M₂ ≤ M := (le_max_right M₁ M₂).trans (le_max_left _ 1)
  have hev_tail_n := eventually_lt_of_limsup_lt (hM₁ M hM_ge1)
  let clampFun : ℝ → ℝ := fun z => max (-M) (min z M)
  have hclamp_cont : Continuous clampFun :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_bdd : ∀ z : ℝ, ‖clampFun z‖ ≤ M := by
    intro z
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right z M)⟩
  let gM : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    clampFun hclamp_cont M hclamp_bdd
  have hclamp_rem : ∀ z : ℝ, |z - gM z| ≤ if M < |z| then |z| else 0 := by
    intro z
    change |z - max (-M) (min z M)| ≤ _
    split_ifs with h
    · rcases lt_abs.mp h with hz | hz
      · rw [min_eq_right hz.le, max_eq_right (by linarith),
          abs_of_pos (sub_pos.mpr hz), abs_of_pos (lt_trans hM_pos hz)]
        linarith
      · have hz' : z < -M := by linarith
        rw [min_eq_left (by linarith), max_eq_left hz'.le,
          sub_neg_eq_add, abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
    · obtain ⟨hlo, hhi⟩ := abs_le.mp (not_lt.mp h)
      rw [min_eq_left hhi, max_eq_right hlo, sub_self, abs_zero]
  have hconv_gM := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hW.forall_aemeasurable hW.aemeasurable_limit).mp hW gM
  have hev_mid := (Metric.tendsto_nhds.mp hconv_gM) (ε / 3) hε3_pos
  have hgM_int_0 : Integrable (fun ω' => gM (W_inf ω')) μ' :=
    Integrable.of_bound
      (gM.continuous.comp_aestronglyMeasurable hW_inf_int.aestronglyMeasurable)
      ‖gM‖ (ae_of_all _ fun ω' => gM.norm_coe_le_norm (W_inf ω'))
  have herr_0 : |(∫ ω', W_inf ω' ∂μ') - ∫ ω', gM (W_inf ω') ∂μ'| < ε / 3 := by
    let tail_W0 : Ω' → ℝ := fun ω' => if M < |W_inf ω'| then |W_inf ω'| else 0
    have htail_W0_meas : AEStronglyMeasurable tail_W0 μ' :=
      ((Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
        measurable_id.abs measurable_const).comp_aemeasurable
          hW_inf_int.aemeasurable).aestronglyMeasurable
    have htail_W0_int : Integrable tail_W0 μ' :=
      hW_inf_int.abs.mono' htail_W0_meas (ae_of_all _ fun ω' => by dsimp [tail_W0]; split_ifs <;> simp)
    rw [← integral_sub hW_inf_int hgM_int_0]
    calc |∫ ω', (W_inf ω' - gM (W_inf ω')) ∂μ'|
        ≤ ∫ ω', |W_inf ω' - gM (W_inf ω')| ∂μ' := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω' => W_inf ω' - gM (W_inf ω'))
      _ ≤ ∫ ω', tail_W0 ω' ∂μ' :=
          integral_mono (hW_inf_int.sub hgM_int_0).abs htail_W0_int fun ω' => hclamp_rem (W_inf ω')
      _ < ε / 3 := hM₂ M hM_ge2
  filter_upwards [hint, hev_tail_n, hev_mid] with n hint_n htail_n hmid_n
  have hgM_int_n : Integrable (fun ω => gM (W n ω)) (μ n) :=
    Integrable.of_bound
      (gM.continuous.comp_aestronglyMeasurable hint_n.aestronglyMeasurable)
      ‖gM‖ (ae_of_all _ fun ω => gM.norm_coe_le_norm (W n ω))
  let tail_Wn : Ω n → ℝ := fun ω => if M < |W n ω| then |W n ω| else 0
  have htail_Wn_meas : AEStronglyMeasurable tail_Wn (μ n) :=
    ((Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
      measurable_id.abs measurable_const).comp_aemeasurable
        hint_n.aemeasurable).aestronglyMeasurable
  have htail_Wn_int : Integrable tail_Wn (μ n) :=
    hint_n.abs.mono' htail_Wn_meas (ae_of_all _ fun ω => by dsimp [tail_Wn]; split_ifs <;> simp)
  have htail_Wn_le : (∫ ω, tail_Wn ω ∂(μ n)) ≤ ε / 3 := by
    let gm := hint_n.aestronglyMeasurable.mk (W n)
    have hgm_ae : W n =ᵐ[μ n] gm := hint_n.aestronglyMeasurable.ae_eq_mk
    let Sg : Set (Ω n) := {ω : Ω n | M < |gm ω|}
    have hm_set : MeasurableSet Sg :=
      measurableSet_lt measurable_const
        hint_n.aestronglyMeasurable.stronglyMeasurable_mk.measurable.abs
    have hset_ae : ({ω : Ω n | M < ‖W n ω‖} : Set (Ω n)) =ᵐ[μ n] Sg :=
      hgm_ae.mono fun ω hω => propext (by simp [Sg, hω])
    have hofReal_eq : ENNReal.ofReal (∫ ω, tail_Wn ω ∂(μ n)) =
        ∫⁻ ω in {ω | M < ‖W n ω‖}, ‖W n ω‖ₑ ∂(μ n) := by
      have h1 := ofReal_integral_norm_eq_lintegral_enorm htail_Wn_int
      have hnn : ∀ ω, ‖tail_Wn ω‖ = tail_Wn ω := fun ω => by
        dsimp [tail_Wn]; split_ifs <;> simp
      simp_rw [hnn] at h1
      rw [h1]
      have hind_ae : (fun ω => ‖tail_Wn ω‖ₑ) =ᵐ[μ n]
          Sg.indicator (fun ω => ‖gm ω‖ₑ) := by
        filter_upwards [hgm_ae] with ω hω
        dsimp [tail_Wn]
        rw [hω]
        by_cases h : M < |gm ω|
        · have hmem : ω ∈ Sg := h
          rw [Set.indicator_of_mem hmem]
          simp [h]
        · have hnmem : ω ∉ Sg := h
          rw [Set.indicator_of_notMem hnmem]
          simp [h]
      rw [lintegral_congr_ae hind_ae, lintegral_indicator hm_set,
        Measure.restrict_congr_set hset_ae.symm]
      exact lintegral_congr_ae (ae_restrict_of_ae (hgm_ae.symm.mono fun _ h => by simp [h]))
    have hlt_enn : ENNReal.ofReal (∫ ω, tail_Wn ω ∂(μ n)) < ENNReal.ofReal (ε / 3) := by
      rwa [hofReal_eq]
    exact ((ENNReal.ofReal_lt_ofReal_iff hε3_pos).mp hlt_enn).le
  have herr_n : |(∫ ω, W n ω ∂(μ n)) - ∫ ω, gM (W n ω) ∂(μ n)| ≤ ε / 3 := by
    rw [← integral_sub hint_n hgM_int_n]
    calc |∫ ω, (W n ω - gM (W n ω)) ∂(μ n)|
        ≤ ∫ ω, |W n ω - gM (W n ω)| ∂(μ n) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω => W n ω - gM (W n ω))
      _ ≤ ∫ ω, tail_Wn ω ∂(μ n) :=
          integral_mono (hint_n.sub hgM_int_n).abs htail_Wn_int fun ω => hclamp_rem (W n ω)
      _ ≤ ε / 3 := htail_Wn_le
  have herr_mid : |(∫ ω, gM (W n ω) ∂(μ n)) - ∫ ω', gM (W_inf ω') ∂μ'| < ε / 3 := by
    simpa [Real.dist_eq] using hmid_n
  rw [Real.dist_eq]
  have htri : |(∫ ω, W n ω ∂(μ n)) - ∫ ω', W_inf ω' ∂μ'| ≤
      |(∫ ω, W n ω ∂(μ n)) - ∫ ω, gM (W n ω) ∂(μ n)| +
      |(∫ ω, gM (W n ω) ∂(μ n)) - ∫ ω', gM (W_inf ω') ∂μ'| +
      |(∫ ω', W_inf ω' ∂μ') - ∫ ω', gM (W_inf ω') ∂μ'| := by
    have h1 := abs_sub_le (∫ ω, W n ω ∂(μ n)) (∫ ω, gM (W n ω) ∂(μ n)) (∫ ω', W_inf ω' ∂μ')
    have h2 := abs_sub_le (∫ ω, gM (W n ω) ∂(μ n)) (∫ ω', gM (W_inf ω') ∂μ') (∫ ω', W_inf ω' ∂μ')
    have hsym := abs_sub_comm (∫ ω', gM (W_inf ω') ∂μ') (∫ ω', W_inf ω' ∂μ')
    linarith
  linarith

/-- ECON Theorem 6.14.
Convergence of moments under weak convergence and uniform integrability (allowing varying probability
spaces `(Ω n, μ n)` and eventual integrability): if `Z_n →_d Z_inf` in `EuclideanSpace ℝ (Fin k)`,
`∀ᶠ n, Integrable (Z n) (μ n)`, and `AsympUI μ Z`, then `Z_inf` is integrable and
`∫ Z_n ∂(μ n) → ∫ Z_inf ∂μ'`. -/
theorem theorem_6_14
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {k : ℕ} {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)} {Z_inf : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : TendstoInDistribution Z atTop Z_inf μ μ')
    (hint : ∀ᶠ n in atTop, Integrable (Z n) (μ n))
    (hUI : AsympUI μ Z) :
    Integrable Z_inf μ' ∧
      Tendsto (fun n => ∫ ω, Z n ω ∂(μ n)) atTop (𝓝 (∫ ω', Z_inf ω' ∂μ')) := by
  have hcoord : ∀ j : Fin k,
      Integrable (fun ω' => Z_inf ω' j) μ' ∧
        Tendsto (fun n => ∫ ω, Z n ω j ∂(μ n)) atTop (𝓝 (∫ ω', Z_inf ω' j ∂μ')) := by
    intro j
    let proj_j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hZ_j : TendstoInDistribution (fun n ω => Z n ω j) atTop (fun ω' => Z_inf ω' j) μ μ' :=
      hZ.continuous_comp proj_j.continuous
    have hint_j : ∀ᶠ n in atTop, Integrable (fun ω => Z n ω j) (μ n) :=
      hint.mono fun n hn => integrable_piLp_iff.mp hn j
    have hUI_j : AsympUI μ (fun n ω => Z n ω j) := by
      rw [AsympUI, ENNReal.tendsto_atTop_zero]
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hUI.eventually (Iio_mem_nhds hε))
      refine ⟨M₀, fun M hM => ?_⟩
      have hall : ∀ n : ℕ,
          (∫⁻ ω in {ω | M < ‖Z n ω j‖}, ‖Z n ω j‖ₑ ∂(μ n)) ≤
            ∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n) := by
        intro n
        have hle_norm : ∀ ω, ‖Z n ω j‖ ≤ ‖Z n ω‖ := fun ω => PiLp.norm_apply_le (Z n ω) j
        have hsub : {ω : Ω n | M < ‖Z n ω j‖} ⊆ {ω : Ω n | M < ‖Z n ω‖} :=
          fun ω hω => lt_of_lt_of_le hω (hle_norm ω)
        exact (lintegral_mono_set hsub).trans (lintegral_mono fun ω => by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hle_norm ω))
      exact (limsup_le_limsup (Eventually.of_forall hall)).trans (hM₀ M hM).le
    exact theorem_6_14_scalar hZ_j hint_j hUI_j
  have hZ_inf_int : Integrable Z_inf μ' :=
    integrable_piLp_iff.mpr fun j => (hcoord j).1
  refine ⟨hZ_inf_int, ?_⟩
  have hpi : Tendsto (fun n => (EuclideanSpace.equiv (Fin k) ℝ) (∫ ω, Z n ω ∂(μ n)))
      atTop (𝓝 ((EuclideanSpace.equiv (Fin k) ℝ) (∫ ω', Z_inf ω' ∂μ'))) := by
    rw [tendsto_pi_nhds]
    intro j
    let proj_j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hlim_j : ((EuclideanSpace.equiv (Fin k) ℝ) (∫ ω', Z_inf ω' ∂μ')) j =
        ∫ ω', Z_inf ω' j ∂μ' :=
      (proj_j.integral_comp_comm hZ_inf_int).symm
    rw [hlim_j]
    refine (hcoord j).2.congr' ?_
    filter_upwards [hint] with n hn
    exact proj_j.integral_comp_comm hn
  have hcomp := ((EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.tendsto _).comp hpi
  rw [(EuclideanSpace.equiv (Fin k) ℝ).symm_apply_apply] at hcomp
  exact hcomp.congr fun _ => (EuclideanSpace.equiv (Fin k) ℝ).symm_apply_apply _

/-- ECON Theorem 6.14.
Book form without a separate integrability hypothesis: if `Z_n →_d Z_inf` in
`EuclideanSpace ℝ (Fin k)` and `AsympUI μ Z`, then `Z_n` is eventually integrable (as in the
remark's first step), `Z_inf` is integrable, and `∫ Z_n ∂(μ n) → ∫ Z_inf ∂μ'`. -/
theorem theorem_6_14_of_asympUI
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {k : ℕ} {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)} {Z_inf : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : TendstoInDistribution Z atTop Z_inf μ μ')
    (hUI : AsympUI μ Z) :
    Integrable Z_inf μ' ∧
      Tendsto (fun n => ∫ ω, Z n ω ∂(μ n)) atTop (𝓝 (∫ ω', Z_inf ω' ∂μ')) := by
  refine theorem_6_14 hZ ?_ hUI
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hUI.eventually (Iio_mem_nhds zero_lt_one))
  set K : ℝ := max M₀ 0 with hK
  filter_upwards [eventually_lt_of_limsup_lt (hM₀ K (le_max_left M₀ 0))] with n hn
  refine ⟨(hZ.forall_aemeasurable n).aestronglyMeasurable, ?_⟩
  have hpt : ∀ ω, ‖Z n ω‖ₑ ≤
      ENNReal.ofReal K + {ω | K < ‖Z n ω‖}.indicator (fun ω => ‖Z n ω‖ₑ) ω := by
    intro ω
    by_cases h : K < ‖Z n ω‖
    · rw [Set.indicator_of_mem (show ω ∈ {ω | K < ‖Z n ω‖} from h)]
      exact le_add_self
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | K < ‖Z n ω‖} from h), add_zero, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (not_lt.mp h)
  have hbound : (∫⁻ ω, ‖Z n ω‖ₑ ∂(μ n)) ≤
      ENNReal.ofReal K + ∫⁻ ω in {ω | K < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n) := by
    calc (∫⁻ ω, ‖Z n ω‖ₑ ∂(μ n))
        ≤ ∫⁻ ω, (ENNReal.ofReal K +
            {ω | K < ‖Z n ω‖}.indicator (fun ω => ‖Z n ω‖ₑ) ω) ∂(μ n) := lintegral_mono hpt
      _ = ENNReal.ofReal K +
            ∫⁻ ω, {ω | K < ‖Z n ω‖}.indicator (fun ω => ‖Z n ω‖ₑ) ω ∂(μ n) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal K + ∫⁻ ω in {ω | K < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂(μ n) :=
          add_le_add le_rfl (lintegral_indicator_le _ _)
  show (∫⁻ ω, ‖Z n ω‖ₑ ∂(μ n)) < ⊤
  exact lt_of_le_of_lt hbound
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hn.trans ENNReal.one_lt_top⟩)

/-- ECON Theorem 6.15.
Maximum of uniformly integrable `r`-th powers (`r > 0`, with no independence or individual moment
finiteness assumption beyond `AsympUI`): if `fun i ω => ‖Y i ω‖ ^ r` satisfies `AsympUI (fun _ => P)`,
then `n^{-1/r} max_{i < n} ‖Y_i‖ →_p 0`. -/
theorem theorem_6_15
    {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} {r : ℝ}
    (hr : 0 < r)
    (hY : ∀ i, AEMeasurable (fun ω => ‖Y i ω‖) P)
    (hUI : AsympUI (fun _ => P) (fun i ω => ‖Y i ω‖ ^ r)) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖Y i ω‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
  let W : ℕ → Ω → ℝ := fun i ω => ‖Y i ω‖ ^ r
  have hW_aem : ∀ i, AEMeasurable (W i) P := fun i =>
    ((continuous_id.rpow_const fun _ => Or.inr hr.le).measurable).comp_aemeasurable (hY i)
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  set ε_r : ℝ := (min ε 1).toReal / 2
  have hε_r_pos : 0 < ε_r := by
    dsimp [ε_r]
    exact half_pos (ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
      (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne)
  have hδr_pos : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hUI.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (mul_pos hε_r_pos hδr_pos))))
  set M : ℝ := max M₀ 0
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (hM₀ M (le_max_left M₀ 0)))
  have hprefix_lim : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range I₀, P {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω})
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _i ∈ Finset.range I₀, (0 : ℝ≥0∞) := by simp
    rw [h0]
    refine tendsto_finsetSum (Finset.range I₀) fun i _ => ?_
    let gi := (hW_aem i).mk (W i)
    have hgi_ae : W i =ᵐ[P] gi := (hW_aem i).ae_eq_mk
    have hgi_meas : Measurable gi := (hW_aem i).measurable_mk
    have hcongr : ∀ n : ℕ, P {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω} =
        P {ω : Ω | (n : ℝ) * δ ^ r ≤ gi ω} := fun n =>
      measure_congr (hgi_ae.mono fun ω hω => propext (by simp [hω]))
    simp_rw [hcongr]
    have hanti : Antitone (fun n : ℕ => {ω : Ω | (n : ℝ) * δ ^ r ≤ gi ω}) := by
      intro m n hmn ω hω
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hδr_pos.le).trans hω
    have hinter : (⋂ n : ℕ, {ω : Ω | (n : ℝ) * δ ^ r ≤ gi ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt (gi ω / δ ^ r)
      exact ⟨n, not_le.mpr ((div_lt_iff₀ hδr_pos).mp hn)⟩
    have hlim_i := tendsto_measure_iInter_atTop
      (fun n => (measurableSet_le measurable_const hgi_meas).nullMeasurableSet)
      hanti ⟨0, measure_ne_top P _⟩
    rwa [hinter, measure_empty] at hlim_i
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hprefix_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε_r_pos)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (M / δ ^ r)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn_N1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_M : M < (n : ℝ) * δ ^ r := by
    have hgt : M / δ ^ r < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hn))
    rwa [div_lt_iff₀ hδr_pos] at hgt
  have hsub_union : {ω : Ω | δ ≤ ‖(n : ℝ) ^ (-(1 / r)) *
      ((Finset.sup (Finset.range n) fun i => ‖Y i ω‖₊ : ℝ≥0) : ℝ) - 0‖} ⊆
      (⋃ i ∈ Finset.range I₀, {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω}) ∪
        (⋃ i ∈ (Finset.range n).filter (I₀ ≤ ·), {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_of_nonneg (NNReal.coe_nonneg _)] at hω
    have hsup_ge : δ * (n : ℝ) ^ (1 / r) ≤
        ((Finset.sup (Finset.range n) fun i => ‖Y i ω‖₊ : ℝ≥0) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hω (Real.rpow_nonneg hn_pos.le (1 / r))
      rw [mul_comm ((n : ℝ) ^ (-(1 / r))) _, mul_assoc, ← Real.rpow_add hn_pos,
        neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul
    obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup (Finset.range n)
      (Finset.nonempty_range_iff.mpr (by omega)) (fun j => ‖Y j ω‖₊)
    rw [hi_eq] at hsup_ge
    change δ * (n : ℝ) ^ (1 / r) ≤ ‖Y i ω‖ at hsup_ge
    have hrpow := Real.rpow_le_rpow (by positivity) hsup_ge hr.le
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one, mul_comm] at hrpow
    by_cases hi_lt : i < I₀
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hi_lt) hrpow)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hi_mem, not_lt.mp hi_lt⟩) hrpow)
  have htail_term : ∀ i ∈ (Finset.range n).filter (I₀ ≤ ·),
      P {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω} ≤
        ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r) := by
    intro i hi
    have hi_ge : I₀ ≤ i := (Finset.mem_filter.mp hi).2
    have hnd_pos : 0 < (n : ℝ) * δ ^ r := mul_pos hn_pos hδr_pos
    let gi := (hW_aem i).mk (W i)
    have hgi_ae : W i =ᵐ[P] gi := (hW_aem i).ae_eq_mk
    have hgi_meas : Measurable gi := (hW_aem i).measurable_mk
    let Sgi : Set Ω := {ω : Ω | M < |gi ω|}
    let ind_i : Ω → ℝ≥0∞ := Sgi.indicator (fun ω => ‖gi ω‖ₑ)
    have hm_set : MeasurableSet Sgi :=
      measurableSet_lt measurable_const hgi_meas.abs
    have hind_meas : Measurable ind_i := hgi_meas.enorm.indicator hm_set
    have hcongr_ev : P {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω} =
        P {ω : Ω | (n : ℝ) * δ ^ r ≤ gi ω} :=
      measure_congr (hgi_ae.mono fun ω hω => propext (by simp [hω]))
    have hsub_ind : {ω : Ω | (n : ℝ) * δ ^ r ≤ gi ω} ⊆
        {ω : Ω | ENNReal.ofReal ((n : ℝ) * δ ^ r) ≤ ind_i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hgi_pos : 0 < gi ω := lt_of_lt_of_le hnd_pos hω
      have hM_mem : ω ∈ Sgi := by
        show M < |gi ω|
        rw [abs_of_pos hgi_pos]
        exact lt_of_lt_of_le hn_M hω
      dsimp [ind_i]
      rw [Set.indicator_of_mem hM_mem, ← ofReal_norm, Real.norm_of_nonneg hgi_pos.le]
      exact ENNReal.ofReal_le_ofReal hω
    have hlint_ind : (∫⁻ ω, ind_i ω ∂P) = ∫⁻ ω in {ω | M < ‖W i ω‖}, ‖W i ω‖ₑ ∂P := by
      dsimp [ind_i]
      rw [lintegral_indicator hm_set]
      have hset_ae : ({ω : Ω | M < ‖W i ω‖} : Set Ω) =ᵐ[P] Sgi :=
        hgi_ae.mono fun ω hω => propext (by simp [Sgi, hω])
      rw [Measure.restrict_congr_set hset_ae.symm]
      exact lintegral_congr_ae (ae_restrict_of_ae (hgi_ae.symm.mono fun _ h => by simp [h]))
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hind_meas.aemeasurable
      (ENNReal.ofReal ((n : ℝ) * δ ^ r))
    rw [hlint_ind, mul_comm] at hmarkov
    have h1 : P {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω} * ENNReal.ofReal ((n : ℝ) * δ ^ r) ≤
        ENNReal.ofReal (ε_r * δ ^ r) := by
      rw [hcongr_ev]
      exact (mul_le_mul_of_nonneg_right (measure_mono hsub_ind) zero_le).trans
        (hmarkov.trans (hI₀ i hi_ge).le)
    exact (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hnd_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr h1
  have hcard_le : ((Finset.range n).filter (I₀ ≤ ·)).card ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  calc P {ω : Ω | δ ≤ ‖(n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖Y i ω‖₊ : ℝ≥0) : ℝ) - 0‖}
      ≤ P ((⋃ i ∈ Finset.range I₀, {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω}) ∪
          (⋃ i ∈ (Finset.range n).filter (I₀ ≤ ·), {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω})) :=
        measure_mono hsub_union
    _ ≤ P (⋃ i ∈ Finset.range I₀, {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω}) +
          P (⋃ i ∈ (Finset.range n).filter (I₀ ≤ ·), {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω}) :=
        measure_union_le _ _
    _ ≤ (∑ i ∈ Finset.range I₀, P {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω}) +
          ∑ i ∈ (Finset.range n).filter (I₀ ≤ ·), P {ω : Ω | (n : ℝ) * δ ^ r ≤ W i ω} :=
        add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
    _ ≤ ENNReal.ofReal ε_r +
          ∑ _i ∈ (Finset.range n).filter (I₀ ≤ ·),
            (ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r)) :=
        add_le_add (hN₁ n hn_N1).le (Finset.sum_le_sum htail_term)
    _ ≤ ENNReal.ofReal ε_r + ENNReal.ofReal ε_r := by
        refine add_le_add le_rfl ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (((Finset.range n).filter (I₀ ≤ ·)).card : ℝ≥0∞) *
              (ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r))
            ≤ (n : ℝ≥0∞) * (ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) zero_le
          _ = ENNReal.ofReal ε_r := by
              rw [← ENNReal.ofReal_div_of_pos (mul_pos hn_pos hδr_pos),
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
              congr 1
              field_simp [hn_pos.ne', hδr_pos.ne']
    _ = min ε 1 := by
        rw [← ENNReal.ofReal_add hε_r_pos.le hε_r_pos.le]
        dsimp [ε_r]
        rw [add_halves, ENNReal.ofReal_toReal
          (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne]
    _ ≤ ε := min_le_left ε 1

/-- ECON Theorem 6.15.
Specialization of Theorem 6.15 under Mathlib's `UniformIntegrable (fun i ω => |Y i ω| ^ r) 1 P`. -/
theorem theorem_6_15_uniformIntegrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hUI : UniformIntegrable (fun i ω => |Y i ω| ^ r) 1 P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖Y i ω‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) :=
  Hansen_PSE.Ch09.theorem_9_7 hr hUI

/-- ECON Theorem 6.15.
Triangular-array form stated in the remark: if `r > 0` and the whole array `‖Y n i‖ ^ r`
(`i < n`) is uniformly integrable (no independence), then `n^{-1/r} max_{i < n} ‖Y n i‖ →_p 0`. -/
theorem theorem_6_15_array
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E]
    {Y : ∀ n : ℕ, Fin n → Ω → E} {r : ℝ}
    (hr : 0 < r)
    (hUI : UniformIntegrable (fun p : (Σ n : ℕ, Fin n) => fun ω => ‖Y p.1 p.2 ω‖ ^ r) 1 P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.univ.sup fun i : Fin n => ‖Y n i ω‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) :=
  Hansen_PSE.Ch09.theorem_9_7_array hr hUI

end Hansen_METRICS.Ch06
