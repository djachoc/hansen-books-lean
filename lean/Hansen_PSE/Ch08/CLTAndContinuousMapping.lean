import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.StochasticOrder
import StatLean.AsymptoticStatistics.ForMathlib.MultivariateCLT
import Mathlib.Probability.CramerWold
import Mathlib.Probability.CentralLimitTheorem

/-!
Chapter 8, Central Limit Theory: Lindeberg-Lévy CLT, Cramér-Wold, CMT, and Slutsky.

Formalizes Sections 8.6-8.8 of Hansen (2022), *Probability and Statistics for Economists*:
* `theorem_8_3`: Univariate Lindeberg-Lévy Central Limit Theorem (`σ² = 0` allowed).
* `theorem_8_4`: Cramér-Wold device restricted to unit vectors `‖lam‖ = 1` in `ℝ^k`.
* `theorem_8_5`: Multivariate Lindeberg-Lévy Central Limit Theorem with entrywise covariance
  matrix `covMatrix (X 0) P` (singular covariance allowed).
* `theorem_8_6`: Continuous Mapping Theorem on `EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)`
  under `P'`-almost everywhere continuity (`∀ᵐ ω' ∂P', ContinuousAt h (Z₀ ω')`).
* `theorem_8_7` (+ `theorem_8_7_part1`, `theorem_8_7_part2`, `theorem_8_7_part3`,
  `theorem_8_7_vec_smul`, `theorem_8_7_vec_div`): Slutsky's Theorem for sum, product, and
  quotient (`c₀ ≠ 0 → Z_n / c_n ⇝ Z₀ / c₀`), plus vector scalar-multiplication and division.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch08

open Hansen_PSE.Common

/-! ### Section 8.6: Univariate Lindeberg-Lévy Central Limit Theorem -/

/-- PSE Theorem 8.3.
Univariate Lindeberg-Lévy Central Limit Theorem: if `X_i` are i.i.d. real random variables with
`MemLp (X 0) 2 P` and `Y` has law `gaussianReal 0 (Var[X 0; P]).toNNReal`, then the standardized
sum `(√n)⁻¹ * (∑_{k<n} X_k - n * P[X_0])` converges in distribution to `Y` (`Var[X 0; P] = 0`
is allowed). -/
theorem theorem_8_3 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    (hY : HasLaw Y (gaussianReal 0 (Var[X 0; P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0]))
      atTop Y (fun _ => P) P' :=
  ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hindep hident

/-! ### Section 8.7: Cramér-Wold Device and Multivariate CLT -/

/-- PSE Theorem 8.4.
Cramér-Wold Device: a sequence of `ℝ^k`-valued random vectors `Z_n` converges in distribution to
`Z₀` if and only if `⟪Z_n, lam⟫` converges in distribution to `⟪Z₀, lam⟫` for every unit vector
`lam ∈ ℝ^k` with `‖lam‖ = 1`. -/
theorem theorem_8_4 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Z₀ : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hZ₀ : AEMeasurable Z₀ P') :
    TendstoInDistribution Z atTop Z₀ (fun _ => P) P' ↔
      ∀ lam : EuclideanSpace ℝ (Fin k), ‖lam‖ = 1 →
        TendstoInDistribution (fun n ω => ⟪Z n ω, lam⟫) atTop (fun ω' => ⟪Z₀ ω', lam⟫)
          (fun _ => P) P' := by
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner hZ₀ hZ]
  constructor
  · exact fun hall lam _ => hall lam
  · intro hunit t
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [inner_zero_right]
      exact tendstoInDistribution_of_identDistrib 0
        (fun _ => IdentDistrib.refl aemeasurable_const)
        ⟨aemeasurable_const, aemeasurable_const, by simp⟩
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
      let lam : EuclideanSpace ℝ (Fin k) := ‖t‖⁻¹ • t
      have hlam_norm : ‖lam‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ ht_pos.ne']
      have hscaled := (hunit lam hlam_norm).continuous_comp
        (g := fun u : ℝ => ‖t‖ * u) (continuous_const.mul continuous_id)
      have heq_n : (fun n => (fun u : ℝ => ‖t‖ * u) ∘ fun ω => ⟪Z n ω, lam⟫) =
          fun n ω => ⟪Z n ω, t⟫ := by
        ext n ω
        dsimp [lam]
        rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      have heq_0 : ((fun u : ℝ => ‖t‖ * u) ∘ fun ω' => ⟪Z₀ ω', lam⟫) =
          fun ω' => ⟪Z₀ ω', t⟫ := by
        ext ω'
        dsimp [lam]
        rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      rwa [heq_n, heq_0] at hscaled

/-- PSE Theorem 8.5.
Multivariate Lindeberg-Lévy Central Limit Theorem: if `X_i` are i.i.d. random vectors in
`EuclideanSpace ℝ (Fin k)` with `MemLp (X 0) 2 P` and `Y` has law
`multivariateGaussian 0 (covMatrix (X 0) P)` (singular covariance matrix allowed), then
`(√n)⁻¹ • (∑_{j<n} X_j - n • P[X_0])` converges in distribution to `Y`. -/
theorem theorem_8_5 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (X 0) P)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • (∑ j ∈ Finset.range n, X j ω - n • P[X 0]))
      atTop Y (fun _ => P) P' :=
  ProbabilityTheory.tendstoInDistribution_multivariate_clt
    (covMatrix_posSemidef hL2)
    (variance_inner_eq_dotProduct_covMatrix hL2)
    hY hL2 hindep hident

/-! ### Section 8.8: Continuous Mapping Theorem and Slutsky's Theorem -/

/-- PSE Theorem 8.6.
Continuous Mapping Theorem (Mann-Wald): if `Z_n` in `ℝ^m` converges in distribution to `Z₀`,
`h : ℝ^m → ℝ^k` is Borel measurable, and `h` is continuous at `Z₀` `P'`-almost everywhere, then
`h(Z_n)` converges in distribution to `h(Z₀)`. -/
theorem theorem_8_6
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m k : ℕ} {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω' → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    (hZ : TendstoInDistribution Z atTop Z₀ P P')
    (hh_meas : Measurable h)
    (hh_cont : ∀ᵐ ω' ∂P', ContinuousAt h (Z₀ ω')) :
    TendstoInDistribution (fun n ω => h (Z n ω)) atTop (fun ω' => h (Z₀ ω')) P P' :=
  tendstoInDistribution_comp_of_ae_continuousAt hZ hh_meas hh_cont

/-- PSE Theorem 8.7.
Vector scalar-multiplication form of Slutsky's Theorem (part 2): if `Z_n ⇝ Z₀` in a separable
Borel normed space `E` and `c_n →_p c₀` in `ℝ`, then `c_n • Z_n ⇝ c₀ • Z₀`. -/
theorem theorem_8_7_vec_smul
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {Z : ℕ → Ω → E} {Z₀ : Ω' → E} {c : ℕ → Ω → ℝ} {c₀ : ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) :
    TendstoInDistribution (fun n ω => c n ω • Z n ω) atTop (fun ω' => c₀ • Z₀ ω')
      (fun _ => P) P' :=
  hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : E × ℝ => p.2 • p.1) (continuous_snd.smul continuous_fst) hc hc_meas

/-- PSE Theorem 8.7.
Vector scalar-division form of Slutsky's Theorem (part 3): if `Z_n ⇝ Z₀` in a separable Borel
normed space `E` and `c_n →_p c₀` with `c₀ ≠ 0`, then `c_n⁻¹ • Z_n ⇝ c₀⁻¹ • Z₀`. -/
theorem theorem_8_7_vec_div
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {Z : ℕ → Ω → E} {Z₀ : Ω' → E} {c : ℕ → Ω → ℝ} {c₀ : ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) (hc₀ : c₀ ≠ 0) :
    TendstoInDistribution (fun n ω => (c n ω)⁻¹ • Z n ω) atTop (fun ω' => c₀⁻¹ • Z₀ ω')
      (fun _ => P) P' := by
  have hpair := hZ.prodMk_of_tendstoInMeasure_const Z c Z₀ hc hc_meas
  exact tendstoInDistribution_comp_of_ae_continuousAt hpair
    (h := fun p : E × ℝ => p.2⁻¹ • p.1)
    (measurable_snd.inv.smul measurable_fst)
    (ae_of_all P' fun _ => (continuousAt_snd.inv₀ hc₀).smul continuousAt_fst)

/-- PSE Theorem 8.7.
Slutsky's Theorem (part 1, sum): `Z_n ⇝ Z₀` and `c_n →_p c₀` imply `Z_n + c_n ⇝ Z₀ + c₀`. -/
theorem theorem_8_7_part1
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {Z₀ : Ω' → ℝ} {c : ℕ → Ω → ℝ} {c₀ : ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) :
    TendstoInDistribution (fun n ω => Z n ω + c n ω) atTop (fun ω' => Z₀ ω' + c₀)
      (fun _ => P) P' :=
  hZ.add_of_tendstoInMeasure_const hc hc_meas

/-- PSE Theorem 8.7.
Slutsky's Theorem (part 2, product): `Z_n ⇝ Z₀` and `c_n →_p c₀` imply `Z_n * c_n ⇝ Z₀ * c₀`. -/
theorem theorem_8_7_part2
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {Z₀ : Ω' → ℝ} {c : ℕ → Ω → ℝ} {c₀ : ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) :
    TendstoInDistribution (fun n ω => Z n ω * c n ω) atTop (fun ω' => Z₀ ω' * c₀)
      (fun _ => P) P' :=
  hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hc hc_meas

/-- PSE Theorem 8.7.
Slutsky's Theorem (part 3, quotient): `Z_n ⇝ Z₀`, `c_n →_p c₀`, and `c₀ ≠ 0` imply
`Z_n / c_n ⇝ Z₀ / c₀`. -/
theorem theorem_8_7_part3
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {Z₀ : Ω' → ℝ} {c : ℕ → Ω → ℝ} {c₀ : ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) (hc₀ : c₀ ≠ 0) :
    TendstoInDistribution (fun n ω => Z n ω / c n ω) atTop (fun ω' => Z₀ ω' / c₀)
      (fun _ => P) P' := by
  have hdiv := theorem_8_7_vec_div hZ hc hc_meas hc₀
  simpa only [smul_eq_mul, inv_mul_eq_div] using hdiv

/-- PSE Theorem 8.7.
Slutsky's Theorem: if `Z_n ⇝ Z₀` and `c_n →_p c₀` on a common probability space `(Ω, P)`, then
(1) `Z_n + c_n ⇝ Z₀ + c₀`, (2) `Z_n * c_n ⇝ Z₀ * c₀`, and (3) if `c₀ ≠ 0`,
`Z_n / c_n ⇝ Z₀ / c₀`. -/
theorem theorem_8_7
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {Z₀ : Ω' → ℝ} {c : ℕ → Ω → ℝ} {c₀ : ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) :
    TendstoInDistribution (fun n ω => Z n ω + c n ω) atTop (fun ω' => Z₀ ω' + c₀)
        (fun _ => P) P' ∧
      TendstoInDistribution (fun n ω => Z n ω * c n ω) atTop (fun ω' => Z₀ ω' * c₀)
        (fun _ => P) P' ∧
      (c₀ ≠ 0 → TendstoInDistribution (fun n ω => Z n ω / c n ω) atTop (fun ω' => Z₀ ω' / c₀)
        (fun _ => P) P') :=
  ⟨theorem_8_7_part1 hZ hc hc_meas,
    theorem_8_7_part2 hZ hc hc_meas,
    theorem_8_7_part3 hZ hc hc_meas⟩

/-- PSE Theorem 8.7.
Vector-sum form of Slutsky's Theorem (part 1): if `Z_n ⇝ Z₀` in a separable Borel normed group
`E` and `c_n →_p c₀` in `E`, then `Z_n + c_n ⇝ Z₀ + c₀`. -/
theorem theorem_8_7_vec_add
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {Z : ℕ → Ω → E} {Z₀ : Ω' → E} {c : ℕ → Ω → E} {c₀ : E}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) :
    TendstoInDistribution (fun n ω => Z n ω + c n ω) atTop (fun ω' => Z₀ ω' + c₀)
      (fun _ => P) P' :=
  hZ.add_of_tendstoInMeasure_const hc hc_meas

/-- PSE Theorem 8.7.
Matrix-vector form of Slutsky's Theorem (`C_n Z_n ⇝ C Z`): if `Z_n ⇝ Z₀` in `ℝ^m`
and the random linear maps `C_n : ℝ^m →L ℝ^k` satisfy `C_n →_p C₀`, then `C_n Z_n ⇝ C₀ Z₀`. -/
theorem theorem_8_7_clm_apply
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m k : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω' → EuclideanSpace ℝ (Fin m)}
    {C : ℕ → Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {C₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hC : TendstoInMeasure P C atTop (fun _ => C₀))
    (hC_meas : ∀ n, AEMeasurable (C n) P) :
    TendstoInDistribution (fun n ω => C n ω (Z n ω)) atTop (fun ω' => C₀ (Z₀ ω'))
      (fun _ => P) P' :=
  hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin m) ×
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) => p.2 p.1)
    (continuous_snd.clm_apply continuous_fst) hC hC_meas

/-- PSE Theorem 8.7.
Inverse-matrix form of Slutsky's Theorem (`C_n⁻¹ Z_n ⇝ C⁻¹ Z` for invertible `C`):
if `Z_n ⇝ Z₀` in `ℝ^m`, `C_n →_p C₀` in `ℝ^m →L ℝ^m` and `C₀` is invertible, then
`Ring.inverse C_n Z_n ⇝ Ring.inverse C₀ Z₀` (`Ring.inverse` is `0` at singular `C_n`). -/
theorem theorem_8_7_clm_inverse
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω' → EuclideanSpace ℝ (Fin m)}
    {C : ℕ → Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hC : TendstoInMeasure P C atTop (fun _ => C₀))
    (hC_meas : ∀ n, AEMeasurable (C n) P) (hC₀ : IsUnit C₀) :
    TendstoInDistribution (fun n ω => Ring.inverse (C n ω) (Z n ω)) atTop
      (fun ω' => Ring.inverse C₀ (Z₀ ω')) (fun _ => P) P' := by
  classical
  have hinv_meas : Measurable (Ring.inverse :
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) := by
    have hs : MeasurableSet
        {x : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) | IsUnit x} :=
      Units.isOpen.measurableSet
    have hcont : ContinuousOn Ring.inverse
        {x : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) | IsUnit x} := by
      rintro x ⟨u, rfl⟩
      exact (NormedRing.inverse_continuousAt u).continuousWithinAt
    have h0 : ContinuousOn
        (fun _ => (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
        {x : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) | IsUnit x}ᶜ :=
      continuousOn_const
    have heq : (Ring.inverse :
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →
          (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) =
        {x | IsUnit x}.piecewise Ring.inverse (fun _ => 0) := by
      funext x
      by_cases hx : IsUnit x
      · simp [Set.piecewise, hx]
      · simp [Set.piecewise, hx, Ring.inverse_non_unit]
    rw [heq]
    exact hcont.measurable_piecewise h0 hs
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin m) ×
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) => Ring.inverse p.2 p.1) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hinv_meas.comp measurable_snd).prodMk measurable_fst)
  have hcontAt : ∀ z : EuclideanSpace ℝ (Fin m),
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin m) ×
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) => Ring.inverse p.2 p.1)
        (z, C₀) := by
    intro z
    obtain ⟨u, hu⟩ := hC₀
    have h1 : ContinuousAt Ring.inverse C₀ := hu ▸ NormedRing.inverse_continuousAt u
    exact (ContinuousAt.comp (f := Prod.snd) (x := (z, C₀)) h1 continuousAt_snd).clm_apply
      continuousAt_fst
  have hpair := hZ.prodMk_of_tendstoInMeasure_const Z C Z₀ hC hC_meas
  exact tendstoInDistribution_comp_of_ae_continuousAt hpair hmeas
    (ae_of_all P' fun ω' => hcontAt (Z₀ ω'))

end Hansen_PSE.Ch08
