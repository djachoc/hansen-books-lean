import Hansen_METRICS.Ch10.BootstrapConvergence
import Hansen_METRICS.Ch10.BootstrapCLTAndVariance
import Hansen_METRICS.Ch10.CoverageAndRefinements
import Hansen_PSE.Ch09.HermiteAndCornishFisher
import Hansen_PSE.Common.StudentT

/-!
Bootstrap tests, refinements and regression bootstraps (ECON Theorems 10.16-10.17, Results 10.20-10.29).

(1) Regression bootstraps: the pairs bootstrap reproduces the least squares coefficient
  (Result 10.27). The wild bootstrap has mean zero and `HC0` variance (Result 10.29), and Mammen's
  and the Rademacher multiplier laws match the stated moments.
(2) Edgeworth algebra, with the expansions and the quantile tail bounds taken as hypotheses:
  Cornish-Fisher inversion (`ch10b2_cornishFisher`, and in probability
  `ch10b2_cornishFisher_prob`), parity cancellation for `|T|` (`ch10b2_abs_edgeworth`) and the
  transfer lemma with a tail bound (`ch10b2_transfer`, `ch10b2_transfer_bad`).
  These give the symmetric percentile-t test (Theorem 10.17), the bootstrap Wald test
  (Result 10.22), the nonstudentized intervals (Result 10.20) and the `BC_a` refinement.
(3) First-order validity of the bootstrap t-test (Theorem 10.16) with ideal bootstrap quantiles.

The bootstrap world is a Markov kernel `κ n : Kernel Ω (Ωs n)` as in
`Hansen_METRICS.Ch10.BootstrapModes`. Quantiles are generalized inverses
`cdfQuantile ν p = inf {x | p ≤ F_ν(x)}`, and `z_β = cdfQuantile (gaussianReal 0 1) β`.
-/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch10

open AsymptoticStatistics.EmpiricalProcess (cdfQuantile)

section Regression

open Matrix
/-- ECON Result (10.27 empirical projection coefficient).
Bootstrap second-moment matrix of one pairs-bootstrap regressor draw,
`E*[X_i* X_i*′] = ∫ X_{ι i} X_{ι i}′ d(Efron index measure)`, entrywise. -/
def ch10b2_bootGram {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => ∫ ι, X (ι i) a * X (ι i) b ∂(ch10j_efronIndexMeasure n)

/-- ECON Result (10.27 empirical projection coefficient).
Bootstrap cross moment of one pairs-bootstrap draw, `E*[X_i* Y_i*]`, entrywise. -/
def ch10b2_bootCross {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) (i : Fin n) :
    Fin k → ℝ :=
  fun a => ∫ ι, X (ι i) a * Y (ι i) ∂(ch10j_efronIndexMeasure n)

/-- ECON Result (10.27 empirical projection coefficient).
A real function of one coordinate of the Efron index draw integrates to its sample
average: `∫ g (ι i) = n⁻¹ ∑ⱼ g j`. -/
theorem ch10b2_integral_efron_coord_real {n : ℕ} (i : Fin n) (g : Fin n → ℝ) :
    ∫ ι, g (ι i) ∂(ch10j_efronIndexMeasure n) = (n : ℝ)⁻¹ * ∑ j, g j := by
  rw [ch10_integral_efron_coord i g, smul_eq_mul]

/-- ECON Result (10.27 empirical projection coefficient).
`E*[X* X*′] = n⁻¹ X′X`. -/
theorem ch10b2_bootGram_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    ch10b2_bootGram X i = (n : ℝ)⁻¹ • (Xᵀ * X) := by
  ext a b
  simp only [ch10b2_bootGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact ch10b2_integral_efron_coord_real i (fun j => X j a * X j b)

/-- ECON Result (10.27 empirical projection coefficient).
`E*[X* Y*] = n⁻¹ X′Y`. -/
theorem ch10b2_bootCross_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (i : Fin n) : ch10b2_bootCross X Y i = (n : ℝ)⁻¹ • (Xᵀ *ᵥ Y) := by
  ext a
  simp only [ch10b2_bootCross, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  exact ch10b2_integral_efron_coord_real i (fun j => X j a * Y j)

/-- ECON Result (10.27 empirical projection coefficient).
Pairs bootstrap with `X′X > 0`: the bootstrap projection coefficient
`(E*[X*X*′])⁻¹ E*[X*Y*]` equals the least squares coefficient `β̂`, the bootstrap error
`e* = Y* − X*′β̂` is the residual `ê_{I*}` of the drawn observation, and `E*[X* e*] = 0`. -/
theorem result_10_27_empirical_projection_coefficient {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) (hX : (Xᵀ * X).PosDef) (i : Fin n) :
    (ch10b2_bootGram X i)⁻¹ *ᵥ ch10b2_bootCross X Y i = Ch03.olsCoef X Y ∧
    (∀ ι : Fin n → Fin n,
      Y (ι i) - X (ι i) ⬝ᵥ Ch03.olsCoef X Y = Ch03.olsResid X Y (ι i)) ∧
    ∀ a : Fin k, ∫ ι, X (ι i) a * (Y (ι i) - X (ι i) ⬝ᵥ Ch03.olsCoef X Y)
      ∂(ch10j_efronIndexMeasure n) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hres : ∀ j, Y j - X j ⬝ᵥ Ch03.olsCoef X Y = Ch03.olsResid X Y j := by
    intro j
    simp [Ch03.olsResid, Ch03.olsFitted, Matrix.mulVec]
  refine ⟨?_, fun ι => hres (ι i), fun a => ?_⟩
  · rw [ch10b2_bootGram_eq, ch10b2_bootCross_eq]
    have hdet : IsUnit (Xᵀ * X).det := hX.isUnit.map Matrix.detMonoidHom
    have hinv : ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ = (n : ℝ) • (Xᵀ * X)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn, one_smul,
        Matrix.mul_nonsing_inv _ hdet]
    rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rfl
  · rw [ch10b2_integral_efron_coord_real i (fun j => X j a * (Y j - X j ⬝ᵥ Ch03.olsCoef X Y))]
    have h32 := congrFun (Ch03.theorem_3_2 hX Y) a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply,
      Pi.zero_apply] at h32
    simp only [dotProduct] at *
    rw [h32, mul_zero]

/-- ECON Result (10.29 wild bootstrap mean and variance).
Wild bootstrap outcome vector `Y_i* = X_i′β̂ + ê_i ξ_i*`, with the regressors and the least
squares residuals held at their sample values and multipliers `ξ : Fin n → ℝ`. -/
def ch10b2_wildY {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) (ξ : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => (X *ᵥ Ch03.olsCoef X Y) i + Ch03.olsResid X Y i * ξ i

/-- ECON Result (10.29 wild bootstrap mean and variance).
The wild bootstrap least squares estimator satisfies `β̂* − β̂ = (X′X)⁻¹ X′ (ê ⊙ ξ*)`. -/
theorem ch10b2_wild_olsCoef_sub {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (hX : (Xᵀ * X).PosDef) (ξ : Fin n → ℝ) :
    Ch03.olsCoef X (ch10b2_wildY X Y ξ) - Ch03.olsCoef X Y =
      ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ (fun i => Ch03.olsResid X Y i * ξ i) := by
  have hdet : IsUnit (Xᵀ * X).det := hX.isUnit.map Matrix.detMonoidHom
  set β := Ch03.olsCoef X Y
  have hY : ch10b2_wildY X Y ξ = X *ᵥ β + fun i => Ch03.olsResid X Y i * ξ i := rfl
  rw [hY]
  show (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + fun i => Ch03.olsResid X Y i * ξ i)) - β = _
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, add_sub_cancel_left,
    Matrix.mulVec_mulVec]

/-- ECON Result (10.29 wild bootstrap mean and variance).
The `HC0` matrix as a sandwich: `V̂^{HC0} = C diag(ê²) C′` with `C = (X′X)⁻¹X′`. -/
theorem ch10b2_hc0_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (a b : Fin k) :
    Ch04.ch04b_hc0 X Y a b = ∑ i, ((Xᵀ * X)⁻¹ * Xᵀ) a i * ((Xᵀ * X)⁻¹ * Xᵀ) b i *
      Ch03.olsResid X Y i ^ 2 := by
  set A := (Xᵀ * X)⁻¹
  set e := Ch03.olsResid X Y
  have hAsymm : Aᵀ = A := by
    simp only [A, Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM : (∑ i : Fin n, e i ^ 2 • Matrix.vecMulVec (X i) (X i)) =
      Xᵀ * Matrix.diagonal (fun i => e i ^ 2) * X := by
    ext m l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hC : Ch04.ch04b_hc0 X Y = (A * Xᵀ) * Matrix.diagonal (fun i => e i ^ 2) * (A * Xᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hAsymm]
    show A * (∑ i : Fin n, e i ^ 2 • Matrix.vecMulVec (X i) (X i)) * A = _
    rw [hM]
    simp only [Matrix.mul_assoc]
  rw [hC]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- ECON Result (10.29 wild bootstrap mean and variance).
Wild bootstrap moments. With `X′X > 0` and multipliers `ξ_i*` in `L²` under the bootstrap
law, pairwise independent, with `E ξ_i* = 0` and `E ξ_i*² = 1`:
`E*[ê_i ξ_i*] = 0`, `E*[(ê_i ξ_i*)²] = ê_i²`, `E*(β̂* − β̂) = 0` and
`E*[(β̂* − β̂)(β̂* − β̂)′] = V̂^{HC0}` (so `var*(β̂*) = V̂^{HC0}`). -/
theorem result_10_29_wild_bootstrap_mean_variance {n k : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) (hX : (Xᵀ * X).PosDef)
    (ξ : Fin n → Ωs → ℝ) (hξ : ∀ i, MemLp (ξ i) 2 Ps)
    (hindep : Pairwise fun i j => IndepFun (ξ i) (ξ j) Ps)
    (hmean : ∀ i, ∫ s, ξ i s ∂Ps = 0) (hvar : ∀ i, ∫ s, ξ i s ^ 2 ∂Ps = 1) :
    (∀ i, ∫ s, Ch03.olsResid X Y i * ξ i s ∂Ps = 0) ∧
    (∀ i, ∫ s, (Ch03.olsResid X Y i * ξ i s) ^ 2 ∂Ps = Ch03.olsResid X Y i ^ 2) ∧
    (∀ a, ∫ s, (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) a ∂Ps = 0) ∧
    ∀ a b, ∫ s, (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) a *
        (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) b ∂Ps =
      Ch04.ch04b_hc0 X Y a b := by
  set e := Ch03.olsResid X Y
  set C := (Xᵀ * X)⁻¹ * Xᵀ
  have hint : ∀ i, Integrable (ξ i) Ps := fun i => (hξ i).integrable one_le_two
  have hint2 : ∀ i j, Integrable (fun s => ξ i s * ξ j s) Ps := fun i j =>
    (hξ i).integrable_mul (hξ j)
  have hE : ∀ i j, ∫ s, ξ i s * ξ j s ∂Ps = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, ← hvar i, sq]
    · simp only [hij, ite_false]
      have h := (hindep hij).integral_mul_eq_mul_integral (hint i).aestronglyMeasurable
        (hint j).aestronglyMeasurable
      simp only [Pi.mul_apply] at h
      rw [h, hmean i, zero_mul]
  have hd : ∀ s a, (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) a =
      ∑ i, C a i * e i * ξ i s := by
    intro s a
    rw [ch10b2_wild_olsCoef_sub X Y hX]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun i => ?_, fun i => ?_, fun a => ?_, fun a b => ?_⟩
  · rw [integral_const_mul, hmean i, mul_zero]
  · simp only [mul_pow]
    rw [integral_const_mul, hvar i, mul_one]
  · simp only [hd]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hmean i, mul_zero]
  · simp only [hd]
    have hexp : ∀ s, (∑ i, C a i * e i * ξ i s) * (∑ j, C b j * e j * ξ j s) =
        ∑ i, ∑ j, (C a i * e i * (C b j * e j)) * (ξ i s * ξ j s) := by
      intro s
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint2 i j).const_mul _]
    simp only [fun i => integral_finsetSum _ fun j (_ : j ∈ Finset.univ) =>
      (hint2 i j).const_mul (C a i * e i * (C b j * e j)), integral_const_mul, hE, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [ch10b2_hc0_apply]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- ECON Result (10.29 wild bootstrap mean and variance).
The wild bootstrap moments with pairwise uncorrelated multipliers: independence is used only
through `E*[ξ_i* ξ_j*] = 0` for `i ≠ j`. With `X′X > 0`, `ξ_i* ∈ L²`, `E ξ_i* = 0`,
`E ξ_i*² = 1`: `E*[ê_i ξ_i*] = 0`, `E*[(ê_i ξ_i*)²] = ê_i²`, `E*(β̂* − β̂) = 0` and
`E*[(β̂* − β̂)(β̂* − β̂)′] = V̂^{HC0}`. -/
theorem result_10_29_wild_bootstrap_mean_variance_of_uncorrelated {n k : ℕ} {Ωs : Type*}
    [MeasurableSpace Ωs] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) (hX : (Xᵀ * X).PosDef)
    (ξ : Fin n → Ωs → ℝ) (hξ : ∀ i, MemLp (ξ i) 2 Ps)
    (hcorr : ∀ i j, i ≠ j → ∫ s, ξ i s * ξ j s ∂Ps = 0)
    (hmean : ∀ i, ∫ s, ξ i s ∂Ps = 0) (hvar : ∀ i, ∫ s, ξ i s ^ 2 ∂Ps = 1) :
    (∀ i, ∫ s, Ch03.olsResid X Y i * ξ i s ∂Ps = 0) ∧
    (∀ i, ∫ s, (Ch03.olsResid X Y i * ξ i s) ^ 2 ∂Ps = Ch03.olsResid X Y i ^ 2) ∧
    (∀ a, ∫ s, (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) a ∂Ps = 0) ∧
    ∀ a b, ∫ s, (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) a *
        (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) b ∂Ps =
      Ch04.ch04b_hc0 X Y a b := by
  set e := Ch03.olsResid X Y
  set C := (Xᵀ * X)⁻¹ * Xᵀ
  have hint : ∀ i, Integrable (ξ i) Ps := fun i => (hξ i).integrable one_le_two
  have hint2 : ∀ i j, Integrable (fun s => ξ i s * ξ j s) Ps := fun i j =>
    (hξ i).integrable_mul (hξ j)
  have hE : ∀ i j, ∫ s, ξ i s * ξ j s ∂Ps = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, ← hvar i, sq]
    · simp only [hij, ite_false]
      exact hcorr i j hij
  have hd : ∀ s a, (Ch03.olsCoef X (ch10b2_wildY X Y fun i => ξ i s) - Ch03.olsCoef X Y) a =
      ∑ i, C a i * e i * ξ i s := by
    intro s a
    rw [ch10b2_wild_olsCoef_sub X Y hX]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun i => ?_, fun i => ?_, fun a => ?_, fun a b => ?_⟩
  · rw [integral_const_mul, hmean i, mul_zero]
  · simp only [mul_pow]
    rw [integral_const_mul, hvar i, mul_one]
  · simp only [hd]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hmean i, mul_zero]
  · simp only [hd]
    have hexp : ∀ s, (∑ i, C a i * e i * ξ i s) * (∑ j, C b j * e j * ξ j s) =
        ∑ i, ∑ j, (C a i * e i * (C b j * e j)) * (ξ i s * ξ j s) := by
      intro s
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint2 i j).const_mul _]
    simp only [fun i => integral_finsetSum _ fun j (_ : j ∈ Finset.univ) =>
      (hint2 i j).const_mul (C a i * e i * (C b j * e j)), integral_const_mul, hE, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [ch10b2_hc0_apply]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- ECON Result (10.29 wild bootstrap moment matching).
Mammen's two-point multiplier law: mass `(√5 − 1)/(2√5)` at `(1 + √5)/2` and mass
`(√5 + 1)/(2√5)` at `(1 − √5)/2`. -/
def ch10b2_mammen : Measure ℝ :=
  ENNReal.ofReal ((Real.sqrt 5 - 1) / (2 * Real.sqrt 5)) • Measure.dirac ((1 + Real.sqrt 5) / 2) +
    ENNReal.ofReal ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5)) • Measure.dirac ((1 - Real.sqrt 5) / 2)

/-- ECON Result (10.29 wild bootstrap moment matching).
Rademacher multiplier law: mass `1/2` at `1` and mass `1/2` at `−1`. -/
def ch10b2_rademacher : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 1 + ENNReal.ofReal (1 / 2) • Measure.dirac (-1)

/-- ECON Result (10.29 wild bootstrap moment matching).
Integral against a two-point law with nonnegative weights. -/
theorem ch10b2_integral_twoPoint {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b) =
      p * f a + q * f b := by
  have hfa : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  have hfb : Integrable f (Measure.dirac b) := integrable_dirac (by simp)
  rw [integral_add_measure (hfa.smul_measure ENNReal.ofReal_ne_top)
    (hfb.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
    smul_eq_mul, smul_eq_mul]

/-- ECON Result (10.29 wild bootstrap moment matching).
Total mass of a two-point law with nonnegative weights. -/
theorem ch10b2_measure_twoPoint_univ {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b) univ =
      ENNReal.ofReal (p + q) := by
  simp [ENNReal.ofReal_add hp hq]

/-- ECON Result (10.29 wild bootstrap moment matching).
Moment matching of the wild bootstrap: `E*[(ê_i ξ)^r] = ê_i^r E[ξ^r]` for every multiplier law
and every `r`. Mammen's law is a probability law with `E ξ = 0`, `E ξ² = E ξ³ = 1`, `E ξ⁴ = 2`.
The Rademacher law is a probability law with `E ξ = 0`, `E ξ² = 1`, `E ξ³ = 0`, `E ξ⁴ = 1`. -/
theorem result_10_29_wild_bootstrap_moment_matching :
    (∀ {Ωs : Type} [MeasurableSpace Ωs] (Ps : Measure Ωs) (ξ : Ωs → ℝ) (ehat : ℝ) (r : ℕ),
      ∫ s, (ehat * ξ s) ^ r ∂Ps = ehat ^ r * ∫ s, ξ s ^ r ∂Ps) ∧
    (IsProbabilityMeasure ch10b2_mammen ∧ ∫ x, x ∂ch10b2_mammen = 0 ∧
      ∫ x, x ^ 2 ∂ch10b2_mammen = 1 ∧ ∫ x, x ^ 3 ∂ch10b2_mammen = 1 ∧
      ∫ x, x ^ 4 ∂ch10b2_mammen = 2) ∧
    (IsProbabilityMeasure ch10b2_rademacher ∧ ∫ x, x ∂ch10b2_rademacher = 0 ∧
      ∫ x, x ^ 2 ∂ch10b2_rademacher = 1 ∧ ∫ x, x ^ 3 ∂ch10b2_rademacher = 0 ∧
      ∫ x, x ^ 4 ∂ch10b2_rademacher = 1) := by
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  have hp : 0 ≤ (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) := by positivity
  have hq : 0 ≤ (Real.sqrt 5 + 1) / (2 * Real.sqrt 5) := by positivity
  refine ⟨fun Ps ξ ehat r => ?_, ⟨⟨?_⟩, ?_, ?_, ?_, ?_⟩, ⟨⟨?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · simp only [mul_pow]
    exact integral_const_mul _ _
  · rw [ch10b2_mammen, ch10b2_measure_twoPoint_univ hp hq]
    rw [show (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) + (Real.sqrt 5 + 1) / (2 * Real.sqrt 5) = 1 by
      field_simp; ring]
    simp
  all_goals first
    | (rw [ch10b2_rademacher, ch10b2_measure_twoPoint_univ (by norm_num) (by norm_num)]
       norm_num)
    | (rw [ch10b2_rademacher, ch10b2_integral_twoPoint (by norm_num) (by norm_num)]
       norm_num)
    | (rw [ch10b2_mammen, ch10b2_integral_twoPoint hp hq]
       have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs2]
       have hs4 : Real.sqrt 5 ^ 4 = 25 := by nlinarith
       have hs5 : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by rw [pow_succ, hs4]
       field_simp
       first | ring1 | (ring_nf; linarith [hs2, hs3, hs4, hs5]))

end Regression

/-- ECON Theorem 10.17.
Bracketing of a generalized quantile: if `F(x_l) < u ≤ F(x_u)` then
`x_l ≤ F⁻¹(u) ≤ x_u`. -/
theorem ch10b2_cdfQuantile_bracket (ν : Measure ℝ) {u xl xu : ℝ}
    (hl : cdf ν xl < u) (hu : u ≤ cdf ν xu) :
    xl ≤ cdfQuantile ν u ∧ cdfQuantile ν u ≤ xu := by
  have hlb : xl ∈ lowerBounds {x : ℝ | u ≤ cdf ν x} := by
    intro y hy
    by_contra h
    push Not at h
    exact absurd (lt_of_le_of_lt ((cdf ν).mono h.le) hl) (not_lt.mpr hy)
  have hmem : xu ∈ {x : ℝ | u ≤ cdf ν x} := hu
  exact ⟨le_csInf ⟨xu, hmem⟩ hlb, csInf_le ⟨xl, hlb⟩ hmem⟩

/-- ECON Theorem 10.17.
First-order expansion of a differentiable function along `c + a_n s_n` with `a_n → 0` and
`s_n` convergent, with remainder `δ |a_n|` eventually. -/
theorem ch10b2_hasDerivAt_seq {F : ℝ → ℝ} {f c : ℝ} (hF : HasDerivAt F f c)
    {a s : ℕ → ℝ} {s₀ : ℝ} (ha : Tendsto a atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 s₀))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, |F (c + a n * s n) - F c - f * (a n * s n)| ≤ δ * |a n| := by
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hF)
  have hh : Tendsto (fun n => a n * s n) atTop (𝓝 0) := by
    simpa using ha.mul hs
  have hlo' := hlo.comp_tendsto hh
  have hK : 0 < |s₀| + 1 := by positivity
  have hb := hlo'.bound (div_pos hδ hK)
  have hsb : ∀ᶠ n in atTop, |s n| ≤ |s₀| + 1 := by
    have : ∀ᶠ n in atTop, dist (s n) s₀ < 1 := (Metric.tendsto_nhds.mp hs) 1 one_pos
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (s n) s₀
    linarith
  filter_upwards [hb, hsb] with n hn hsn
  simp only [Function.comp_apply, Real.norm_eq_abs, smul_eq_mul] at hn
  calc |F (c + a n * s n) - F c - f * (a n * s n)|
      = |F (c + a n * s n) - F c - a n * s n * f| := by ring_nf
    _ ≤ δ / (|s₀| + 1) * |a n * s n| := hn
    _ = δ / (|s₀| + 1) * |s n| * |a n| := by rw [abs_mul]; ring
    _ ≤ δ / (|s₀| + 1) * (|s₀| + 1) * |a n| := by
        gcongr
    _ = δ * |a n| := by field_simp

/-- ECON Theorem 10.17.
Pointwise Cornish-Fisher bracketing step: an expansion
`F + a H` of a distribution function at the two points `c + a(t ± ε)` locates its quantile at level
`u` within `a ε` of `c + a t`, `t = (w − H(c))/f`. -/
theorem ch10b2_cf_pointwise (ν : Measure ℝ) {F H : ℝ → ℝ}
    {u c a f w Hc β ε η δ : ℝ} (ha : 0 < a) (hf : 0 < f) (hsmall : η + 3 * δ < f * ε)
    (hexpp : |cdf ν (c + a * ((w - Hc) / f + ε)) - F (c + a * ((w - Hc) / f + ε)) -
      a * H (c + a * ((w - Hc) / f + ε))| ≤ η * a)
    (hexpm : |cdf ν (c + a * ((w - Hc) / f - ε)) - F (c + a * ((w - Hc) / f - ε)) -
      a * H (c + a * ((w - Hc) / f - ε))| ≤ η * a)
    (hFp : |F (c + a * ((w - Hc) / f + ε)) - β - f * (a * ((w - Hc) / f + ε))| ≤ δ * a)
    (hFm : |F (c + a * ((w - Hc) / f - ε)) - β - f * (a * ((w - Hc) / f - ε))| ≤ δ * a)
    (hHp : |H (c + a * ((w - Hc) / f + ε)) - Hc| ≤ δ)
    (hHm : |H (c + a * ((w - Hc) / f - ε)) - Hc| ≤ δ)
    (hu : |u - β - a * w| ≤ δ * a) :
    |(cdfQuantile ν u - c) / a - (w - Hc) / f| ≤ ε := by
  set t := (w - Hc) / f with ht
  have hft : f * t = w - Hc := by rw [ht]; field_simp
  set xp := c + a * (t + ε)
  set xm := c + a * (t - ε)
  have e1 : f * (a * (t + ε)) = a * w - a * Hc + a * (f * ε) := by
    have : f * (a * (t + ε)) = a * (f * t) + a * (f * ε) := by ring
    rw [this, hft]; ring
  have e2 : f * (a * (t - ε)) = a * w - a * Hc - a * (f * ε) := by
    have : f * (a * (t - ε)) = a * (f * t) - a * (f * ε) := by ring
    rw [this, hft]; ring
  have hHp' := mul_le_mul_of_nonneg_left (abs_le.mp hHp).1 ha.le
  have hHm' := mul_le_mul_of_nonneg_left (abs_le.mp hHm).2 ha.le
  have hsm : a * (η + 3 * δ) < a * (f * ε) := mul_lt_mul_of_pos_left hsmall ha
  have hlow : cdf ν xm < u := by
    have h1 := (abs_le.mp hexpm).2
    have h2 := (abs_le.mp hFm).2
    have h3 := (abs_le.mp hu).1
    rw [e2] at h2
    nlinarith
  have hupp : u ≤ cdf ν xp := by
    have h1 := (abs_le.mp hexpp).1
    have h2 := (abs_le.mp hFp).1
    have h3 := (abs_le.mp hu).2
    rw [e1] at h2
    nlinarith
  obtain ⟨hq1, hq2⟩ := ch10b2_cdfQuantile_bracket ν hlow hupp
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ ha]
    simp only [xm] at hq1
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ ha]
    simp only [xp] at hq2
    nlinarith

/-- ECON Theorem 10.17.
Cornish-Fisher inversion: if `cdf ν_n = F + a_n H + o(a_n)` uniformly near `c`, `F` is
differentiable at `c` with `F′(c) = f > 0`, `F(c) = β`, `H` is continuous at `c` and
`(u_n − β)/a_n → w`, then `(ν_n⁻¹(u_n) − c)/a_n → (w − H(c))/f`. -/
theorem ch10b2_cornishFisher {ν : ℕ → Measure ℝ} {F H : ℝ → ℝ} {U : Set ℝ}
    {a u : ℕ → ℝ} {c β f w : ℝ}
    (hU : U ∈ 𝓝 c) (hf : 0 < f) (hF : HasDerivAt F f c) (hFc : F c = β)
    (hH : ContinuousAt H c) (ha0 : Tendsto a atTop (𝓝 0)) (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → ∀ᶠ n in atTop, ∀ x ∈ U, |cdf (ν n) x - F x - a n * H x| ≤ η * a n)
    (hu : Tendsto (fun n => (u n - β) / a n) atTop (𝓝 w)) :
    Tendsto (fun n => (cdfQuantile (ν n) (u n) - c) / a n) atTop (𝓝 ((w - H c) / f)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  set ε := e / 2 with hε
  have hεpos : 0 < ε := by positivity
  set δ := f * ε / 8 with hδ
  have hδpos : 0 < δ := by positivity
  set t := (w - H c) / f
  have hsmall : δ + 3 * δ < f * ε := by rw [hδ]; nlinarith
  have hxlim : ∀ r : ℝ, Tendsto (fun n => c + a n * r) atTop (𝓝 c) := by
    intro r
    simpa using tendsto_const_nhds.add (ha0.mul_const r)
  have hU' : ∀ r : ℝ, ∀ᶠ n in atTop, c + a n * r ∈ U := fun r => (hxlim r).eventually hU
  have hHev : ∀ r : ℝ, ∀ᶠ n in atTop, |H (c + a n * r) - H c| ≤ δ := by
    intro r
    have := (Metric.tendsto_nhds.mp (hH.tendsto.comp (hxlim r))) δ hδpos
    filter_upwards [this] with n hn
    exact (Real.dist_eq _ _ ▸ hn).le
  have hFev : ∀ r : ℝ, ∀ᶠ n in atTop,
      |F (c + a n * r) - β - f * (a n * r)| ≤ δ * |a n| := by
    intro r
    have := ch10b2_hasDerivAt_seq hF ha0 (tendsto_const_nhds (x := r)) hδpos
    simpa only [hFc] using this
  have huev : ∀ᶠ n in atTop, |(u n - β) / a n - w| < δ := by
    have := (Metric.tendsto_nhds.mp hu) δ hδpos
    filter_upwards [this] with n hn
    rwa [Real.dist_eq] at hn
  filter_upwards [hexp δ hδpos, hapos, hU' (t + ε), hU' (t - ε), hHev (t + ε), hHev (t - ε),
    hFev (t + ε), hFev (t - ε), huev] with n hexpn hapn hUp hUm hHp hHm hFp hFm hun
  rw [abs_of_pos hapn] at hFp hFm
  have hu' : |u n - β - a n * w| ≤ δ * a n := by
    have h1 : u n - β - a n * w = a n * ((u n - β) / a n - w) := by
      field_simp
    rw [h1, abs_mul, abs_of_pos hapn, mul_comm]
    exact mul_le_mul_of_nonneg_right hun.le hapn.le
  have key := ch10b2_cf_pointwise (ν n) (F := F) (H := H) (u := u n) (c := c) (a := a n)
    (f := f) (w := w) (Hc := H c) (β := β) (ε := ε) (η := δ) (δ := δ) hapn hf hsmall
    (hexpn _ hUp) (hexpn _ hUm) hFp hFm hHp hHm hu'
  rw [Real.dist_eq]
  calc |(cdfQuantile (ν n) (u n) - c) / a n - t| ≤ ε := key
    _ < e := by rw [hε]; linarith

/-- ECON Theorem 10.17.
An expansion `G_n = F + a_n H + o(a_n)` evaluated at `m_n + s a_n` with `(m_n − c)/a_n → t`. -/
theorem ch10b2_expansion_shift {G : ℕ → ℝ → ℝ} {F H : ℝ → ℝ} {U : Set ℝ}
    {a m : ℕ → ℝ} {c β f t : ℝ}
    (hU : U ∈ 𝓝 c) (hF : HasDerivAt F f c) (hFc : F c = β) (hH : ContinuousAt H c)
    (ha0 : Tendsto a atTop (𝓝 0)) (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → ∀ᶠ n in atTop, ∀ x ∈ U, |G n x - F x - a n * H x| ≤ η * a n)
    (hm : Tendsto (fun n => (m n - c) / a n) atTop (𝓝 t)) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, |G n (m n + s * a n) - β - a n * (f * (t + s) + H c)| ≤ δ * a n := by
  set sn : ℕ → ℝ := fun n => (m n - c) / a n + s
  have hsn : Tendsto sn atTop (𝓝 (t + s)) := hm.add_const s
  have hx : Tendsto (fun n => c + a n * sn n) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (ha0.mul hsn)
  have hxeq : ∀ᶠ n in atTop, c + a n * sn n = m n + s * a n := by
    filter_upwards [hapos] with n hn
    simp only [sn]
    field_simp
    ring
  have hK : 0 < 4 * (|f| + 1) := by positivity
  have hsnb : ∀ᶠ n in atTop, |sn n - (t + s)| ≤ δ / (4 * (|f| + 1)) := by
    have := (Metric.tendsto_nhds.mp hsn) _ (div_pos hδ hK)
    filter_upwards [this] with n hn
    exact (Real.dist_eq _ _ ▸ hn).le
  have hHx : ∀ᶠ n in atTop, |H (c + a n * sn n) - H c| ≤ δ / 4 := by
    have := (Metric.tendsto_nhds.mp (hH.tendsto.comp hx)) (δ / 4) (by positivity)
    filter_upwards [this] with n hn
    exact (Real.dist_eq _ _ ▸ hn).le
  filter_upwards [hexp (δ / 4) (by positivity), hapos, hx.eventually hU,
    ch10b2_hasDerivAt_seq hF ha0 hsn (δ := δ / 4) (by positivity), hsnb, hHx, hxeq]
    with n hexpn hapn hUn hFn hsnn hHn hxn
  rw [← hxn]
  have h1 := hexpn _ hUn
  rw [abs_of_pos hapn, hFc] at hFn
  set k := f * (sn n - (t + s))
  have hk : |k| ≤ δ / 4 := by
    simp only [k, abs_mul]
    calc |f| * |sn n - (t + s)| ≤ |f| * (δ / (4 * (|f| + 1))) := by gcongr
      _ ≤ δ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ hK (by norm_num)]
        nlinarith [abs_nonneg f]
  have hak := mul_le_mul_of_nonneg_left (abs_le.mp hk).2 hapn.le
  have hak' := mul_le_mul_of_nonneg_left (abs_le.mp hk).1 hapn.le
  have hH1 := mul_le_mul_of_nonneg_left (abs_le.mp hHn).2 hapn.le
  have hH2 := mul_le_mul_of_nonneg_left (abs_le.mp hHn).1 hapn.le
  have eq1 : f * (a n * sn n) = a n * (f * (t + s)) + a n * k := by simp only [k]; ring
  rw [abs_le] at h1 hFn ⊢
  constructor <;> nlinarith [h1.1, h1.2, hFn.1, hFn.2]

/-- ECON Theorem 10.17.
Transfer lemma (PSE 9.13 with a tail bound): if `S_n` has distribution function
`F + a_n H + o(a_n)` near `c`, the centering `m_n` satisfies `(m_n − c)/a_n → t`, and the random
threshold `d_n` satisfies `P(|d_n − m_n| > ε a_n) = o(a_n)` for every `ε > 0`, then every event
`A_n` between `{d_n < S_n}` and `{d_n ≤ S_n}` has `P(A_n) = 1 − β − a_n (f t + H(c)) + o(a_n)`. -/
theorem ch10b2_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S d : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) {a m : ℕ → ℝ} {F H : ℝ → ℝ} {U : Set ℝ}
    {c β f t : ℝ} (hU : U ∈ 𝓝 c) (hf : 0 < f) (hF : HasDerivAt F f c) (hFc : F c = β)
    (hH : ContinuousAt H c) (ha0 : Tendsto a atTop (𝓝 0)) (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → ∀ᶠ n in atTop, ∀ x ∈ U,
      |P.real {ω | S n ω ≤ x} - F x - a n * H x| ≤ η * a n)
    (hm : Tendsto (fun n => (m n - c) / a n) atTop (𝓝 t))
    (htail : ∀ ε, 0 < ε → (fun n => P.real {ω | ε * a n < |d n ω - m n|}) =o[atTop] a)
    {A : ℕ → Set Ω} (hA1 : ∀ n ω, d n ω < S n ω → ω ∈ A n)
    (hA2 : ∀ n ω, ω ∈ A n → d n ω ≤ S n ω) :
    Tendsto (fun n => (P.real (A n) - (1 - β)) / a n) atTop (𝓝 (-(f * t + H c))) := by
  rw [Metric.tendsto_nhds]
  intro e he
  set ε := e / (8 * f) with hε
  have hεpos : 0 < ε := by positivity
  have hfε : f * ε = e / 8 := by rw [hε]; field_simp
  set δ := e / 8 with hδ
  have hδpos : 0 < δ := by positivity
  have hshift := ch10b2_expansion_shift (G := fun n x => P.real {ω | S n ω ≤ x}) hU hF hFc hH
    ha0 hapos hexp hm
  filter_upwards [hshift (-(2 * ε)) hδpos, hshift ε hδpos, (htail ε hεpos).bound hδpos, hapos]
    with n hlo hhi hbad hapn
  simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, abs_of_pos hapn] at hbad
  set B := {ω | ε * a n < |d n ω - m n|}
  have hεa : 0 < ε * a n := mul_pos hεpos hapn
  -- upper bound
  have hsub1 : A n ⊆ {ω | S n ω ≤ m n + -(2 * ε) * a n}ᶜ ∪ B := by
    intro ω hω
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · left
      simp only [B, mem_ofPred_eq, not_lt] at hb
      have h1 := hA2 n ω hω
      have h2 := (abs_le.mp hb).1
      simp only [mem_compl_iff, mem_ofPred_eq, not_le]
      linarith
  have hsub2 : {ω | S n ω ≤ m n + ε * a n}ᶜ ⊆ A n ∪ B := by
    intro ω hω
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · left
      simp only [B, mem_ofPred_eq, not_lt] at hb
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω
      have h2 := (abs_le.mp hb).2
      exact hA1 n ω (by linarith)
  have hP1 := (measureReal_mono (μ := P) hsub1).trans (measureReal_union_le _ _)
  have hP2 := (measureReal_mono (μ := P) hsub2).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (measurableSet_le (hS n) measurable_const)] at hP1 hP2
  rw [abs_le] at hlo hhi
  rw [Real.dist_eq, abs_lt]
  have hq : (P.real (A n) - (1 - β)) / a n = (P.real (A n) - (1 - β)) * (a n)⁻¹ := div_eq_mul_inv _ _
  have hinvpos : 0 < (a n)⁻¹ := inv_pos.mpr hapn
  have hupper : P.real (A n) - (1 - β) ≤ a n * (-(f * t + H c)) + a n * (e / 4 + e / 4) := by
    have : a n * (f * (t + -(2 * ε)) + H c) = a n * (f * t + H c) - a n * (2 * (f * ε)) := by
      ring
    rw [hfε] at this
    nlinarith
  have hlower : a n * (-(f * t + H c)) - a n * (e / 8 + e / 4) ≤ P.real (A n) - (1 - β) := by
    have : a n * (f * (t + ε) + H c) = a n * (f * t + H c) + a n * (f * ε) := by ring
    rw [hfε] at this
    nlinarith
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hapn]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hapn]
    nlinarith

/-- ECON Theorem 10.17.
Distribution function of an image law: `F_{P∘Z⁻¹}(x) = P(Z ≤ x)`. -/
theorem ch10b2_cdf_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) (x : ℝ) :
    cdf (P.map Z) x = P.real {ω | Z ω ≤ x} := by
  rw [cdf_eq_real, Measure.real, Measure.map_apply hZ measurableSet_Iic]
  rfl

/-- ECON Theorem 10.17.
Cornish-Fisher inversion for the exact quantile of a statistic with an expansion. -/
theorem ch10b2_exact_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) {a : ℕ → ℝ}
    {F H : ℝ → ℝ} {U : Set ℝ} {c β f : ℝ} (hU : U ∈ 𝓝 c) (hf : 0 < f) (hF : HasDerivAt F f c)
    (hFc : F c = β) (hH : ContinuousAt H c) (ha0 : Tendsto a atTop (𝓝 0))
    (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → ∀ᶠ n in atTop, ∀ x ∈ U,
      |P.real {ω | S n ω ≤ x} - F x - a n * H x| ≤ η * a n) :
    Tendsto (fun n => (cdfQuantile (P.map (S n)) β - c) / a n) atTop (𝓝 (-H c / f)) := by
  have h := ch10b2_cornishFisher (ν := fun n => P.map (S n)) (u := fun _ => β) (w := 0) hU hf hF
    hFc hH ha0 hapos (by simpa only [ch10b2_cdf_map P (hS _)] using hexp)
    (by simp)
  simpa [zero_sub, neg_div] using h

/-- ECON Theorem 10.17.
Left limits: a uniform bound `|P(Z ≤ x) − E(x)| ≤ r` for `x < y`, with `E` continuous at
`y`, gives `|P(Z < y) − E(y)| ≤ r`. -/
theorem ch10b2_measureReal_lt_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {Z : α → ℝ} {E : ℝ → ℝ} {y r : ℝ} (hE : ContinuousAt E y)
    (hb : ∀ x, x < y → |μ.real {ω | Z ω ≤ x} - E x| ≤ r) :
    |μ.real {ω | Z ω < y} - E y| ≤ r := by
  set s : ℕ → Set α := fun k => {ω | Z ω ≤ y - 1 / ((k : ℝ) + 1)}
  have hmono : Monotone s := by
    intro k l hkl ω hω
    simp only [s, mem_ofPred_eq] at hω ⊢
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hU : ⋃ k, s k = {ω | Z ω < y} := by
    ext ω
    simp only [s, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨k, by linarith⟩
  have h1 : Tendsto (fun k => μ.real (s k)) atTop (𝓝 (μ.real {ω | Z ω < y})) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hx : Tendsto (fun k : ℕ => y - 1 / ((k : ℝ) + 1)) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h3 := (h1.sub (hE.tendsto.comp hx)).abs
  refine le_of_tendsto' h3 fun k => hb _ ?_
  have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- ECON Theorem 10.17.
The standard normal distribution function is continuous. -/
theorem ch10b2_continuous_stdNormalCDF : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x => (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF x).continuousAt

/-- ECON Theorem 10.17.
Parity cancellation: if `P(Z ≤ x) = Φ(x) + b p₁(x)φ(x) + a p₂(x)φ(x)` up to `r`
uniformly, with `p₁` even and `p₂` odd, then for `x ≥ 0`,
`P(|Z| ≤ x) = 2Φ(x) − 1 + 2 a p₂(x)φ(x)` up to `2r`. -/
theorem ch10b2_abs_edgeworth {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ : Measurable Z) {p1 p2 : Polynomial ℝ}
    (hp1 : ∀ x, p1.eval (-x) = p1.eval x) (hp2 : ∀ x, p2.eval (-x) = -p2.eval x) {b a r : ℝ}
    (hb : ∀ x, |μ.real {ω | Z ω ≤ x} - (cdf (gaussianReal 0 1) x +
      b * p1.eval x * gaussianPDFReal 0 1 x + a * p2.eval x * gaussianPDFReal 0 1 x)| ≤ r)
    {x : ℝ} (hx : 0 ≤ x) :
    |μ.real {ω | |Z ω| ≤ x} - (2 * cdf (gaussianReal 0 1) x - 1) -
      a * (2 * p2.eval x * gaussianPDFReal 0 1 x)| ≤ 2 * r := by
  set E : ℝ → ℝ := fun y => cdf (gaussianReal 0 1) y +
      b * p1.eval y * gaussianPDFReal 0 1 y + a * p2.eval y * gaussianPDFReal 0 1 y
  have hEc : Continuous E := by
    have hφ : Continuous (gaussianPDFReal 0 1) := continuous_iff_continuousAt.mpr fun x =>
      (Hansen_PSE.Ch05.hasDerivAt_stdNormalPDF' x).continuousAt
    simp only [E]
    exact (ch10b2_continuous_stdNormalCDF.add
      ((continuous_const.mul p1.continuous).mul hφ)).add ((continuous_const.mul p2.continuous).mul hφ)
  have hlt := ch10b2_measureReal_lt_bound μ (Z := Z) (y := -x) hEc.continuousAt
    (fun y _ => hb y)
  have hset : {ω | |Z ω| ≤ x} = {ω | Z ω ≤ x} \ {ω | Z ω < -x} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_lt, abs_le]
    tauto
  have hsub : {ω | Z ω < -x} ⊆ {ω | Z ω ≤ x} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    linarith
  rw [hset, measureReal_sdiff hsub (measurableSet_lt hZ measurable_const)]
  have hsym := Hansen_PSE.Ch05.result_5_2_standard_normal_symmetry x
  have hEneg : E (-x) = 1 - cdf (gaussianReal 0 1) x + b * p1.eval x * gaussianPDFReal 0 1 x -
      a * p2.eval x * gaussianPDFReal 0 1 x := by
    simp only [E, hp1, hp2, hsym.1]
    rw [show cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x by linarith [hsym.2]]
    ring
  have h1 := hb x
  rw [abs_le] at h1 hlt ⊢
  rw [hEneg] at hlt
  constructor <;> linarith [h1.1, h1.2, hlt.1, hlt.2]

/-- ECON Theorem 10.17.
A convergent deterministic sequence converges in probability. -/
theorem ch10b2_tendstoInMeasure_const_seq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {x : ℕ → ℝ} {z : ℝ} (hx : Tendsto x atTop (𝓝 z)) :
    TendstoInMeasure P (fun n (_ : Ω) => x n) atTop (fun _ => z) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn
  have : {ω : Ω | ε ≤ dist (x n) z} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hn
  rw [this, measure_empty]

/-- ECON Theorem 10.17.
Random polynomials of bounded degree with coefficients converging in probability, evaluated
along a convergent sequence, converge in probability. -/
theorem ch10b2_poly_eval_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ps : ℕ → Ω → Polynomial ℝ} {p : Polynomial ℝ} {D : ℕ}
    (hdeg : ∀ n ω, (ps n ω).natDegree ≤ D) (hpdeg : p.natDegree ≤ D)
    (hcoef : ∀ k, TendstoInMeasure P (fun n ω => (ps n ω).coeff k) atTop (fun _ => p.coeff k))
    {x : ℕ → ℝ} {z : ℝ} (hx : Tendsto x atTop (𝓝 z)) :
    TendstoInMeasure P (fun n ω => (ps n ω).eval (x n)) atTop (fun _ => p.eval z) := by
  have hsum : ∀ N : ℕ, TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range N, (ps n ω).coeff i * x n ^ i) atTop
      (fun _ => ∑ i ∈ Finset.range N, p.coeff i * z ^ i) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ch10b2_tendstoInMeasure_const_seq P tendsto_const_nhds
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ch10c_tendstoInMeasure_add ih (ch10c_tendstoInMeasure_mul (hcoef N)
        (ch10b2_tendstoInMeasure_const_seq P (hx.pow N)))
  have h := hsum (D + 1)
  have e1 : ∀ n ω, (ps n ω).eval (x n) =
      ∑ i ∈ Finset.range (D + 1), (ps n ω).coeff i * x n ^ i := fun n ω =>
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg n ω)) _
  have e2 : p.eval z = ∑ i ∈ Finset.range (D + 1), p.coeff i * z ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpdeg) _
  simp only [e1, e2]
  exact h

/-- ECON Theorem 10.17.
Cornish-Fisher inversion in probability for the bootstrap: if the bootstrap distribution
function is `F + a_n Ĥ_n + o(a_n)` near `c` off events of probability tending to zero and `Ĥ_n`
converges in probability to `H(c)` along sequences tending to `c`, then the bootstrap quantile at
level `β = F(c)` satisfies `(q̂_n − c)/a_n →p −H(c)/f`. -/
theorem ch10b2_cornishFisher_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ν : ℕ → Ω → Measure ℝ} {F : ℝ → ℝ} {Hs : ℕ → Ω → ℝ → ℝ} {U : Set ℝ}
    {a : ℕ → ℝ} {c β f Hc : ℝ}
    (hU : U ∈ 𝓝 c) (hf : 0 < f) (hF : HasDerivAt F f c) (hFc : F c = β)
    (ha0 : Tendsto a atTop (𝓝 0)) (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → Tendsto (fun n => P.real {ω | ¬ ∀ x ∈ U,
      |cdf (ν n ω) x - F x - a n * Hs n ω x| ≤ η * a n}) atTop (𝓝 0))
    (hH : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 c) →
      TendstoInMeasure P (fun n ω => Hs n ω (x n)) atTop (fun _ => Hc)) :
    TendstoInMeasure P (fun n ω => (cdfQuantile (ν n ω) β - c) / a n) atTop
      (fun _ => -Hc / f) := by
  rw [tendstoInMeasure_iff_dist]
  intro e he
  set ε := e / 2 with hε
  have hεpos : 0 < ε := by positivity
  set δ := f * ε / 8 with hδ
  have hδpos : 0 < δ := by positivity
  have hsmall : δ + 3 * δ < f * ε := by rw [hδ]; nlinarith
  set t := ((0 : ℝ) - Hc) / f with ht
  have htt : -Hc / f = t := by rw [ht, zero_sub]
  have hxlim : ∀ r : ℝ, Tendsto (fun n => c + a n * r) atTop (𝓝 c) := by
    intro r
    simpa using tendsto_const_nhds.add (ha0.mul_const r)
  have hFev : ∀ r : ℝ, ∀ᶠ n in atTop,
      |F (c + a n * r) - β - f * (a n * r)| ≤ δ * |a n| := by
    intro r
    have := ch10b2_hasDerivAt_seq hF ha0 (tendsto_const_nhds (x := r)) hδpos
    simpa only [hFc] using this
  set B1 : ℕ → Set Ω := fun n => {ω | ¬ ∀ x ∈ U, |cdf (ν n ω) x - F x - a n * Hs n ω x| ≤ δ * a n}
  set B2 : ℕ → Set Ω := fun n => {ω | δ ≤ dist (Hs n ω (c + a n * (t + ε))) Hc}
  set B3 : ℕ → Set Ω := fun n => {ω | δ ≤ dist (Hs n ω (c + a n * (t - ε))) Hc}
  have hB1 : Tendsto (fun n => P (B1 n)) atTop (𝓝 0) := by
    have := hexp δ hδpos
    rw [show (0 : ℝ) = (0 : ℝ≥0∞).toReal from rfl] at this
    exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).mp this
  have hB2 : Tendsto (fun n => P (B2 n)) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_dist.mp (hH _ (hxlim (t + ε)))) δ hδpos
  have hB3 : Tendsto (fun n => P (B3 n)) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_dist.mp (hH _ (hxlim (t - ε)))) δ hδpos
  have hsum : Tendsto (fun n => P (B1 n) + P (B2 n) + P (B3 n)) atTop (𝓝 0) := by
    simpa using (hB1.add hB2).add hB3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hapos, (hxlim (t + ε)).eventually hU, (hxlim (t - ε)).eventually hU,
    hFev (t + ε), hFev (t - ε)] with n hapn hUp hUm hFp hFm
  rw [abs_of_pos hapn] at hFp hFm
  refine (measure_mono fun ω hω => ?_).trans
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  simp only [mem_ofPred_eq] at hω
  by_contra hnot
  simp only [mem_union, not_or, B1, B2, B3, mem_ofPred_eq, not_not, not_le] at hnot
  obtain ⟨⟨hgood, hHp⟩, hHm⟩ := hnot
  have hu' : |β - β - a n * 0| ≤ δ * a n := by
    simp only [sub_self, mul_zero, abs_zero]; positivity
  have key := ch10b2_cf_pointwise (ν n ω) (F := F) (H := Hs n ω) (u := β) (c := c) (a := a n)
    (f := f) (w := 0) (Hc := Hc) (β := β) (ε := ε) (η := δ) (δ := δ) hapn hf hsmall
    (hgood _ hUp) (hgood _ hUm) hFp hFm (Real.dist_eq _ _ ▸ hHp.le) (Real.dist_eq _ _ ▸ hHm.le) hu'
  rw [htt, Real.dist_eq] at hω
  linarith

/-- ECON Theorem 10.17.
The `β` quantile of `|Z|` under `μ`. -/
def ch10b2_absQuantile {α : Type*} [MeasurableSpace α] (μ : Measure α) (Z : α → ℝ) (β : ℝ) : ℝ :=
  cdfQuantile (μ.map fun ω => |Z ω|) β

/-- ECON Theorem 10.17.
`n⁻¹ → 0`. -/
theorem ch10b2_inv_natCast_tendsto : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- ECON Theorem 10.17.
`n⁻¹ > 0` eventually. -/
theorem ch10b2_inv_natCast_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ)⁻¹ := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact inv_pos.mpr (Nat.cast_pos.mpr hn)

/-- ECON Theorem 10.17.
`x / n⁻¹ = n x`. -/
theorem ch10b2_div_inv_natCast (x : ℝ) (n : ℕ) : x / (n : ℝ)⁻¹ = (n : ℝ) * x := by
  rw [div_inv_eq_mul, mul_comm]


/-- ECON Theorem 10.17.
The standard normal quantile is positive above level `1/2`. -/
theorem ch10b2_normalQuantile_pos {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) :
    0 < Hansen_PSE.Ch09.normalQuantile p := by
  have h := Hansen_PSE.Ch09.cdf_normalQuantile (by linarith) hp1
  by_contra hle
  push Not at hle
  have := (cdf (gaussianReal 0 1)).mono hle
  rw [h, cdf_stdGaussian_zero] at this
  linarith

/-- ECON Theorem 10.17.
The standard normal density is continuous. -/
theorem ch10b2_continuous_stdNormalPDF : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun x => (Hansen_PSE.Ch05.hasDerivAt_stdNormalPDF' x).continuousAt

/-- ECON Theorem 10.17.
The distribution function `2Φ − 1` of `|N(0,1)|` has derivative `2φ`. -/
theorem ch10b2_hasDerivAt_two_cdf_sub_one (x : ℝ) :
    HasDerivAt (fun y => 2 * cdf (gaussianReal 0 1) y - 1) (2 * gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun y => cdf (gaussianReal 0 1) y) (gaussianPDFReal 0 1 x) x :=
    Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF x
  exact (h.const_mul 2).sub_const 1

/-- ECON Theorem 10.17.
From `G_n = n⁻¹ L + o(n⁻¹)` to `n G_n → L`. -/
theorem ch10b2_rate_of_expansion {G : ℕ → ℝ} {L : ℝ}
    (h : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, |G n - (n : ℝ)⁻¹ * L| ≤ η * (n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ => (n : ℝ) * G n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [h (e / 2) (half_pos he), eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq]
  have : (n : ℝ) * G n - L = (n : ℝ) * (G n - (n : ℝ)⁻¹ * L) := by field_simp
  rw [this, abs_mul, abs_of_pos hnpos]
  calc (n : ℝ) * |G n - (n : ℝ)⁻¹ * L| ≤ (n : ℝ) * (e / 2 * (n : ℝ)⁻¹) := by gcongr
    _ = e / 2 := by field_simp
    _ < e := half_lt_self he

/-- ECON Theorem 10.17.
From `n G_n → 0` to `G_n = o(n⁻¹)`. -/
theorem ch10b2_isLittleO_of_tendsto {G : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => G n / (n : ℝ)⁻¹) atTop (𝓝 0)) :
    G =o[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
  rw [isLittleO_iff_tendsto']
  · exact h
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

/-- ECON Theorem 10.17.
Symmetric percentile-t test, refinement. Hypotheses: (i) the population Edgeworth expansion
`HasEdgeworth` of `T` to `o(n⁻¹)` with `p₁` even and `p₂` odd, (ii) the bootstrap expansion of
`T*` to `o(n⁻¹)`, off events of probability tending to zero, with even/odd random polynomials of
bounded degree whose `p̂₂` coefficients converge in probability to those of `p₂`, and (iii) the tail
bound `P(|q̄* − q̄| > ε n⁻¹) = o(n⁻¹)`. Here `q̄` and `q̄*` are the exact and ideal bootstrap
`1 − α` quantiles of `|T|` and `|T*|`, and `z̄ = Φ⁻¹(1 − α/2)`. Conclusions:
(1) `n(q̄* − q̄) →p 0`, (2) `n(q̄* − z̄) →p −p₂(z̄)` (so `q̄* = z̄ + O_p(n⁻¹)`),
(3) `n(q̄ − z̄) → −p₂(z̄)`, (4) `n(P(|T| > z̄) − α) → −2p₂(z̄)φ(z̄)` and
`P(|T| > z̄) = α + O(n⁻¹)`, and (5) `P(|T| > q̄*) = α + o(n⁻¹)`. -/
theorem theorem_10_17 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)]
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    {Ts : ∀ n, Ω → Ωs n → ℝ} (hTs : ∀ n ω, Measurable (Ts n ω))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p1 p2 : Polynomial ℝ} (hp1 : ∀ x, p1.eval (-x) = p1.eval x)
    (hp2 : ∀ x, p2.eval (-x) = -p2.eval x)
    (hedge : Hansen_PSE.Ch09.HasEdgeworth (fun n x => P.real {ω | T n ω ≤ x}) p1 p2)
    {p1s p2s : ℕ → Ω → Polynomial ℝ}
    (hp1s : ∀ n ω x, (p1s n ω).eval (-x) = (p1s n ω).eval x)
    (hp2s : ∀ n ω x, (p2s n ω).eval (-x) = -(p2s n ω).eval x)
    (hBedge : ∀ η, 0 < η → Tendsto (fun n : ℕ => P.real {ω | ¬ ∀ x,
      |(κ n ω).real {s | Ts n ω s ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * (p1s n ω).eval x * gaussianPDFReal 0 1 x +
        (n : ℝ)⁻¹ * (p2s n ω).eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹}) atTop (𝓝 0))
    {D : ℕ} (hdeg : ∀ n ω, (p2s n ω).natDegree ≤ D) (hpdeg : p2.natDegree ≤ D)
    (hcoef : ∀ k, TendstoInMeasure P (fun n ω => (p2s n ω).coeff k) atTop
      (fun _ => p2.coeff k))
    (htail : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (n : ℝ)⁻¹ <
      |ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - ch10b2_absQuantile P (T n) (1 - α)|})
        =o[atTop] fun n : ℕ => (n : ℝ)⁻¹) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - ch10b2_absQuantile P (T n) (1 - α)))
      atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - Hansen_PSE.Ch09.normalQuantile (1 - α / 2)))
      atTop (fun _ => -p2.eval (Hansen_PSE.Ch09.normalQuantile (1 - α / 2))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) *
      (ch10b2_absQuantile P (T n) (1 - α) - Hansen_PSE.Ch09.normalQuantile (1 - α / 2)))
      atTop (𝓝 (-p2.eval (Hansen_PSE.Ch09.normalQuantile (1 - α / 2)))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) *
      (P.real {ω | Hansen_PSE.Ch09.normalQuantile (1 - α / 2) < |T n ω|} - α)) atTop
      (𝓝 (-(2 * p2.eval (Hansen_PSE.Ch09.normalQuantile (1 - α / 2)) *
        gaussianPDFReal 0 1 (Hansen_PSE.Ch09.normalQuantile (1 - α / 2))))) ∧
    (fun n : ℕ => P.real {ω | Hansen_PSE.Ch09.normalQuantile (1 - α / 2) < |T n ω|} - α)
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) ∧
    (fun n : ℕ => P.real {ω | ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) < |T n ω|} - α)
      =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  set zbar := Hansen_PSE.Ch09.normalQuantile (1 - α / 2) with hzbar
  have hΦz : cdf (gaussianReal 0 1) zbar = 1 - α / 2 :=
    Hansen_PSE.Ch09.cdf_normalQuantile (by linarith) (by linarith)
  have hzpos : 0 < zbar := ch10b2_normalQuantile_pos (by linarith) (by linarith)
  have hφpos : 0 < gaussianPDFReal 0 1 zbar := gaussianPDFReal_pos 0 1 zbar one_ne_zero
  have hf : 0 < 2 * gaussianPDFReal 0 1 zbar := by positivity
  have hF := ch10b2_hasDerivAt_two_cdf_sub_one zbar
  have hFc : 2 * cdf (gaussianReal 0 1) zbar - 1 = 1 - α := by rw [hΦz]; ring
  have hHc : Continuous (fun x => 2 * p2.eval x * gaussianPDFReal 0 1 x) :=
    (continuous_const.mul p2.continuous).mul ch10b2_continuous_stdNormalPDF
  have hU : Ioi (0 : ℝ) ∈ 𝓝 zbar := Ioi_mem_nhds hzpos
  have hS : ∀ n, Measurable (fun ω => |T n ω|) := fun n => (hT n).abs
  -- population expansion of `|T|`
  have hexpP : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x ∈ Ioi (0 : ℝ),
      |P.real {ω | |T n ω| ≤ x} - (2 * cdf (gaussianReal 0 1) x - 1) -
        (n : ℝ)⁻¹ * (2 * p2.eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹ := by
    intro η hη
    filter_upwards [hedge (η / 2) (half_pos hη)] with n hn x hx
    have := ch10b2_abs_edgeworth P (hT n) hp1 hp2 hn (le_of_lt hx)
    calc _ ≤ 2 * (η / 2 * (n : ℝ)⁻¹) := this
      _ = η * (n : ℝ)⁻¹ := by ring
  -- exact quantile
  have hq : Tendsto (fun n : ℕ => (ch10b2_absQuantile P (T n) (1 - α) - zbar) / (n : ℝ)⁻¹)
      atTop (𝓝 (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) /
        (2 * gaussianPDFReal 0 1 zbar))) :=
    ch10b2_exact_quantile (S := fun n ω => |T n ω|) hS hU hf hF hFc hHc.continuousAt
      ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hexpP
  have hval : -(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) / (2 * gaussianPDFReal 0 1 zbar) =
      -p2.eval zbar := by field_simp
  rw [hval] at hq
  have hq' : Tendsto (fun n : ℕ => (n : ℝ) * (ch10b2_absQuantile P (T n) (1 - α) - zbar))
      atTop (𝓝 (-p2.eval zbar)) := by
    simpa only [ch10b2_div_inv_natCast] using hq
  -- bootstrap quantile, by Cornish-Fisher inversion in probability
  have hBexp : ∀ η, 0 < η → Tendsto (fun n : ℕ => P.real {ω | ¬ ∀ x ∈ Ioi (0 : ℝ),
      |cdf ((κ n ω).map fun s => |Ts n ω s|) x - (2 * cdf (gaussianReal 0 1) x - 1) -
        (n : ℝ)⁻¹ * (2 * (p2s n ω).eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹})
      atTop (𝓝 0) := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hBedge (η / 2)
      (half_pos hη)) (fun _ => measureReal_nonneg) fun n => measureReal_mono ?_
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    intro hgood
    apply hω
    intro x hx
    rw [ch10b2_cdf_map (κ n ω) (hTs n ω).abs]
    have := ch10b2_abs_edgeworth (κ n ω) (hTs n ω) (hp1s n ω) (hp2s n ω) hgood (le_of_lt hx)
    calc _ ≤ 2 * (η / 2 * (n : ℝ)⁻¹) := this
      _ = η * (n : ℝ)⁻¹ := by ring
  have hHs : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 zbar) →
      TendstoInMeasure P (fun n ω => 2 * (p2s n ω).eval (x n) * gaussianPDFReal 0 1 (x n))
        atTop (fun _ => 2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) := by
    intro x hx
    have hp := ch10b2_poly_eval_tendstoInMeasure hdeg hpdeg hcoef hx
    have hy : Tendsto (fun n => 2 * gaussianPDFReal 0 1 (x n)) atTop
        (𝓝 (2 * gaussianPDFReal 0 1 zbar)) :=
      (ch10b2_continuous_stdNormalPDF.tendsto zbar |>.comp hx).const_mul 2
    have h := ch10c_tendstoInMeasure_mul hp (ch10b2_tendstoInMeasure_const_seq P hy)
    have e1 : (fun n ω => (p2s n ω).eval (x n) * (2 * gaussianPDFReal 0 1 (x n))) =
        fun n ω => 2 * (p2s n ω).eval (x n) * gaussianPDFReal 0 1 (x n) := by
      funext n ω; ring
    have e2 : p2.eval zbar * (2 * gaussianPDFReal 0 1 zbar) =
        2 * p2.eval zbar * gaussianPDFReal 0 1 zbar := by ring
    rw [e1, e2] at h
    exact h
  have hqs := ch10b2_cornishFisher_prob (P := P)
    (ν := fun n ω => (κ n ω).map fun s => |Ts n ω s|)
    (Hs := fun n ω x => 2 * (p2s n ω).eval x * gaussianPDFReal 0 1 x) hU hf hF hFc
    ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hBexp hHs
  rw [hval] at hqs
  have hqs' : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - zbar)) atTop
      (fun _ => -p2.eval zbar) := by
    simpa only [ch10b2_div_inv_natCast, ch10b2_absQuantile] using hqs
  refine ⟨?_, hqs', hq', ?_, ?_, ?_⟩
  · -- `n (q̄* - q̄) →p 0`
    have h := ch10c_tendstoInMeasure_add hqs'
      (ch10b2_tendstoInMeasure_const_seq P hq'.neg)
    simp only [neg_neg, neg_add_cancel] at h
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only
    ring
  · -- asymptotic test, `n (P(|T| > z̄) - α) → -2 p₂(z̄) φ(z̄)`
    have hset : ∀ n, {ω | zbar < |T n ω|} = {ω | |T n ω| ≤ zbar}ᶜ := by
      intro n; ext ω; simp
    have hev : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop,
        |(P.real {ω | zbar < |T n ω|} - α) -
          (n : ℝ)⁻¹ * (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar))| ≤ η * (n : ℝ)⁻¹ := by
      intro η hη
      filter_upwards [hexpP η hη] with n hn
      have h1 := hn zbar hzpos
      rw [hset n, probReal_compl_eq_one_sub (measurableSet_le (hS n) measurable_const)]
      rw [hFc] at h1
      calc _ = |P.real {ω | |T n ω| ≤ zbar} - (1 - α) -
            (n : ℝ)⁻¹ * (2 * p2.eval zbar * gaussianPDFReal 0 1 zbar)| := by
            rw [← abs_neg]; ring_nf
        _ ≤ _ := h1
    exact ch10b2_rate_of_expansion hev
  · have hev : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop,
        |(P.real {ω | zbar < |T n ω|} - α) -
          (n : ℝ)⁻¹ * (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar))| ≤ η * (n : ℝ)⁻¹ := by
      intro η hη
      have hset : ∀ n, {ω | zbar < |T n ω|} = {ω | |T n ω| ≤ zbar}ᶜ := by
        intro n; ext ω; simp
      filter_upwards [hexpP η hη] with n hn
      have h1 := hn zbar hzpos
      rw [hset n, probReal_compl_eq_one_sub (measurableSet_le (hS n) measurable_const)]
      rw [hFc] at h1
      calc _ = |P.real {ω | |T n ω| ≤ zbar} - (1 - α) -
            (n : ℝ)⁻¹ * (2 * p2.eval zbar * gaussianPDFReal 0 1 zbar)| := by
            rw [← abs_neg]; ring_nf
        _ ≤ _ := h1
    have hlim := ch10b2_rate_of_expansion hev
    refine isBigO_of_div_tendsto_nhds ?_ (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar)) ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    · refine hlim.congr fun n => ?_
      simp only [Pi.div_apply]
      rw [ch10b2_div_inv_natCast]
  · -- bootstrap test, transfer
    have htr := ch10b2_transfer (P := P) (S := fun n ω => |T n ω|)
      (d := fun n ω => ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α))
      (m := fun n => ch10b2_absQuantile P (T n) (1 - α)) hS hU hf hF hFc hHc.continuousAt
      ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hexpP hq htail
      (A := fun n => {ω | ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) < |T n ω|})
      (fun n ω h => h) (fun n ω h => le_of_lt h)
    have h0 : -(2 * gaussianPDFReal 0 1 zbar * -p2.eval zbar +
        2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) = 0 := by ring
    rw [h0, show (1 : ℝ) - (1 - α) = α by ring] at htr
    exact ch10b2_isLittleO_of_tendsto htr

/-- ECON Theorem 10.17.
The quantile conclusions of Theorem 10.17 from the two Edgeworth expansions alone, without the
tail bound: `n(q̄* − q̄) →p 0` (that is, `q̄* = q̄ + o_p(n⁻¹)`), `n(q̄* − z̄) →p −p₂(z̄)`,
`n(q̄ − z̄) → −p₂(z̄)`, `n(P(|T| > z̄) − α) → −2p₂(z̄)φ(z̄)` and `P(|T| > z̄) = α + O(n⁻¹)`. -/
theorem theorem_10_17_quantiles {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)]
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    {Ts : ∀ n, Ω → Ωs n → ℝ} (hTs : ∀ n ω, Measurable (Ts n ω))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p1 p2 : Polynomial ℝ} (hp1 : ∀ x, p1.eval (-x) = p1.eval x)
    (hp2 : ∀ x, p2.eval (-x) = -p2.eval x)
    (hedge : Hansen_PSE.Ch09.HasEdgeworth (fun n x => P.real {ω | T n ω ≤ x}) p1 p2)
    {p1s p2s : ℕ → Ω → Polynomial ℝ}
    (hp1s : ∀ n ω x, (p1s n ω).eval (-x) = (p1s n ω).eval x)
    (hp2s : ∀ n ω x, (p2s n ω).eval (-x) = -(p2s n ω).eval x)
    (hBedge : ∀ η, 0 < η → Tendsto (fun n : ℕ => P.real {ω | ¬ ∀ x,
      |(κ n ω).real {s | Ts n ω s ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * (p1s n ω).eval x * gaussianPDFReal 0 1 x +
        (n : ℝ)⁻¹ * (p2s n ω).eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹}) atTop (𝓝 0))
    {D : ℕ} (hdeg : ∀ n ω, (p2s n ω).natDegree ≤ D) (hpdeg : p2.natDegree ≤ D)
    (hcoef : ∀ k, TendstoInMeasure P (fun n ω => (p2s n ω).coeff k) atTop
      (fun _ => p2.coeff k)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - ch10b2_absQuantile P (T n) (1 - α)))
      atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - Hansen_PSE.Ch09.normalQuantile (1 - α / 2)))
      atTop (fun _ => -p2.eval (Hansen_PSE.Ch09.normalQuantile (1 - α / 2))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) *
      (ch10b2_absQuantile P (T n) (1 - α) - Hansen_PSE.Ch09.normalQuantile (1 - α / 2)))
      atTop (𝓝 (-p2.eval (Hansen_PSE.Ch09.normalQuantile (1 - α / 2)))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) *
      (P.real {ω | Hansen_PSE.Ch09.normalQuantile (1 - α / 2) < |T n ω|} - α)) atTop
      (𝓝 (-(2 * p2.eval (Hansen_PSE.Ch09.normalQuantile (1 - α / 2)) *
        gaussianPDFReal 0 1 (Hansen_PSE.Ch09.normalQuantile (1 - α / 2))))) ∧
    (fun n : ℕ => P.real {ω | Hansen_PSE.Ch09.normalQuantile (1 - α / 2) < |T n ω|} - α)
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  set zbar := Hansen_PSE.Ch09.normalQuantile (1 - α / 2) with hzbar
  have hΦz : cdf (gaussianReal 0 1) zbar = 1 - α / 2 :=
    Hansen_PSE.Ch09.cdf_normalQuantile (by linarith) (by linarith)
  have hzpos : 0 < zbar := ch10b2_normalQuantile_pos (by linarith) (by linarith)
  have hφpos : 0 < gaussianPDFReal 0 1 zbar := gaussianPDFReal_pos 0 1 zbar one_ne_zero
  have hf : 0 < 2 * gaussianPDFReal 0 1 zbar := by positivity
  have hF := ch10b2_hasDerivAt_two_cdf_sub_one zbar
  have hFc : 2 * cdf (gaussianReal 0 1) zbar - 1 = 1 - α := by rw [hΦz]; ring
  have hHc : Continuous (fun x => 2 * p2.eval x * gaussianPDFReal 0 1 x) :=
    (continuous_const.mul p2.continuous).mul ch10b2_continuous_stdNormalPDF
  have hU : Ioi (0 : ℝ) ∈ 𝓝 zbar := Ioi_mem_nhds hzpos
  have hS : ∀ n, Measurable (fun ω => |T n ω|) := fun n => (hT n).abs
  have hexpP : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x ∈ Ioi (0 : ℝ),
      |P.real {ω | |T n ω| ≤ x} - (2 * cdf (gaussianReal 0 1) x - 1) -
        (n : ℝ)⁻¹ * (2 * p2.eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹ := by
    intro η hη
    filter_upwards [hedge (η / 2) (half_pos hη)] with n hn x hx
    have := ch10b2_abs_edgeworth P (hT n) hp1 hp2 hn (le_of_lt hx)
    calc _ ≤ 2 * (η / 2 * (n : ℝ)⁻¹) := this
      _ = η * (n : ℝ)⁻¹ := by ring
  have hq : Tendsto (fun n : ℕ => (ch10b2_absQuantile P (T n) (1 - α) - zbar) / (n : ℝ)⁻¹)
      atTop (𝓝 (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) /
        (2 * gaussianPDFReal 0 1 zbar))) :=
    ch10b2_exact_quantile (S := fun n ω => |T n ω|) hS hU hf hF hFc hHc.continuousAt
      ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hexpP
  have hval : -(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) / (2 * gaussianPDFReal 0 1 zbar) =
      -p2.eval zbar := by field_simp
  rw [hval] at hq
  have hq' : Tendsto (fun n : ℕ => (n : ℝ) * (ch10b2_absQuantile P (T n) (1 - α) - zbar))
      atTop (𝓝 (-p2.eval zbar)) := by
    simpa only [ch10b2_div_inv_natCast] using hq
  have hBexp : ∀ η, 0 < η → Tendsto (fun n : ℕ => P.real {ω | ¬ ∀ x ∈ Ioi (0 : ℝ),
      |cdf ((κ n ω).map fun s => |Ts n ω s|) x - (2 * cdf (gaussianReal 0 1) x - 1) -
        (n : ℝ)⁻¹ * (2 * (p2s n ω).eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹})
      atTop (𝓝 0) := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hBedge (η / 2)
      (half_pos hη)) (fun _ => measureReal_nonneg) fun n => measureReal_mono ?_
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    intro hgood
    apply hω
    intro x hx
    rw [ch10b2_cdf_map (κ n ω) (hTs n ω).abs]
    have := ch10b2_abs_edgeworth (κ n ω) (hTs n ω) (hp1s n ω) (hp2s n ω) hgood (le_of_lt hx)
    calc _ ≤ 2 * (η / 2 * (n : ℝ)⁻¹) := this
      _ = η * (n : ℝ)⁻¹ := by ring
  have hHs : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 zbar) →
      TendstoInMeasure P (fun n ω => 2 * (p2s n ω).eval (x n) * gaussianPDFReal 0 1 (x n))
        atTop (fun _ => 2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) := by
    intro x hx
    have hp := ch10b2_poly_eval_tendstoInMeasure hdeg hpdeg hcoef hx
    have hy : Tendsto (fun n => 2 * gaussianPDFReal 0 1 (x n)) atTop
        (𝓝 (2 * gaussianPDFReal 0 1 zbar)) :=
      (ch10b2_continuous_stdNormalPDF.tendsto zbar |>.comp hx).const_mul 2
    have h := ch10c_tendstoInMeasure_mul hp (ch10b2_tendstoInMeasure_const_seq P hy)
    have e1 : (fun n ω => (p2s n ω).eval (x n) * (2 * gaussianPDFReal 0 1 (x n))) =
        fun n ω => 2 * (p2s n ω).eval (x n) * gaussianPDFReal 0 1 (x n) := by
      funext n ω; ring
    have e2 : p2.eval zbar * (2 * gaussianPDFReal 0 1 zbar) =
        2 * p2.eval zbar * gaussianPDFReal 0 1 zbar := by ring
    rw [e1, e2] at h
    exact h
  have hqs := ch10b2_cornishFisher_prob (P := P)
    (ν := fun n ω => (κ n ω).map fun s => |Ts n ω s|)
    (Hs := fun n ω x => 2 * (p2s n ω).eval x * gaussianPDFReal 0 1 x) hU hf hF hFc
    ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hBexp hHs
  rw [hval] at hqs
  have hqs' : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - zbar)) atTop
      (fun _ => -p2.eval zbar) := by
    simpa only [ch10b2_div_inv_natCast, ch10b2_absQuantile] using hqs
  have hev : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop,
      |(P.real {ω | zbar < |T n ω|} - α) -
        (n : ℝ)⁻¹ * (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar))| ≤ η * (n : ℝ)⁻¹ := by
    intro η hη
    have hset : ∀ n, {ω | zbar < |T n ω|} = {ω | |T n ω| ≤ zbar}ᶜ := by
      intro n; ext ω; simp
    filter_upwards [hexpP η hη] with n hn
    have h1 := hn zbar hzpos
    rw [hset n, probReal_compl_eq_one_sub (measurableSet_le (hS n) measurable_const)]
    rw [hFc] at h1
    calc _ = |P.real {ω | |T n ω| ≤ zbar} - (1 - α) -
          (n : ℝ)⁻¹ * (2 * p2.eval zbar * gaussianPDFReal 0 1 zbar)| := by
          rw [← abs_neg]; ring_nf
      _ ≤ _ := h1
  have hlim := ch10b2_rate_of_expansion hev
  refine ⟨?_, hqs', hq', hlim, ?_⟩
  · have h := ch10c_tendstoInMeasure_add hqs'
      (ch10b2_tendstoInMeasure_const_seq P hq'.neg)
    simp only [neg_neg, neg_add_cancel] at h
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only
    ring
  · refine isBigO_of_div_tendsto_nhds ?_ (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar)) ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    · refine hlim.congr fun n => ?_
      simp only [Pi.div_apply]
      rw [ch10b2_div_inv_natCast]

/-- ECON Result (10.22 accuracy of the bootstrap Wald test).
The `χ²_r` distribution function is differentiable at every `x > 0`, with derivative the
`χ²_r` density. -/
theorem ch10b2_hasDerivAt_cdf_chiSqReal {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (Hansen_PSE.Common.chiSqReal r)) (gammaPDFReal (r / 2) (1 / 2) x) x := by
  have ha : 0 < r / 2 := by linarith
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hint : Integrable (gammaPDFReal (r / 2) (1 / 2)) := by
    refine ⟨(measurable_gammaPDFReal _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg ha hb))]
    have h1 := lintegral_gammaPDF_eq_one ha hb
    simp only [gammaPDF] at h1
    rw [h1]
    exact ENNReal.one_lt_top
  have heq : cdf (Hansen_PSE.Common.chiSqReal r) = fun y =>
      (∫ t in Iic 0, gammaPDFReal (r / 2) (1 / 2) t) +
        ∫ t in (0 : ℝ)..y, gammaPDFReal (r / 2) (1 / 2) t := by
    funext y
    rw [Hansen_PSE.Common.chiSqReal, cdf_gammaMeasure_eq_integral ha hb,
      ← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
    ring
  have hcont : ContinuousAt (gammaPDFReal (r / 2) (1 / 2)) x := by
    have hp : ContinuousAt (fun y : ℝ => y ^ (r / 2 - 1)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
    have h1 : ContinuousAt (fun y : ℝ => (1 / 2 : ℝ) ^ (r / 2) / Real.Gamma (r / 2) *
        y ^ (r / 2 - 1) * Real.exp (-(1 / 2 * y))) x :=
      (continuousAt_const.mul hp).mul (Real.continuous_exp.continuousAt.comp
        (continuous_const.mul continuous_id).neg.continuousAt)
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    simp only [gammaPDFReal, hy0, ite_true]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
    (stronglyMeasurable_gammaPDFReal _ _).stronglyMeasurableAtFilter hcont).const_add _

/-- ECON Result (10.22 accuracy of the bootstrap Wald test).
Every level `β ∈ (0, 1)` is attained by the `χ²_r` distribution function at a positive point. -/
theorem ch10b2_chiSqReal_quantile_exists {r : ℝ} (hr : 0 < r) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) : ∃ c, 0 < c ∧ cdf (Hansen_PSE.Common.chiSqReal r) c = β := by
  have := Hansen_PSE.Common.isProbabilityMeasure_chiSqReal hr
  have h0 : cdf (Hansen_PSE.Common.chiSqReal r) 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, Hansen_PSE.Common.chiSqReal_Iic_zero hr, ENNReal.toReal_zero]
  obtain ⟨M, hM⟩ := (((tendsto_cdf_atTop (Hansen_PSE.Common.chiSqReal r)).eventually
    (lt_mem_nhds hβ1)).and (eventually_ge_atTop 0)).exists
  obtain ⟨c, hc, hcβ⟩ := intermediate_value_Icc hM.2
    (Hansen_PSE.Common.continuous_cdf_chiSqReal hr).continuousOn
    ⟨by rw [h0]; exact hβ0.le, hM.1.le⟩
  refine ⟨c, lt_of_le_of_ne hc.1 ?_, hcβ⟩
  rintro rfl
  rw [h0] at hcβ
  exact hβ0.ne hcβ

/-- ECON Result (10.22 accuracy of the bootstrap Wald test).
Bootstrap Wald test, size `α + o(n⁻¹)`. Hypotheses: a `χ²_q`-type expansion
`P(W ≤ x) = G_q(x) + n⁻¹ H(x) + o(n⁻¹)` uniformly on `x > 0` with `H` continuous there
(Chandra-Ghosh), and the tail bound `P(|q* − q| > ε n⁻¹) = o(n⁻¹)` for the ideal bootstrap
`1 − α` quantile `q*` of `W*` and the exact quantile `q` of `W`. The bootstrap expansion of `W*` is
not needed once the tail bound is assumed. Conclusion: `P(W > q*) = α + o(n⁻¹)`. -/
theorem result_10_22_accuracy_bootstrap_wald_test {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {κ : ∀ n, Kernel Ω (Ωs n)} {W : ℕ → Ω → ℝ} (hW : ∀ n, Measurable (W n))
    {Ws : ∀ n, Ω → Ωs n → ℝ} {q : ℕ} (hq : 0 < q) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ioi 0))
    (hexp : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x ∈ Ioi (0 : ℝ),
      |P.real {ω | W n ω ≤ x} - cdf (Hansen_PSE.Common.chiSquared q) x - (n : ℝ)⁻¹ * H x| ≤
        η * (n : ℝ)⁻¹)
    (htail : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (n : ℝ)⁻¹ <
      |cdfQuantile ((κ n ω).map (Ws n ω)) (1 - α) - cdfQuantile (P.map (W n)) (1 - α)|})
        =o[atTop] fun n : ℕ => (n : ℝ)⁻¹) :
    (fun n : ℕ => P.real {ω | cdfQuantile ((κ n ω).map (Ws n ω)) (1 - α) < W n ω} - α)
      =o[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨c, hcpos, hcβ⟩ := ch10b2_chiSqReal_quantile_exists hqr (β := 1 - α) (by linarith)
    (by linarith)
  have hF := ch10b2_hasDerivAt_cdf_chiSqReal hqr hcpos
  have hf : 0 < gammaPDFReal ((q : ℝ) / 2) (1 / 2) c :=
    gammaPDFReal_pos (by linarith) (by norm_num) hcpos
  have hU : Ioi (0 : ℝ) ∈ 𝓝 c := Ioi_mem_nhds hcpos
  have hHc : ContinuousAt H c := hH.continuousAt hU
  have hm := ch10b2_exact_quantile (S := W) hW hU hf hF hcβ hHc ch10b2_inv_natCast_tendsto
    ch10b2_inv_natCast_pos hexp
  have htr := ch10b2_transfer (P := P) (S := W)
    (d := fun n ω => cdfQuantile ((κ n ω).map (Ws n ω)) (1 - α))
    (m := fun n => cdfQuantile (P.map (W n)) (1 - α)) hW hU hf hF hcβ hHc
    ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hexp hm htail
    (A := fun n => {ω | cdfQuantile ((κ n ω).map (Ws n ω)) (1 - α) < W n ω})
    (fun n ω h => h) (fun n ω h => le_of_lt h)
  have h0 : -(gammaPDFReal ((q : ℝ) / 2) (1 / 2) c *
      (-H c / gammaPDFReal ((q : ℝ) / 2) (1 / 2) c) + H c) = 0 := by
    field_simp
    ring
  rw [h0, show (1 : ℝ) - (1 - α) = α by ring] at htr
  exact ch10b2_isLittleO_of_tendsto htr

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
`n^{-1/2} → 0`. -/
theorem ch10b2_sqrt_inv_tendsto : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
`n^{-1/2} > 0` eventually. -/
theorem ch10b2_sqrt_inv_pos : ∀ᶠ n : ℕ in atTop, 0 < (Real.sqrt n)⁻¹ := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
`x / n^{-1/2} = √n x`. -/
theorem ch10b2_div_sqrt_inv (x : ℝ) (n : ℕ) : x / (Real.sqrt n)⁻¹ = Real.sqrt n * x := by
  rw [div_inv_eq_mul, mul_comm]

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Rearranging a one-term Edgeworth remainder. -/
theorem ch10b2_one_term (X Y a p φ : ℝ) : X - (Y + a * p * φ) = X - Y - a * (p * φ) := by
  ring

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
From `G_n = a_n L + o(a_n)` to `G_n / a_n → L`. -/
theorem ch10b2_div_tendsto_of_expansion {G a : ℕ → ℝ} {L : ℝ}
    (hapos : ∀ᶠ n in atTop, 0 < a n)
    (h : ∀ η, 0 < η → ∀ᶠ n in atTop, |G n - a n * L| ≤ η * a n) :
    Tendsto (fun n => G n / a n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [h (e / 2) (half_pos he), hapos] with n hn hpos
  rw [Real.dist_eq]
  have e1 : G n / a n - L = (G n - a n * L) / a n := by
    rw [sub_div, mul_div_cancel_left₀ L hpos.ne']
  rw [e1, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  linarith [mul_lt_mul_of_pos_right (half_lt_self he) hpos]

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Difference quotients along `c + a_n s_n`: `(F(c + a_n s_n) − F(c))/a_n → F′(c) s₀`. -/
theorem ch10b2_tendsto_div_of_hasDerivAt {F : ℝ → ℝ} {f c : ℝ} (hF : HasDerivAt F f c)
    {a s : ℕ → ℝ} {s₀ : ℝ} (ha0 : Tendsto a atTop (𝓝 0)) (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n => (F (c + a n * s n) - F c) / a n) atTop (𝓝 (f * s₀)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have hfs : Tendsto (fun n => f * s n) atTop (𝓝 (f * s₀)) := hs.const_mul f
  filter_upwards [ch10b2_hasDerivAt_seq hF ha0 hs (half_pos he), hapos,
    Metric.tendsto_nhds.mp hfs (e / 2) (half_pos he)] with n hn hpos hfn
  rw [Real.dist_eq] at hfn ⊢
  rw [abs_of_pos hpos] at hn
  have e1 : (F (c + a n * s n) - F c) / a n - f * s₀ =
      (F (c + a n * s n) - F c - f * (a n * s n)) / a n + (f * s n - f * s₀) := by
    rw [sub_div (F (c + a n * s n) - F c) (f * (a n * s n)), mul_div_assoc,
      mul_div_cancel_left₀ (s n) hpos.ne']
    ring
  rw [e1]
  have h1 : |(F (c + a n * s n) - F c - f * (a n * s n)) / a n| ≤ e / 2 := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hn
  calc _ ≤ |(F (c + a n * s n) - F c - f * (a n * s n)) / a n| + |f * s n - f * s₀| :=
        abs_add_le _ _
    _ < e := by linarith

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Symmetry of normal quantiles: `z_{1−α} = −z_α`. -/
theorem ch10b2_cdfQuantile_stdGaussian_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cdfQuantile (gaussianReal 0 1) (1 - α) = -cdfQuantile (gaussianReal 0 1) α := by
  apply strictMono_cdf_stdGaussian.injective
  rw [cdf_stdGaussian_cdfQuantile (by linarith) (by linarith)]
  have h := (Hansen_PSE.Ch05.result_5_2_standard_normal_symmetry
    (cdfQuantile (gaussianReal 0 1) α)).2
  have h2 := cdf_stdGaussian_cdfQuantile hα0 hα1
  linarith

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Normal levels: `(g_n − z)/a_n → r` gives `(Φ(g_n) − Φ(z))/a_n → φ(z) r`. -/
theorem ch10b2_level_limit {a g : ℕ → ℝ} {z r : ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hapos : ∀ᶠ n in atTop, 0 < a n) (hg : Tendsto (fun n => (g n - z) / a n) atTop (𝓝 r)) :
    Tendsto (fun n => (cdf (gaussianReal 0 1) (g n) - cdf (gaussianReal 0 1) z) / a n) atTop
      (𝓝 (gaussianPDFReal 0 1 z * r)) := by
  have h := ch10b2_tendsto_div_of_hasDerivAt (F := fun x => cdf (gaussianReal 0 1) x)
    (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF z) ha0 hapos hg
  refine h.congr' ?_
  filter_upwards [hapos] with n hpos
  have e : z + a n * ((g n - z) / a n) = g n := by
    rw [mul_div_cancel₀ (g n - z) hpos.ne', add_sub_cancel]
  show (cdf (gaussianReal 0 1) (z + a n * ((g n - z) / a n)) - cdf (gaussianReal 0 1) z) / a n = _
  rw [e]

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Cornish-Fisher inversion at a moving level for a statistic with one-term expansion
`Φ + a_n Q φ + o(a_n)`: if `(u_n − Φ(z))/a_n → φ(z) r` then `(q_n(u_n) − z)/a_n → r − Q(z)`. -/
theorem ch10b2_quantile_at_level {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) {Q : ℝ → ℝ}
    (hQ : Continuous Q) {a u : ℕ → ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → ∀ᶠ n in atTop, ∀ x,
      |P.real {ω | S n ω ≤ x} - cdf (gaussianReal 0 1) x - a n * (Q x * gaussianPDFReal 0 1 x)|
        ≤ η * a n)
    {z r : ℝ}
    (hu : Tendsto (fun n => (u n - cdf (gaussianReal 0 1) z) / a n) atTop
      (𝓝 (gaussianPDFReal 0 1 z * r))) :
    Tendsto (fun n => (cdfQuantile (P.map (S n)) (u n) - z) / a n) atTop (𝓝 (r - Q z)) := by
  have hf : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  have h := ch10b2_cornishFisher (ν := fun n => P.map (S n))
    (F := fun x => cdf (gaussianReal 0 1) x) (H := fun x => Q x * gaussianPDFReal 0 1 x)
    (U := univ) (c := z) (β := cdf (gaussianReal 0 1) z) univ_mem hf
    (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF z) rfl
    (hQ.mul ch10b2_continuous_stdNormalPDF).continuousAt ha0 hapos
    (fun η hη => (hexp η hη).mono fun n hn x _ => by
      simpa only [ch10b2_cdf_map P (hS n)] using hn x) hu
  have hval : (gaussianPDFReal 0 1 z * r - Q z * gaussianPDFReal 0 1 z) /
      gaussianPDFReal 0 1 z = r - Q z := by
    rw [mul_comm (gaussianPDFReal 0 1 z) r, ← sub_mul, mul_div_cancel_right₀ _ hf.ne']
  rw [hval] at h
  exact h

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Cornish-Fisher inversion at the level `Φ(g_n)` with `(g_n − z)/a_n → r`. -/
theorem ch10b2_quantile_at_arg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) {Q : ℝ → ℝ}
    (hQ : Continuous Q) {a g : ℕ → ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → ∀ᶠ n in atTop, ∀ x,
      |P.real {ω | S n ω ≤ x} - cdf (gaussianReal 0 1) x - a n * (Q x * gaussianPDFReal 0 1 x)|
        ≤ η * a n)
    {z r : ℝ} (hg : Tendsto (fun n => (g n - z) / a n) atTop (𝓝 r)) :
    Tendsto (fun n => (cdfQuantile (P.map (S n)) (cdf (gaussianReal 0 1) (g n)) - z) / a n)
      atTop (𝓝 (r - Q z)) :=
  ch10b2_quantile_at_level hS hQ ha0 hapos hexp (ch10b2_level_limit ha0 hapos hg)

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Bias-correction constant: `(G_n − 1/2)/a_n → φ(0) L` gives `Φ⁻¹(G_n)/a_n → L`. -/
theorem ch10b2_z0_limit {a g : ℕ → ℝ} {L : ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hg : Tendsto (fun n => (g n - 1 / 2) / a n) atTop (𝓝 (gaussianPDFReal 0 1 0 * L))) :
    Tendsto (fun n => cdfQuantile (gaussianReal 0 1) (g n) / a n) atTop (𝓝 L) := by
  have hf : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have h := ch10b2_cornishFisher (ν := fun _ => gaussianReal 0 1)
    (F := fun x => cdf (gaussianReal 0 1) x) (H := fun _ => 0) (U := univ) (a := a) (u := g)
    (c := 0) (β := 1 / 2) (f := gaussianPDFReal 0 1 0) (w := gaussianPDFReal 0 1 0 * L)
    univ_mem hf (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF 0) cdf_stdGaussian_zero
    continuousAt_const ha0 hapos
    (fun η hη => hapos.mono fun n hn x _ => by
      simp only [sub_self, mul_zero, abs_zero]
      exact mul_nonneg hη.le hn.le) hg
  have hval : (gaussianPDFReal 0 1 0 * L - 0) / gaussianPDFReal 0 1 0 = L := by
    rw [sub_zero, mul_div_cancel_left₀ L hf.ne']
  rw [hval] at h
  simpa only [sub_zero] using h

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Population bias-correction constant: `Φ⁻¹(P(θ̂ ≤ θ)) = n^{-1/2} Q(0) + o(n^{-1/2})` when the
root `√n(θ̂ − θ)/σ` has expansion `Φ + n^{-1/2} Q φ + o(n^{-1/2})`. -/
theorem ch10b2_z0_of_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} (hσ : 0 < σ) {θh : ℕ → Ω → ℝ} {Q : ℝ → ℝ}
    (hS : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ x} - cdf (gaussianReal 0 1) x -
        (Real.sqrt n)⁻¹ * (Q x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹) :
    Tendsto (fun n : ℕ => cdfQuantile (gaussianReal 0 1) (P.real {ω | θh n ω ≤ θ}) /
      (Real.sqrt n)⁻¹) atTop (𝓝 (Q 0)) := by
  refine ch10b2_z0_limit ch10b2_sqrt_inv_tendsto ch10b2_sqrt_inv_pos ?_
  refine ch10b2_div_tendsto_of_expansion ch10b2_sqrt_inv_pos fun η hη => ?_
  filter_upwards [hS η hη, eventually_ge_atTop 1] with n hn hn1
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hset : {ω | θh n ω ≤ θ} = {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ 0} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      have h1 : 0 ≤ Real.sqrt n * (θ - θh n ω) / σ :=
        div_nonneg (mul_nonneg hsq.le (by linarith)) hσ.le
      have e : Real.sqrt n * (θh n ω - θ) / σ = -(Real.sqrt n * (θ - θh n ω) / σ) := by ring
      linarith
    · intro h
      by_contra hc
      push Not at hc
      have : 0 < Real.sqrt n * (θh n ω - θ) / σ := div_pos (mul_pos hsq (by linarith)) hσ
      linarith
  have h0 := hn 0
  rw [cdf_stdGaussian_zero] at h0
  show |P.real {ω | θh n ω ≤ θ} - 1 / 2 - (Real.sqrt n)⁻¹ * (gaussianPDFReal 0 1 0 * Q 0)| ≤
    η * (Real.sqrt n)⁻¹
  rw [hset]
  calc _ = |P.real {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ 0} - 1 / 2 -
        (Real.sqrt n)⁻¹ * (Q 0 * gaussianPDFReal 0 1 0)| := by
        congr 1
        ring
    _ ≤ _ := h0

/-- ECON Result (10.20 accelerated interval refinement).
The accelerated normal level:
`(z₀ + (z + z₀)/(1 − a_n k (z + z₀)) − z)/a_n → 2p₀ + k z²` when `z₀/a_n → p₀`. -/
theorem ch10b2_bca_arg_limit {a z0 : ℕ → ℝ} {z k p0 : ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hapos : ∀ᶠ n in atTop, 0 < a n) (hz0 : Tendsto (fun n => z0 n / a n) atTop (𝓝 p0)) :
    Tendsto (fun n => (z0 n + (z + z0 n) / (1 - a n * k * (z + z0 n)) - z) / a n) atTop
      (𝓝 (2 * p0 + k * z ^ 2)) := by
  have hz0' : Tendsto z0 atTop (𝓝 0) := by
    have h := hz0.mul ha0
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hapos] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hD : Tendsto (fun n => 1 - a n * k * (z + z0 n)) atTop (𝓝 (1 - 0 * k * (z + 0))) :=
    tendsto_const_nhds.sub ((ha0.mul_const k).mul (tendsto_const_nhds.add hz0'))
  have hD1 : (1 : ℝ) - 0 * k * (z + 0) = 1 := by ring
  rw [hD1] at hD
  have hlim : Tendsto (fun n => z0 n / a n + (z0 n / a n + z * k * (z + z0 n)) /
      (1 - a n * k * (z + z0 n))) atTop (𝓝 (p0 + (p0 + z * k * (z + 0)) / 1)) :=
    hz0.add ((hz0.add ((tendsto_const_nhds (x := z * k)).mul
      (tendsto_const_nhds.add hz0'))).div hD one_ne_zero)
  have hv : p0 + (p0 + z * k * (z + 0)) / 1 = 2 * p0 + k * z ^ 2 := by ring
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [hapos, hD.eventually (lt_mem_nhds zero_lt_one)] with n hn hDn
  have ha : a n ≠ 0 := hn.ne'
  have hDne : 1 - a n * k * (z + z0 n) ≠ 0 := hDn.ne'
  field_simp
  ring

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Transfer lemma with an exceptional set of probability `o(a_n)` off which the event is
sandwiched between `{d_n < S_n}` and `{d_n ≤ S_n}`. -/
theorem ch10b2_transfer_bad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S d : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) {a m : ℕ → ℝ}
    {F H : ℝ → ℝ} {U : Set ℝ} {c β f t : ℝ} (hU : U ∈ 𝓝 c) (hf : 0 < f)
    (hF : HasDerivAt F f c) (hFc : F c = β) (hH : ContinuousAt H c)
    (ha0 : Tendsto a atTop (𝓝 0)) (hapos : ∀ᶠ n in atTop, 0 < a n)
    (hexp : ∀ η, 0 < η → ∀ᶠ n in atTop, ∀ x ∈ U,
      |P.real {ω | S n ω ≤ x} - F x - a n * H x| ≤ η * a n)
    (hm : Tendsto (fun n => (m n - c) / a n) atTop (𝓝 t))
    (htail : ∀ ε, 0 < ε → (fun n => P.real {ω | ε * a n < |d n ω - m n|}) =o[atTop] a)
    {A B : ℕ → Set Ω} (hB : (fun n => P.real (B n)) =o[atTop] a)
    (hA1 : ∀ n ω, ω ∉ B n → d n ω < S n ω → ω ∈ A n)
    (hA2 : ∀ n ω, ω ∉ B n → ω ∈ A n → d n ω ≤ S n ω) :
    Tendsto (fun n => (P.real (A n) - (1 - β)) / a n) atTop (𝓝 (-(f * t + H c))) := by
  set A' : ℕ → Set Ω := fun n => (A n \ B n) ∪ ({ω | d n ω < S n ω} ∩ B n) with hA'
  have h1 := ch10b2_transfer hS hU hf hF hFc hH ha0 hapos hexp hm htail (A := A')
    (fun n ω h => by
      by_cases hb : ω ∈ B n
      · exact Or.inr ⟨h, hb⟩
      · exact Or.inl ⟨hA1 n ω hb h, hb⟩)
    (fun n ω h => by
      rcases h with ⟨hA, hb⟩ | ⟨hlt, _⟩
      · exact hA2 n ω hb hA
      · exact le_of_lt hlt)
  have hBt : Tendsto (fun n => P.real (B n) / a n) atTop (𝓝 0) := hB.tendsto_div_nhds_zero
  have hdiff : Tendsto (fun n => (P.real (A n) - P.real (A' n)) / a n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hBt
    filter_upwards [hapos] with n hpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    refine (div_le_div_iff_of_pos_right hpos).mpr ?_
    rw [abs_le]
    have u1 : P.real (A n) ≤ P.real (A' n) + P.real (B n) := by
      refine (measureReal_mono (μ := P) ?_).trans (measureReal_union_le (μ := P) _ _)
      intro ω hω
      by_cases hb : ω ∈ B n
      · exact Or.inr hb
      · exact Or.inl (Or.inl ⟨hω, hb⟩)
    have u2 : P.real (A' n) ≤ P.real (A n) + P.real (B n) := by
      refine (measureReal_mono (μ := P) ?_).trans (measureReal_union_le (μ := P) _ _)
      intro ω hω
      rcases hω with ⟨hA, _⟩ | ⟨_, hb⟩
      · exact Or.inl hA
      · exact Or.inr hb
    constructor <;> linarith
  have h2 := hdiff.add h1
  rw [zero_add] at h2
  exact h2.congr fun n => by rw [← add_div]; congr 1; ring

/-- ECON Result (10.20 accelerated interval refinement).
A tail bound `P(|X_n − μ_n| > ε a_n) = o(a_n)` gives `(X_n − μ_n)/a_n →p 0`. -/
theorem ch10b2_tendstoInMeasure_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {mu a : ℕ → ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hapos : ∀ᶠ n in atTop, 0 < a n)
    (htail : ∀ ε, 0 < ε → (fun n => P.real {ω | ε * a n < |X n ω - mu n|}) =o[atTop] a) :
    TendstoInMeasure P (fun n ω => (X n ω - mu n) / a n) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have h1 : Tendsto (fun n => P.real {ω | ε / 2 * a n < |X n ω - mu n|}) atTop (𝓝 0) :=
    (htail (ε / 2) (half_pos hε)).trans_tendsto ha0
  have h2 : Tendsto (fun n => P {ω | ε / 2 * a n < |X n ω - mu n|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (0 : ℝ≥0∞).toReal from rfl] at h1
    exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).mp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hapos] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_of_pos hn] at hω ⊢
  rw [le_div_iff₀ hn] at hω
  have : ε / 2 * a n < ε * a n := mul_lt_mul_of_pos_right (half_lt_self hε) hn
  linarith

/-- ECON Theorem 10.17.
The bootstrap test of Theorem 10.17 from the population expansion and the tail bound alone: the
bootstrap expansion, its parity, degree bound and coefficient convergence are not needed once
`P(|q̄* − q̄| > ε n⁻¹) = o(n⁻¹)` is assumed. Conclusions: `n(q̄* − q̄) →p 0` and
`P(|T| > q̄*) = α + o(n⁻¹)`. -/
theorem theorem_10_17_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) {Ts : ∀ n, Ω → Ωs n → ℝ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p1 p2 : Polynomial ℝ} (hp1 : ∀ x, p1.eval (-x) = p1.eval x)
    (hp2 : ∀ x, p2.eval (-x) = -p2.eval x)
    (hedge : Hansen_PSE.Ch09.HasEdgeworth (fun n x => P.real {ω | T n ω ≤ x}) p1 p2)
    (htail : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (n : ℝ)⁻¹ <
      |ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - ch10b2_absQuantile P (T n) (1 - α)|})
        =o[atTop] fun n : ℕ => (n : ℝ)⁻¹) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) - ch10b2_absQuantile P (T n) (1 - α)))
      atTop (fun _ => 0) ∧
    (fun n : ℕ => P.real {ω | ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) < |T n ω|} - α)
      =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  set zbar := Hansen_PSE.Ch09.normalQuantile (1 - α / 2) with hzbar
  have hΦz : cdf (gaussianReal 0 1) zbar = 1 - α / 2 :=
    Hansen_PSE.Ch09.cdf_normalQuantile (by linarith) (by linarith)
  have hzpos : 0 < zbar := ch10b2_normalQuantile_pos (by linarith) (by linarith)
  have hφpos : 0 < gaussianPDFReal 0 1 zbar := gaussianPDFReal_pos 0 1 zbar one_ne_zero
  have hf : 0 < 2 * gaussianPDFReal 0 1 zbar := by positivity
  have hF := ch10b2_hasDerivAt_two_cdf_sub_one zbar
  have hFc : 2 * cdf (gaussianReal 0 1) zbar - 1 = 1 - α := by rw [hΦz]; ring
  have hHc : Continuous (fun x => 2 * p2.eval x * gaussianPDFReal 0 1 x) :=
    (continuous_const.mul p2.continuous).mul ch10b2_continuous_stdNormalPDF
  have hU : Ioi (0 : ℝ) ∈ 𝓝 zbar := Ioi_mem_nhds hzpos
  have hS : ∀ n, Measurable (fun ω => |T n ω|) := fun n => (hT n).abs
  have hexpP : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x ∈ Ioi (0 : ℝ),
      |P.real {ω | |T n ω| ≤ x} - (2 * cdf (gaussianReal 0 1) x - 1) -
        (n : ℝ)⁻¹ * (2 * p2.eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹ := by
    intro η hη
    filter_upwards [hedge (η / 2) (half_pos hη)] with n hn x hx
    have := ch10b2_abs_edgeworth P (hT n) hp1 hp2 hn (le_of_lt hx)
    calc _ ≤ 2 * (η / 2 * (n : ℝ)⁻¹) := this
      _ = η * (n : ℝ)⁻¹ := by ring
  have hq : Tendsto (fun n : ℕ => (ch10b2_absQuantile P (T n) (1 - α) - zbar) / (n : ℝ)⁻¹)
      atTop (𝓝 (-(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) /
        (2 * gaussianPDFReal 0 1 zbar))) :=
    ch10b2_exact_quantile (S := fun n ω => |T n ω|) hS hU hf hF hFc hHc.continuousAt
      ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hexpP
  have hval : -(2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) / (2 * gaussianPDFReal 0 1 zbar) =
      -p2.eval zbar := by field_simp
  rw [hval] at hq
  refine ⟨?_, ?_⟩
  · have h := ch10b2_tendstoInMeasure_of_tail (P := P)
      (X := fun n ω => ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α))
      (mu := fun n => ch10b2_absQuantile P (T n) (1 - α))
      ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos htail
    simpa only [ch10b2_div_inv_natCast] using h
  · have htr := ch10b2_transfer (P := P) (S := fun n ω => |T n ω|)
      (d := fun n ω => ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α))
      (m := fun n => ch10b2_absQuantile P (T n) (1 - α)) hS hU hf hF hFc hHc.continuousAt
      ch10b2_inv_natCast_tendsto ch10b2_inv_natCast_pos hexpP hq htail
      (A := fun n => {ω | ch10b2_absQuantile (κ n ω) (Ts n ω) (1 - α) < |T n ω|})
      (fun n ω h => h) (fun n ω h => le_of_lt h)
    have h0 : -(2 * gaussianPDFReal 0 1 zbar * -p2.eval zbar +
        2 * p2.eval zbar * gaussianPDFReal 0 1 zbar) = 0 := by ring
    rw [h0, show (1 : ℝ) - (1 - α) = α by ring] at htr
    exact ch10b2_isLittleO_of_tendsto htr

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Coverage of a one-sided upper interval `(−∞, U]`. If the t-ratio `T = (θ̂ − θ)/s` has expansion
`Φ + n^{-1/2} Q φ + o(n^{-1/2})`, `P(s ≤ 0) = o(n^{-1/2})`, the standardized endpoint
`û = (U − θ̂)/s` is within `ε n^{-1/2}` of a centering `μ_n` except on events of probability
`o(n^{-1/2})`, and `√n(μ_n − z_{1−α}) → r`, then `√n(P(θ ≤ U) − (1 − α)) → (r − Q(z_α))φ(z_α)`. -/
theorem ch10b2_upper_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : ℝ} {θh s : ℕ → Ω → ℝ} (hθh : ∀ n, Measurable (θh n))
    (hs : ∀ n, Measurable (s n))
    (hbad : (fun n : ℕ => P.real {ω | s n ω ≤ 0}) =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {Q : ℝ → ℝ} (hQ : Continuous Q)
    (hT : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | (θh n ω - θ) / s n ω ≤ x} - cdf (gaussianReal 0 1) x -
        (Real.sqrt n)⁻¹ * (Q x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹)
    {U : ℕ → Ω → ℝ} {mu : ℕ → ℝ} {r : ℝ}
    (hmu : Tendsto (fun n : ℕ => (mu n - cdfQuantile (gaussianReal 0 1) (1 - α)) /
      (Real.sqrt n)⁻¹) atTop (𝓝 r))
    (htail : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |(U n ω - θh n ω) / s n ω - mu n|}) =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹) :
    Tendsto (fun n : ℕ => Real.sqrt n * (P.real {ω | θ ≤ U n ω} - (1 - α))) atTop
      (𝓝 ((r - Q (cdfQuantile (gaussianReal 0 1) α)) *
        gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α))) := by
  have hz := ch10b2_cdfQuantile_stdGaussian_one_sub hα0 hα1
  have hΦ : cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) α) = α :=
    cdf_stdGaussian_cdfQuantile hα0 hα1
  have hf : 0 < gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hTm : ∀ n, Measurable (fun ω => (θh n ω - θ) / s n ω) :=
    fun n => ((hθh n).sub_const θ).div (hs n)
  have hm : Tendsto (fun n : ℕ => (-mu n - cdfQuantile (gaussianReal 0 1) α) /
      (Real.sqrt n)⁻¹) atTop (𝓝 (-r)) := by
    refine hmu.neg.congr fun n => ?_
    rw [hz]
    ring
  have htail' : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |-((U n ω - θh n ω) / s n ω) - -mu n|}) =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹ := by
    intro ε hε
    have e : (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
        |-((U n ω - θh n ω) / s n ω) - -mu n|}) = fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
        |(U n ω - θh n ω) / s n ω - mu n|} := by
      funext n
      congr 1
      ext ω
      simp only [mem_ofPred_eq]
      rw [neg_sub_neg, abs_sub_comm]
    rw [e]
    exact htail ε hε
  have htr := ch10b2_transfer_bad (P := P) (S := fun n ω => (θh n ω - θ) / s n ω)
    (d := fun n ω => -((U n ω - θh n ω) / s n ω)) (m := fun n => -mu n)
    (F := fun x => cdf (gaussianReal 0 1) x) (H := fun x => Q x * gaussianPDFReal 0 1 x)
    (U := univ) (A := fun n => {ω | θ ≤ U n ω}) (B := fun n => {ω | s n ω ≤ 0})
    hTm univ_mem hf (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF _) hΦ
    (hQ.mul ch10b2_continuous_stdNormalPDF).continuousAt ch10b2_sqrt_inv_tendsto
    ch10b2_sqrt_inv_pos (fun η hη => (hT η hη).mono fun n hn x _ => hn x) hm htail' hbad
    (fun n ω hb h => by
      simp only [mem_ofPred_eq, not_le] at hb ⊢
      by_contra hc
      push Not at hc
      have e : (θh n ω - θ) / s n ω - -((U n ω - θh n ω) / s n ω) = (U n ω - θ) / s n ω := by
        ring
      have : (U n ω - θ) / s n ω < 0 := div_neg_of_neg_of_pos (by linarith) hb
      linarith)
    (fun n ω hb h => by
      simp only [mem_ofPred_eq, not_le] at hb h
      have e : (θh n ω - θ) / s n ω - -((U n ω - θh n ω) / s n ω) = (U n ω - θ) / s n ω := by
        ring
      have : 0 ≤ (U n ω - θ) / s n ω := div_nonneg (by linarith) hb.le
      linarith)
  have hval : -(gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α) * -r +
      Q (cdfQuantile (gaussianReal 0 1) α) *
        gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α)) =
      (r - Q (cdfQuantile (gaussianReal 0 1) α)) *
        gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α) := by ring
  rw [hval] at htr
  simpa only [ch10b2_div_sqrt_inv] using htr

/-- ECON Result (10.20 accuracy of nonstudentized intervals).
Nonstudentized intervals are first-order accurate only. Hypotheses: (1) the t-ratio
`T = (θ̂ − θ)/s` has expansion `Φ + n^{-1/2} q₁ φ + o(n^{-1/2})`, (2) the root `S = √n(θ̂ − θ)/σ`
has expansion `Φ + n^{-1/2} p₁ φ + o(n^{-1/2})`, (3) `P(s ≤ 0) = o(n^{-1/2})`, and (4) the standardized
percentile and BC endpoints are within `ε n^{-1/2}` of their population analogs (the quantiles of
`S` at the same levels, with `P(θ̂ ≤ θ)` in place of `p*`) except on events of probability
`o(n^{-1/2})`. Then the one-sided upper intervals `C^nb`, `C^pc` and `C^bc` have coverage
`1 − α − n^{-1/2} r(z_α) φ(z_α) + o(n^{-1/2})` with `r = q₁`, `p₁(z_{1−α}) + q₁` and
`p₁(z_{1−α}) − 2p₁(0) + q₁`. For even `p₁` (the book's case), `p₁(z_{1−α}) = p₁(z_α)`. -/
theorem result_10_20_accuracy_nonstudentized_intervals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {κ : ∀ n, Kernel Ω (Ωs n)} {θ σ : ℝ} (hσ : 0 < σ) {θh s : ℕ → Ω → ℝ}
    (hθh : ∀ n, Measurable (θh n)) (hs : ∀ n, Measurable (s n))
    (hbad : (fun n : ℕ => P.real {ω | s n ω ≤ 0}) =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    {θs : ∀ n, Ω → Ωs n → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p₁ q₁ : Polynomial ℝ}
    (hT : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | (θh n ω - θ) / s n ω ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * q₁.eval x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹)
    (hS : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹)
    (htail_pc : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |(cdfQuantile ((κ n ω).map (θs n ω)) (1 - α) - θh n ω) / s n ω -
        cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ) (1 - α)|})
        =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    (htail_bc : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |(cdfQuantile ((κ n ω).map (θs n ω)) (bcLevel (gaussianReal 0 1)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)) -
          θh n ω) / s n ω -
        cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ) (bcLevel (gaussianReal 0 1)
          (cdfQuantile (gaussianReal 0 1) (P.real {ω' | θh n ω' ≤ θ})) (1 - α))|})
        =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹) :
    Tendsto (fun n : ℕ => Real.sqrt n * (P.real {ω | θ ≤ θh n ω +
        s n ω * cdfQuantile (gaussianReal 0 1) (1 - α)} - (1 - α))) atTop
      (𝓝 (-(q₁.eval (cdfQuantile (gaussianReal 0 1) α) *
        gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α)))) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * (P.real {ω | θ ≤
        cdfQuantile ((κ n ω).map (θs n ω)) (1 - α)} - (1 - α))) atTop
      (𝓝 (-((p₁.eval (cdfQuantile (gaussianReal 0 1) (1 - α)) +
          q₁.eval (cdfQuantile (gaussianReal 0 1) α)) *
        gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α)))) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * (P.real {ω | θ ≤
        cdfQuantile ((κ n ω).map (θs n ω)) (bcLevel (gaussianReal 0 1)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω)))
          (1 - α))} - (1 - α))) atTop
      (𝓝 (-((p₁.eval (cdfQuantile (gaussianReal 0 1) (1 - α)) - 2 * p₁.eval 0 +
          q₁.eval (cdfQuantile (gaussianReal 0 1) α)) *
        gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) α)))) := by
  set z1 := cdfQuantile (gaussianReal 0 1) (1 - α) with hz1
  set zα := cdfQuantile (gaussianReal 0 1) α with hzα
  have hΦ1 : cdf (gaussianReal 0 1) z1 = 1 - α :=
    cdf_stdGaussian_cdfQuantile (by linarith) (by linarith)
  have hT' : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | (θh n ω - θ) / s n ω ≤ x} - cdf (gaussianReal 0 1) x -
        (Real.sqrt n)⁻¹ * (q₁.eval x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹ :=
    fun η hη => (hT η hη).mono fun n hn x => by simpa only [ch10b2_one_term] using hn x
  have hS' : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ x} - cdf (gaussianReal 0 1) x -
        (Real.sqrt n)⁻¹ * (p₁.eval x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹ :=
    fun η hη => (hS η hη).mono fun n hn x => by simpa only [ch10b2_one_term] using hn x
  have hSm : ∀ n : ℕ, Measurable fun ω => Real.sqrt n * (θh n ω - θ) / σ :=
    fun n => (measurable_const.mul ((hθh n).sub_const θ)).div_const σ
  have hq₁ : Continuous fun x => q₁.eval x := q₁.continuous
  have hp₁ : Continuous fun x => p₁.eval x := p₁.continuous
  refine ⟨?_, ?_, ?_⟩
  · -- normal-approximation interval
    have htail : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
        |(θh n ω + s n ω * z1 - θh n ω) / s n ω - z1|}) =o[atTop]
          fun n : ℕ => (Real.sqrt n)⁻¹ := by
      intro ε hε
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) hbad
      rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg,
        one_mul]
      refine measureReal_mono (μ := P) fun ω hω => ?_
      simp only [mem_ofPred_eq] at hω ⊢
      by_contra hc
      push Not at hc
      have e : (θh n ω + s n ω * z1 - θh n ω) / s n ω - z1 = 0 := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ z1 hc.ne', sub_self]
      rw [e, abs_zero] at hω
      have : 0 ≤ ε * (Real.sqrt n)⁻¹ := by positivity
      linarith
    have hmu : Tendsto (fun n : ℕ => (z1 - z1) / (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      simp only [sub_self, zero_div]
      exact tendsto_const_nhds
    have h := ch10b2_upper_coverage (U := fun n ω => θh n ω + s n ω * z1) (mu := fun _ => z1)
      hθh hs hbad hα0 hα1 hq₁ hT' hmu htail
    convert h using 2
    ring
  · -- percentile interval
    have hu : Tendsto (fun n : ℕ => ((1 - α) - cdf (gaussianReal 0 1) z1) / (Real.sqrt n)⁻¹)
        atTop (𝓝 (gaussianPDFReal 0 1 z1 * 0)) := by
      rw [hΦ1, mul_zero]
      simp only [sub_self, zero_div]
      exact tendsto_const_nhds
    have hmu := ch10b2_quantile_at_level (S := fun n ω => Real.sqrt n * (θh n ω - θ) / σ)
      (u := fun _ => 1 - α) hSm hp₁ ch10b2_sqrt_inv_tendsto ch10b2_sqrt_inv_pos hS' hu
    have h := ch10b2_upper_coverage
      (U := fun n ω => cdfQuantile ((κ n ω).map (θs n ω)) (1 - α))
      (mu := fun n => cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ) (1 - α))
      hθh hs hbad hα0 hα1 hq₁ hT' hmu htail_pc
    convert h using 2
    ring
  · -- bias-corrected percentile interval
    have hz0 := ch10b2_z0_of_expansion (P := P) hσ hS'
    have hg : Tendsto (fun n : ℕ => (z1 + 2 * cdfQuantile (gaussianReal 0 1)
        (P.real {ω | θh n ω ≤ θ}) - z1) / (Real.sqrt n)⁻¹) atTop (𝓝 (2 * p₁.eval 0)) :=
      (hz0.const_mul 2).congr fun n => by ring
    have hmu := ch10b2_quantile_at_arg (S := fun n ω => Real.sqrt n * (θh n ω - θ) / σ)
      hSm hp₁ ch10b2_sqrt_inv_tendsto ch10b2_sqrt_inv_pos hS' hg
    have h := ch10b2_upper_coverage
      (U := fun n ω => cdfQuantile ((κ n ω).map (θs n ω)) (bcLevel (gaussianReal 0 1)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)))
      (mu := fun n => cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ)
        (bcLevel (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) (P.real {ω' | θh n ω' ≤ θ}))
          (1 - α)))
      hθh hs hbad hα0 hα1 hq₁ hT' hmu htail_bc
    convert h using 2
    ring

/-- ECON Result (10.20 accelerated interval refinement).
`BC_a` refinement in the smooth function model. Hypotheses: (1) the Edgeworth polynomials of
`T = (θ̂ − θ)/s` and `S = √n(θ̂ − θ)/σ` have Hall's forms
`q₁(x) = −b + (2γ + 3β₂)/6 x² + (γ + 3β₂)/6` and `p₁(x) = −b − (γ + 3β₂)/6 (x² − 1)`
(expansions to `o(n^{-1/2})`), (2) `P(s ≤ 0) = o(n^{-1/2})`, and (3) the bootstrap quantile of `T*` is within
`ε n^{-1/2}` of the quantile of `T`, and the standardized `BC_a` endpoint is within `ε n^{-1/2}` of
its population analog (acceleration `n^{-1/2} γ/6`), except on events of probability
`o(n^{-1/2})`. Conclusions: `√n (U^bca − U^pt)/s →p 0`, that is `U^bca − U^pt = o_p(n^{-1})` when
`s = O_p(n^{-1/2})`, and both one-sided upper intervals have coverage `1 − α + o(n^{-1/2})`. -/
theorem result_10_20_accelerated_interval_refinement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {κ : ∀ n, Kernel Ω (Ωs n)} {θ σ : ℝ} (hσ : 0 < σ) {θh s : ℕ → Ω → ℝ}
    (hθh : ∀ n, Measurable (θh n)) (hs : ∀ n, Measurable (s n))
    (hbad : (fun n : ℕ => P.real {ω | s n ω ≤ 0}) =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    {θs Ts : ∀ n, Ω → Ωs n → ℝ} {ah : ℕ → Ω → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {b γ β₂ : ℝ}
    (hT : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | (θh n ω - θ) / s n ω ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * (-b + (2 * γ + 3 * β₂) / 6 * x ^ 2 + (γ + 3 * β₂) / 6) *
          gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹)
    (hS : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * (-b - (γ + 3 * β₂) / 6 * (x ^ 2 - 1)) * gaussianPDFReal 0 1 x)| ≤
          η * (Real.sqrt n)⁻¹)
    (htail_pt : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |cdfQuantile ((κ n ω).map (Ts n ω)) α -
        cdfQuantile (P.map fun ω' => (θh n ω' - θ) / s n ω') α|})
        =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    (htail_bca : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |(cdfQuantile ((κ n ω).map (θs n ω)) (bcaLevel (gaussianReal 0 1) (ah n ω)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)) -
          θh n ω) / s n ω -
        cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ)
          (bcaLevel (gaussianReal 0 1) ((Real.sqrt n)⁻¹ * (γ / 6))
            (cdfQuantile (gaussianReal 0 1) (P.real {ω' | θh n ω' ≤ θ})) (1 - α))|})
        =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      (cdfQuantile ((κ n ω).map (θs n ω)) (bcaLevel (gaussianReal 0 1) (ah n ω)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)) -
        (θh n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) α)) / s n ω) atTop (fun _ => 0) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * (P.real {ω | θ ≤
        cdfQuantile ((κ n ω).map (θs n ω)) (bcaLevel (gaussianReal 0 1) (ah n ω)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω)))
          (1 - α))} - (1 - α))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * (P.real {ω | θ ≤
        θh n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) α} - (1 - α))) atTop (𝓝 0) := by
  set z1 := cdfQuantile (gaussianReal 0 1) (1 - α) with hz1
  set zα := cdfQuantile (gaussianReal 0 1) α with hzα
  have hz : z1 = -zα := ch10b2_cdfQuantile_stdGaussian_one_sub hα0 hα1
  have hΦα : cdf (gaussianReal 0 1) zα = α := cdf_stdGaussian_cdfQuantile hα0 hα1
  set Q₁ : ℝ → ℝ := fun x => -b + (2 * γ + 3 * β₂) / 6 * x ^ 2 + (γ + 3 * β₂) / 6 with hQ₁
  set P₁ : ℝ → ℝ := fun x => -b - (γ + 3 * β₂) / 6 * (x ^ 2 - 1) with hP₁
  have hQc : Continuous Q₁ := by rw [hQ₁]; fun_prop
  have hPc : Continuous P₁ := by rw [hP₁]; fun_prop
  have hT' : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | (θh n ω - θ) / s n ω ≤ x} - cdf (gaussianReal 0 1) x -
        (Real.sqrt n)⁻¹ * (Q₁ x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹ :=
    fun η hη => (hT η hη).mono fun n hn x => by simpa only [ch10b2_one_term] using hn x
  have hS' : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ x} - cdf (gaussianReal 0 1) x -
        (Real.sqrt n)⁻¹ * (P₁ x * gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹ :=
    fun η hη => (hS η hη).mono fun n hn x => by simpa only [ch10b2_one_term] using hn x
  have hSm : ∀ n : ℕ, Measurable fun ω => Real.sqrt n * (θh n ω - θ) / σ :=
    fun n => (measurable_const.mul ((hθh n).sub_const θ)).div_const σ
  have hTm : ∀ n : ℕ, Measurable fun ω => (θh n ω - θ) / s n ω :=
    fun n => ((hθh n).sub_const θ).div (hs n)
  -- the population analog of the `BC_a` endpoint
  have hz0 := ch10b2_z0_of_expansion (P := P) hσ hS'
  have harg := ch10b2_bca_arg_limit (z := z1) (k := γ / 6) ch10b2_sqrt_inv_tendsto
    ch10b2_sqrt_inv_pos hz0
  have hmub := ch10b2_quantile_at_arg (S := fun n ω => Real.sqrt n * (θh n ω - θ) / σ)
    hSm hPc ch10b2_sqrt_inv_tendsto ch10b2_sqrt_inv_pos hS' harg
  -- the population analog of the percentile-t endpoint
  have hu : Tendsto (fun n : ℕ => (α - cdf (gaussianReal 0 1) zα) / (Real.sqrt n)⁻¹)
      atTop (𝓝 (gaussianPDFReal 0 1 zα * 0)) := by
    rw [hΦα, mul_zero]
    simp only [sub_self, zero_div]
    exact tendsto_const_nhds
  have hqT := ch10b2_quantile_at_level (S := fun n ω => (θh n ω - θ) / s n ω)
    (u := fun _ => α) hTm hQc ch10b2_sqrt_inv_tendsto ch10b2_sqrt_inv_pos hT' hu
  have hmup : Tendsto (fun n : ℕ => (-cdfQuantile (P.map fun ω' => (θh n ω' - θ) / s n ω') α -
      z1) / (Real.sqrt n)⁻¹) atTop (𝓝 (Q₁ zα)) := by
    have h := hqT.neg
    rw [zero_sub, neg_neg] at h
    refine h.congr fun n => ?_
    rw [hz]
    ring
  -- the polynomial identity `2 p₁(0) + (γ/6) z² - p₁(z) = q₁(z)`
  have hid : 2 * P₁ 0 + γ / 6 * z1 ^ 2 - P₁ z1 = Q₁ zα := by
    rw [hP₁, hQ₁, hz]
    ring
  rw [hid] at hmub
  -- percentile-t endpoint tail bound in standardized form
  have htail_pt' : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |(θh n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) α - θh n ω) / s n ω -
        -cdfQuantile (P.map fun ω' => (θh n ω' - θ) / s n ω') α|}) =o[atTop]
        fun n : ℕ => (Real.sqrt n)⁻¹ := by
    intro ε hε
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_))
      ((htail_pt ε hε).add hbad)
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg
      (add_nonneg measureReal_nonneg measureReal_nonneg), one_mul]
    refine (measureReal_mono (μ := P) fun ω hω => ?_).trans (measureReal_union_le (μ := P) _ _)
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_cases hb : s n ω ≤ 0
    · exact Or.inr hb
    · left
      push Not at hb
      have e : (θh n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) α - θh n ω) / s n ω -
          -cdfQuantile (P.map fun ω' => (θh n ω' - θ) / s n ω') α =
          -(cdfQuantile ((κ n ω).map (Ts n ω)) α -
            cdfQuantile (P.map fun ω' => (θh n ω' - θ) / s n ω') α) := by
        field_simp
        ring
      rw [e, abs_neg] at hω
      exact hω
  refine ⟨?_, ?_, ?_⟩
  · -- endpoint equivalence
    have h1 := ch10b2_tendstoInMeasure_of_tail ch10b2_sqrt_inv_tendsto ch10b2_sqrt_inv_pos
      htail_bca
    have h2 := tendstoInMeasure_neg_const (ch10b2_tendstoInMeasure_of_tail
      ch10b2_sqrt_inv_tendsto ch10b2_sqrt_inv_pos htail_pt')
    have hmub' : Tendsto (fun n : ℕ => (cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ)
        (bcaLevel (gaussianReal 0 1) ((Real.sqrt n)⁻¹ * (γ / 6))
          (cdfQuantile (gaussianReal 0 1) (P.real {ω' | θh n ω' ≤ θ})) (1 - α)) - z1) /
        (Real.sqrt n)⁻¹) atTop (𝓝 (Q₁ zα)) := hmub
    have h3 := ch10b2_tendstoInMeasure_const_seq P (hmub'.sub hmup)
    rw [sub_self] at h3
    have h := ch10c_tendstoInMeasure_add (ch10c_tendstoInMeasure_add h1 h2) h3
    rw [add_zero, neg_zero, add_zero] at h
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [ch10b2_div_sqrt_inv]
    ring
  · -- `BC_a` coverage
    have h := ch10b2_upper_coverage
      (U := fun n ω => cdfQuantile ((κ n ω).map (θs n ω)) (bcaLevel (gaussianReal 0 1) (ah n ω)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)))
      (mu := fun n => cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ)
          (bcaLevel (gaussianReal 0 1) ((Real.sqrt n)⁻¹ * (γ / 6))
            (cdfQuantile (gaussianReal 0 1) (P.real {ω' | θh n ω' ≤ θ})) (1 - α)))
      hθh hs hbad hα0 hα1 hQc hT' hmub htail_bca
    rw [sub_self, zero_mul] at h
    exact h
  · -- percentile-t coverage
    have h := ch10b2_upper_coverage
      (U := fun n ω => θh n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) α)
      (mu := fun n => -cdfQuantile (P.map fun ω' => (θh n ω' - θ) / s n ω') α)
      hθh hs hbad hα0 hα1 hQc hT' hmup htail_pt'
    rw [sub_self, zero_mul] at h
    exact h

/-- ECON Result (10.20 accelerated interval refinement).
From the standardized endpoint form to the unscaled one: if `√n D_n / s_n →p 0`,
`√n s_n →p c` and `P(s_n ≤ 0) = o(n^{-1/2})`, then `n D_n →p 0`, that is `D_n = o_p(n⁻¹)`. -/
theorem result_10_20_accelerated_interval_refinement_unscale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s D : ℕ → Ω → ℝ} {c : ℝ}
    (hbad : (fun n : ℕ => P.real {ω | s n ω ≤ 0}) =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    (hsn : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * s n ω) atTop (fun _ => c))
    (hD : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * D n ω / s n ω) atTop
      (fun _ => 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * D n ω) atTop (fun _ => 0) := by
  have hprod := ch10c_tendstoInMeasure_mul hD hsn
  rw [zero_mul] at hprod
  have hb0 : Tendsto (fun n : ℕ => P {ω | s n ω ≤ 0}) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => P.real {ω | s n ω ≤ 0}) atTop (𝓝 0) :=
      hbad.trans_tendsto ch10b2_sqrt_inv_tendsto
    rw [show (0 : ℝ) = (0 : ℝ≥0∞).toReal from rfl] at h1
    exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).mp h1
  rw [tendstoInMeasure_iff_dist] at hprod ⊢
  intro ε hε
  have hsum := (hprod ε hε).add hb0
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_cases hs : s n ω ≤ 0
  · exact Or.inr hs
  · left
    push Not at hs
    have e : Real.sqrt n * D n ω / s n ω * (Real.sqrt n * s n ω) =
        (Real.sqrt n * Real.sqrt n) * D n ω := by
      field_simp
    rw [e, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact hω

/-- ECON Result (10.20 accelerated interval refinement).
The `BC_a` endpoint equals the percentile-t endpoint up to `o_p(n⁻¹)`, in unscaled form, under the
hypotheses of `result_10_20_accelerated_interval_refinement` plus `√n s →p c`:
`n (U^bca − U^pt) →p 0`. -/
theorem result_10_20_accelerated_interval_refinement_op {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {κ : ∀ n, Kernel Ω (Ωs n)} {θ σ : ℝ} (hσ : 0 < σ) {θh s : ℕ → Ω → ℝ}
    (hθh : ∀ n, Measurable (θh n)) (hs : ∀ n, Measurable (s n))
    (hbad : (fun n : ℕ => P.real {ω | s n ω ≤ 0}) =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    {θs Ts : ∀ n, Ω → Ωs n → ℝ} {ah : ℕ → Ω → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {b γ β₂ : ℝ}
    (hT : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | (θh n ω - θ) / s n ω ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * (-b + (2 * γ + 3 * β₂) / 6 * x ^ 2 + (γ + 3 * β₂) / 6) *
          gaussianPDFReal 0 1 x)| ≤ η * (Real.sqrt n)⁻¹)
    (hS : ∀ η, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x,
      |P.real {ω | Real.sqrt n * (θh n ω - θ) / σ ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt n)⁻¹ * (-b - (γ + 3 * β₂) / 6 * (x ^ 2 - 1)) * gaussianPDFReal 0 1 x)| ≤
          η * (Real.sqrt n)⁻¹)
    (htail_pt : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |cdfQuantile ((κ n ω).map (Ts n ω)) α -
        cdfQuantile (P.map fun ω' => (θh n ω' - θ) / s n ω') α|})
        =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    (htail_bca : ∀ ε, 0 < ε → (fun n : ℕ => P.real {ω | ε * (Real.sqrt n)⁻¹ <
      |(cdfQuantile ((κ n ω).map (θs n ω)) (bcaLevel (gaussianReal 0 1) (ah n ω)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)) -
          θh n ω) / s n ω -
        cdfQuantile (P.map fun ω' => Real.sqrt n * (θh n ω' - θ) / σ)
          (bcaLevel (gaussianReal 0 1) ((Real.sqrt n)⁻¹ * (γ / 6))
            (cdfQuantile (gaussianReal 0 1) (P.real {ω' | θh n ω' ≤ θ})) (1 - α))|})
        =o[atTop] fun n : ℕ => (Real.sqrt n)⁻¹)
    {c : ℝ} (hsn : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * s n ω) atTop (fun _ => c)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) *
      (cdfQuantile ((κ n ω).map (θs n ω)) (bcaLevel (gaussianReal 0 1) (ah n ω)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)) -
        (θh n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) α))) atTop (fun _ => 0) :=
  result_10_20_accelerated_interval_refinement_unscale
    (D := fun n ω => cdfQuantile ((κ n ω).map (θs n ω)) (bcaLevel (gaussianReal 0 1) (ah n ω)
          (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θh n ω))) (1 - α)) -
        (θh n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) α))
    hbad hsn (result_10_20_accelerated_interval_refinement hσ hθh hs hbad hα0 hα1 hT hS
      htail_pt htail_bca).1

/-- ECON Theorem 10.16.
Random thresholds: if `P(S_n ≤ x) → F(x)` for every `x`, `F` is continuous at `q` and
`D_n →p q`, then `P(D_n < S_n) → 1 − F(q)`. -/
theorem ch10b2_tendsto_measureReal_lt_random {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S D : ℕ → Ω → ℝ} (hS : ∀ n, AEMeasurable (S n) P)
    {F : ℝ → ℝ} {q : ℝ} (hF : ContinuousAt F q)
    (hcdf : ∀ x, Tendsto (fun n => P.real {ω | S n ω ≤ x}) atTop (𝓝 (F x)))
    (hD : TendstoInMeasure P D atTop (fun _ => q)) :
    Tendsto (fun n => P.real {ω | D n ω < S n ω}) atTop (𝓝 (1 - F q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp hF (ε / 4) (by positivity)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hlo : |F (q - δ / 2) - F q| < ε / 4 := by
    have h := hFδ (x := q - δ / 2) (by
      rw [Real.dist_eq, show q - δ / 2 - q = -(δ / 2) by ring, abs_neg, abs_of_pos hδ2]
      linarith)
    rwa [Real.dist_eq] at h
  have hhi : |F (q + δ / 2) - F q| < ε / 4 := by
    have h := hFδ (x := q + δ / 2) (by
      rw [Real.dist_eq, show q + δ / 2 - q = δ / 2 by ring, abs_of_pos hδ2]
      linarith)
    rwa [Real.dist_eq] at h
  have hbad : Tendsto (fun n => P.real {ω | δ / 2 ≤ dist (D n ω) q}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_dist.mp hD) (δ / 2) hδ2
  filter_upwards [Metric.tendsto_nhds.mp hbad (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp (hcdf (q - δ / 2)) (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp (hcdf (q + δ / 2)) (ε / 4) (by positivity)] with n h1 h2 h3
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at h1
  have hc : ∀ x, P.real {ω | x < S n ω} = 1 - P.real {ω | S n ω ≤ x} := by
    intro x
    have e : {ω | x < S n ω} = {ω | S n ω ≤ x}ᶜ := by
      ext ω
      simp
    rw [e, probReal_compl_eq_one_sub₀ (nullMeasurableSet_le (hS n) aemeasurable_const)]
  have up : P.real {ω | D n ω < S n ω} ≤
      P.real {ω | q - δ / 2 < S n ω} + P.real {ω | δ / 2 ≤ dist (D n ω) q} := by
    refine (measureReal_mono (μ := P) fun ω hω => ?_).trans (measureReal_union_le (μ := P) _ _)
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_cases hb : δ / 2 ≤ dist (D n ω) q
    · exact Or.inr hb
    · left
      push Not at hb
      rw [Real.dist_eq, abs_lt] at hb
      linarith [hb.1]
  have lo : P.real {ω | q + δ / 2 < S n ω} ≤
      P.real {ω | D n ω < S n ω} + P.real {ω | δ / 2 ≤ dist (D n ω) q} := by
    refine (measureReal_mono (μ := P) fun ω hω => ?_).trans (measureReal_union_le (μ := P) _ _)
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_cases hb : δ / 2 ≤ dist (D n ω) q
    · exact Or.inr hb
    · left
      push Not at hb
      rw [Real.dist_eq, abs_lt] at hb
      linarith [hb.2]
  rw [hc] at up lo
  rw [abs_lt] at h2 h3 hlo hhi ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, hlo.1, hlo.2, hhi.1, hhi.2]

/-- ECON Theorem 10.16.
Left limits in probability: a quantity sandwiched between `G_n(y − δ)` for every `δ > 0`
and `G_n(y)`, where `G_n(x) →p F(x)` and `F` is continuous at `y`, converges in probability to
`F(y)`. -/
theorem ch10b2_tendstoInMeasure_left_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℕ → Ω → ℝ → ℝ} {L : ℕ → Ω → ℝ} {F : ℝ → ℝ} {y : ℝ} (hF : ContinuousAt F y)
    (hG : ∀ x, TendstoInMeasure P (fun n ω => G n ω x) atTop (fun _ => F x))
    (hlow : ∀ δ, 0 < δ → ∀ n ω, G n ω (y - δ) ≤ L n ω) (hup : ∀ n ω, L n ω ≤ G n ω y) :
    TendstoInMeasure P L atTop (fun _ => F y) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp hF (ε / 2) (half_pos hε)
  have hd : |F (y - δ / 2) - F y| < ε / 2 := by
    have h := hFδ (x := y - δ / 2) (by
      rw [Real.dist_eq, show y - δ / 2 - y = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
      linarith)
    rwa [Real.dist_eq] at h
  have h1 := (tendstoInMeasure_iff_dist.mp (hG (y - δ / 2))) (ε / 2) (half_pos hε)
  have h2 := (tendstoInMeasure_iff_dist.mp (hG y)) (ε / 2) (half_pos hε)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, Real.dist_eq, mem_union] at hω ⊢
  have l1 := hlow (δ / 2) (half_pos hδ) n ω
  have u1 := hup n ω
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  rw [abs_lt] at c1 c2 hd
  rcases le_abs'.mp hω with h | h <;> linarith [c1.1, c1.2, c2.1, c2.2, hd.1, hd.2]

/-- ECON Theorem 10.16.
`ν(|Z| ≤ x) = ν(Z ≤ x) − ν(Z < −x)` for `x ≥ 0`. -/
theorem ch10b2_measureReal_abs_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {Z : α → ℝ} (hZ : Measurable Z) {x : ℝ} (hx : 0 ≤ x) :
    ν.real {ω | |Z ω| ≤ x} = ν.real {ω | Z ω ≤ x} - ν.real {ω | Z ω < -x} := by
  have hset : {ω | |Z ω| ≤ x} = {ω | Z ω ≤ x} \ {ω | Z ω < -x} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_lt, abs_le]
    tauto
  have hsub : {ω | Z ω < -x} ⊆ {ω | Z ω ≤ x} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    linarith
  rw [hset, measureReal_sdiff hsub (measurableSet_lt hZ measurable_const)]

/-- ECON Theorem 10.16.
The law of `|ξ|` has no atoms when the law of `ξ` has none. -/
theorem ch10b2_measure_abs_singleton {μ : Measure ℝ} (hμ : ∀ x, μ {x} = 0) (x : ℝ) :
    (μ.map fun y => |y|) {x} = 0 := by
  rw [Measure.map_apply measurable_abs (measurableSet_singleton x)]
  refine le_antisymm ((measure_mono fun y hy => ?_).trans
    ((measure_union_le {x} {-x}).trans (by rw [hμ, hμ, add_zero]))) zero_le
  simp only [mem_preimage, mem_singleton_iff] at hy
  simp only [mem_union, mem_singleton_iff]
  rcases abs_choice y with h | h
  · left
    rw [← hy, h]
  · right
    rw [← hy, h, neg_neg]

/-- ECON Theorem 10.16.
Bootstrap continuous mapping for the absolute value: `T* →d* ξ` with `ξ` continuous gives
`|T*| →d* |ξ|`. -/
theorem ch10b2_tendstoInDistStar_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {Ts : ∀ n, Ω → Ωs n → ℝ} (hTs : ∀ n ω, Measurable (Ts n ω))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (h : TendstoInDistStar P κ Ts μ) :
    TendstoInDistStar P κ (fun n ω s => |Ts n ω s|) (μ.map fun y => |y|) := by
  intro x _
  have hFc : Continuous (cdf μ) := continuous_cdf_of_measure_singleton μ hμ
  have hG : ∀ y, TendstoInMeasure P (fun n ω => (κ n ω).real {s | Ts n ω s ≤ y}) atTop
      (fun _ => cdf μ y) := by
    intro y
    rw [cdf_eq_real]
    exact h y (hμ y)
  have hmap : (μ.map fun y => |y|).real (Iic x) = μ.real {y | |y| ≤ x} := by
    rw [map_measureReal_apply measurable_abs measurableSet_Iic]
    rfl
  rcases lt_or_ge x 0 with hx | hx
  · have h1 : {y : ℝ | |y| ≤ x} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hx (abs_nonneg _)
    have h2 : ∀ n ω, {s | |Ts n ω s| ≤ x} = ∅ := by
      intro n ω
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hx (abs_nonneg _)
    rw [hmap, h1, measureReal_empty]
    simp only [h2, measureReal_empty]
    exact tendstoInMeasure_const_self P 0
  · have hL : TendstoInMeasure P (fun n ω => (κ n ω).real {s | Ts n ω s < -x}) atTop
        (fun _ => cdf μ (-x)) :=
      ch10b2_tendstoInMeasure_left_limit hFc.continuousAt hG
        (fun δ hδ n ω => measureReal_mono (μ := κ n ω) fun s hs => by
          simp only [mem_ofPred_eq] at hs ⊢
          linarith)
        (fun n ω => measureReal_mono (μ := κ n ω) fun s hs => by
          simp only [mem_ofPred_eq] at hs ⊢
          linarith)
    have hsum := ch10c_tendstoInMeasure_add (hG x) (tendstoInMeasure_neg_const hL)
    have hv : (μ.map fun y => |y|).real (Iic x) = cdf μ x + -cdf μ (-x) := by
      rw [hmap, ch10b2_measureReal_abs_le μ (Z := fun y => y) measurable_id hx, cdf_eq_real,
        ← measureReal_Iio_eq_cdf μ (hμ _)]
      rfl
    rw [hv]
    refine hsum.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only
    rw [ch10b2_measureReal_abs_le (κ n ω) (hTs n ω) hx]
    ring

/-- ECON Theorem 10.16.
Asymptotic validity of the bootstrap t-test. Assume (10.30) `T →d ξ` under `H₀` and (10.31)
`T* →d* ξ`, with `ξ` continuous and `F_{|ξ|}` strictly increasing at its `1 − α` quantile `q`.
With ideal bootstrap quantiles, `q*_{1−α} →p q` and `P(|T| > q*_{1−α}) → α`. -/
theorem theorem_10_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {T : ℕ → Ω → ℝ} {Ts : ∀ n, Ω → Ωs n → ℝ}
    (hTs : ∀ n ω, Measurable (Ts n ω)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : ∀ x, μ {x} = 0)
    (h1030 : TendstoInDistribution T atTop id (fun _ => P) μ)
    (h1031 : TendstoInDistStar P κ Ts μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hstrict : StatLean.HypothesisTesting.StrictIncAt (cdf (μ.map fun y => |y|))
      (cdfQuantile (μ.map fun y => |y|) (1 - α))) :
    TendstoInMeasure P (fun n ω => cdfQuantile ((κ n ω).map fun s => |Ts n ω s|) (1 - α))
      atTop (fun _ => cdfQuantile (μ.map fun y => |y|) (1 - α)) ∧
    Tendsto (fun n => P.real {ω | cdfQuantile ((κ n ω).map fun s => |Ts n ω s|) (1 - α) <
      |T n ω|}) atTop (𝓝 α) := by
  have habs := ch10b2_measure_abs_singleton hμ_cont
  have hq := tendstoInMeasure_bootQuantile (Zs := fun n ω s => |Ts n ω s|)
    (fun n ω => (hTs n ω).abs) habs (ch10b2_tendstoInDistStar_abs hTs hμ_cont h1031)
    (by linarith) (by linarith) hstrict
  refine ⟨hq, ?_⟩
  have hD : TendstoInDistribution (fun n => (fun y : ℝ => |y|) ∘ T n) atTop id (fun _ => P)
      (μ.map fun y => |y|) :=
    tendstoInDistribution_of_map_eq (h1030.continuous_comp continuous_abs) aemeasurable_id
      (by rw [Measure.map_id]; rfl)
  have hcdf : ∀ x, Tendsto (fun n => P.real {ω | |T n ω| ≤ x}) atTop
      (𝓝 (cdf (μ.map fun y => |y|) x)) := fun x =>
    tendsto_measureReal_le_of_tendstoInDistribution hD (habs x)
  have hF := continuous_cdf_of_measure_singleton (μ.map fun y => |y|) habs
  have h := ch10b2_tendsto_measureReal_lt_random (S := fun n ω => |T n ω|)
    (fun n => continuous_abs.measurable.comp_aemeasurable (h1030.forall_aemeasurable n))
    hF.continuousAt hcdf hq
  rw [cdf_cdfQuantile_of_measure_singleton _ (by linarith) (by linarith) (habs _),
    sub_sub_cancel] at h
  exact h

/-- ECON Theorem 10.16.
Asymptotic size of the bootstrap t-test without the strict-increase hypothesis, which is needed
only for `q*_{1−α} →p q_{1−α}`: if (10.30) `T →d ξ` and (10.31) `T* →d* ξ` with `ξ` continuous,
then `P(|T| > q*_{1−α}) → α` (ideal bootstrap quantiles). -/
theorem theorem_10_16_size {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {T : ℕ → Ω → ℝ} {Ts : ∀ n, Ω → Ωs n → ℝ}
    (hTs : ∀ n ω, Measurable (Ts n ω)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : ∀ x, μ {x} = 0)
    (h1030 : TendstoInDistribution T atTop id (fun _ => P) μ)
    (h1031 : TendstoInDistStar P κ Ts μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | cdfQuantile ((κ n ω).map fun s => |Ts n ω s|) (1 - α) <
      |T n ω|}) atTop (𝓝 α) := by
  set ν : Measure ℝ := μ.map fun y => |y| with hν
  have habs : ∀ x, ν {x} = 0 := ch10b2_measure_abs_singleton hμ_cont
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_abs.aemeasurable).mpr inferInstance
  have hFc : Continuous (cdf ν) := continuous_cdf_of_measure_singleton ν habs
  have hstar := ch10b2_tendstoInDistStar_abs hTs hμ_cont h1031
  have hG : ∀ y, TendstoInMeasure P (fun n ω => cdf ((κ n ω).map fun s => |Ts n ω s|) y) atTop
      (fun _ => cdf ν y) := by
    intro y
    have h := hstar y (habs y)
    rw [← cdf_eq_real] at h
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    exact (ch10b2_cdf_map (κ n ω) (hTs n ω).abs y).symm
  have hD : TendstoInDistribution (fun n => (fun y : ℝ => |y|) ∘ T n) atTop id (fun _ => P) ν :=
    tendstoInDistribution_of_map_eq (h1030.continuous_comp continuous_abs) aemeasurable_id
      (by rw [Measure.map_id]; rfl)
  have hcdf : ∀ y, Tendsto (fun n => P.real {ω | |T n ω| ≤ y}) atTop (𝓝 (cdf ν y)) := fun y =>
    tendsto_measureReal_le_of_tendstoInDistribution hD (habs y)
  have hgt : ∀ y, Tendsto (fun n => P.real {ω | y < |T n ω|}) atTop (𝓝 (1 - cdf ν y)) :=
    fun y => ch10b2_tendsto_measureReal_lt_random (S := fun n ω => |T n ω|)
      (D := fun _ _ => y)
      (fun n => continuous_abs.measurable.comp_aemeasurable (h1030.forall_aemeasurable n))
      hFc.continuousAt hcdf (ch10b2_tendstoInMeasure_const_seq P (x := fun _ => y)
        tendsto_const_nhds)
  set Dq : ℕ → Ω → ℝ := fun n ω => cdfQuantile ((κ n ω).map fun s => |Ts n ω s|) (1 - α)
    with hDq
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e : ℝ := min (ε / 4) (min (α / 2) ((1 - α) / 2)) with he
  have hepos : 0 < e := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ (1 - α) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hvl : 0 < 1 - α - e := by linarith
  have hvh : 1 - α + e < 1 := by linarith
  obtain ⟨m, hm⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hvl)).exists
  obtain ⟨M, hM1, hM2⟩ := (((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hvh)).and
    (eventually_ge_atTop m)).exists
  obtain ⟨xl, -, hxl⟩ := intermediate_value_Icc hM2 hFc.continuousOn
    (show 1 - α - e ∈ Icc (cdf ν m) (cdf ν M) from ⟨hm.le, by linarith⟩)
  obtain ⟨xh, -, hxh⟩ := intermediate_value_Icc hM2 hFc.continuousOn
    (show 1 - α + e ∈ Icc (cdf ν m) (cdf ν M) from ⟨by linarith, hM1.le⟩)
  set B : ℕ → Set Ω := fun n =>
    {ω | e ≤ dist (cdf ((κ n ω).map fun s => |Ts n ω s|) xl) (cdf ν xl)} ∪
    {ω | e ≤ dist (cdf ((κ n ω).map fun s => |Ts n ω s|) xh) (cdf ν xh)} with hB
  have hBt : Tendsto (fun n => P.real (B n)) atTop (𝓝 0) := by
    have h1 := (tendstoInMeasure_iff_measureReal_dist.mp (hG xl)) e hepos
    have h2 := (tendstoInMeasure_iff_measureReal_dist.mp (hG xh)) e hepos
    have hs := h1.add h2
    rw [add_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => measureReal_nonneg) (fun n => measureReal_union_le _ _)
  have hbr : ∀ n ω, ω ∉ B n → xl ≤ Dq n ω ∧ Dq n ω ≤ xh := by
    intro n ω hω
    simp only [hB, mem_union, mem_ofPred_eq, not_or, not_le, Real.dist_eq] at hω
    obtain ⟨h1, h2⟩ := hω
    rw [abs_lt] at h1 h2
    exact ch10b2_cdfQuantile_bracket _ (by linarith [h1.2]) (by linarith [h2.1])
  have hup : ∀ n, P.real {ω | Dq n ω < |T n ω|} ≤
      P.real {ω | xl < |T n ω|} + P.real (B n) := by
    intro n
    refine (measureReal_mono (μ := P) fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [mem_ofPred_eq] at hω
    by_cases hb : ω ∈ B n
    · exact Or.inr hb
    · left
      simp only [mem_ofPred_eq]
      linarith [(hbr n ω hb).1]
  have hlo : ∀ n, P.real {ω | xh < |T n ω|} ≤
      P.real {ω | Dq n ω < |T n ω|} + P.real (B n) := by
    intro n
    refine (measureReal_mono (μ := P) fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [mem_ofPred_eq] at hω
    by_cases hb : ω ∈ B n
    · exact Or.inr hb
    · left
      simp only [mem_ofPred_eq]
      linarith [(hbr n ω hb).2]
  have hq4 : 0 < ε / 4 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (hgt xl) (ε / 4) hq4,
    Metric.tendsto_nhds.mp (hgt xh) (ε / 4) hq4, Metric.tendsto_nhds.mp hBt (ε / 4) hq4]
    with n h1 h2 h3
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at h3
  rw [hxl] at h1
  rw [hxh] at h2
  rw [abs_lt] at h1 h2 ⊢
  have u := hup n
  have l := hlo n
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Hansen_METRICS.Ch10
