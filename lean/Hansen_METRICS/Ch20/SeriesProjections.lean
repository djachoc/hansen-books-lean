import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Probability.Kernel.CondDistrib

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal Polynomial

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.8 Stone-Weierstrass Theorem). A continuous function on a compact
real support has a uniform approximation by a finite sum of powers. -/
theorem result_20_8_stone_weierstrass_theorem (S : Set ℝ) (hS : IsCompact S)
    (m : C(S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (β : Fin K → ℝ), ∀ x : S,
      |m x - ∑ j, β j * (x : ℝ)^(j : ℕ)| ≤ ε := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polynomialFunctions S) (polynomialFunctions_separatesPoints S) (m : S → ℝ)
    m.continuous ε hε
  have hgR : (g : C(S, ℝ)) ∈ (polynomialFunctions S : Set C(S, ℝ)) := g.property
  rw [polynomialFunctions_coe] at hgR
  obtain ⟨p, hp⟩ := hgR
  change p.toContinuousMapOn S = (g : C(S, ℝ)) at hp
  refine ⟨p.natDegree + 1, fun j => p.coeff j, fun x => ?_⟩
  have hEval : (∑ j : Fin (p.natDegree + 1), p.coeff j * (x : ℝ)^(j : ℕ)) = p.eval (x : ℝ) := by
    rw [Polynomial.eval_eq_sum_range]
    simpa only [mul_comm] using Fin.sum_univ_eq_sum_range
      (fun j => p.coeff j * (x : ℝ)^j) (p.natDegree + 1)
  rw [hEval, abs_sub_comm]
  have h := hg x
  rw [← hp] at h
  exact h.le

/-- ECON Proposition 20.1. A linear conditional expectation operator identifies a
candidate from its conditional mean exactly when its admissible function space is complete. -/
theorem proposition_20_1 {M L : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup L] [Module ℝ L] (T : M →ₗ[ℝ] L) (m : M) (μ : L) (hm : T m = μ) :
    (∀ u : M, T u = μ → u = m) ↔ LinearMap.ker T = ⊥ := by
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro d hd
    change T d = 0 at hd
    have hsum : T (m + d) = μ := by simp [hm, hd]
    have heq := h (m+d) hsum
    have hz : d = 0 := by
      have heq' := congrArg (fun x => x - m) heq
      simpa [add_sub_cancel_left] using heq'
    simpa only [Submodule.mem_bot] using hz
  · intro h u hu
    apply (LinearMap.ker_eq_bot.1 h)
    exact hu.trans hm.symm

/-- ECON Assumption 20.1. Population Gram matrix of the chosen coordinates. -/
def seriesGram {S : Type*} [MeasurableSpace S] {k : ℕ}
    (P : Measure S) (X : S → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun j l => ∫ x, X x j * X x l ∂P

/-- ECON Assumption 20.1. Whitening by the positive square root of the population
Gram matrix expresses the series basis in orthonormal coordinates. -/
def whitenedSeries {S : Type*} [MeasurableSpace S] {k : ℕ}
    (P : Measure S) (X : S → Fin k → ℝ) (x : S) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((CFC.sqrt (seriesGram P X))⁻¹ *ᵥ X x)

/-- ECON Assumption 20.1. The leverage envelope is the supremum of the Euclidean
lengths of the whitened basis on the support. -/
def seriesEnvelope {S : Type*} [MeasurableSpace S] {k : ℕ}
    (P : Measure S) (X : S → Fin k → ℝ) : ℝ :=
  sSup (range fun x => ‖whitenedSeries P X x‖)

/-- ECON Assumption 20.1. The basis has positive definite population Gram matrices,
and the leverage envelope and series length obey the logarithmic rate. -/
structure Assumption20_1 {S : Type*} [MeasurableSpace S]
    (P : Measure S) (k : ℕ → ℕ) (X : (d : ℕ) → S → Fin d → ℝ) : Prop where
  positiveGram : ∀ d, (seriesGram P (X d)).PosDef
  bddAbove_whitened : ∀ d, BddAbove (range fun x => ‖whitenedSeries P (X d) x‖)
  dimension : Tendsto k atTop atTop
  leverageRate : Tendsto (fun (n : ℕ) =>
    (seriesEnvelope P (X (k n)))^2 * Real.log (k n : ℝ) / n) atTop (𝓝 0)

/-- ECON Assumption 20.2. The conditional second moment of the structural error,
expressed using the conditional law so moment tails also make sense before finiteness. -/
def errorSecondMoment {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → ℝ) (X : Ω → S) (x : S) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (y^2) ∂condDistrib e X P x

/-- ECON Assumption 20.2. Uniform integrability of the conditional squared error,
a positive lower bound on its conditional second moment, and the leverage-bias rate. -/
structure Assumption20_2 {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → ℝ) (X : Ω → S)
    (k : ℕ → ℕ) (ζ δ : ℕ → ℝ) : Prop where
  uniformTails : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂(P.map X),
    (∫⁻ y, (if B < y^2 then ENNReal.ofReal (y^2) else 0) ∂condDistrib e X P x) ≤ ENNReal.ofReal ε
  positiveVariance : ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂(P.map X), ENNReal.ofReal b ≤ errorSecondMoment P e X x
  leverageBias : Tendsto (fun n => ζ (k n) * δ (k n)) atTop (𝓝 0)

/-- ECON Assumption 20.2. Uniform conditional integrability gives an upper bound
on conditional second moments by splitting the squared error at a common threshold. -/
theorem Assumption20_2.uniform_upper_bound {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ} {X : Ω → S}
    {k : ℕ → ℕ} {ζ δ : ℕ → ℝ} (h : Assumption20_2 P e X k ζ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂(P.map X), errorSecondMoment P e X x ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, htail⟩ := h.uniformTails 1 zero_lt_one
  refine ⟨B+1, by linarith, ?_⟩
  filter_upwards [htail] with x hx
  have hpt (y : ℝ) : ENNReal.ofReal (y^2) ≤ ENNReal.ofReal B +
      (if B < y^2 then ENNReal.ofReal (y^2) else 0) := by
    split_ifs with h
    · exact le_add_of_nonneg_left bot_le
    · simpa only [add_zero] using ENNReal.ofReal_le_ofReal (le_of_not_gt h)
  unfold errorSecondMoment
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal B + (if B < y^2 then ENNReal.ofReal (y^2) else 0)
          ∂condDistrib e X P x := lintegral_mono hpt
    _ = ENNReal.ofReal B + (∫⁻ y, (if B < y^2 then ENNReal.ofReal (y^2) else 0)
          ∂condDistrib e X P x) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (B+1) := by
      rw [ENNReal.ofReal_add hB zero_le_one]
      exact add_le_add_right hx _

/-- ECON Theorem 20.2. A linear predictor in the series sieve. -/
def seriesPredictor {S : Type*} {k : ℕ} (X : S → Fin k → ℝ) (b : Fin k → ℝ) (x : S) : ℝ :=
  ∑ j, X x j * b j

/-- ECON Theorem 20.2. The population coefficient solves the series normal equations. -/
def seriesCoefficient {S : Type*} [MeasurableSpace S] {k : ℕ}
    (P : Measure S) (X : S → Fin k → ℝ) (m : S → ℝ) : Fin k → ℝ :=
  (seriesGram P X)⁻¹ *ᵥ (fun j => ∫ x, X x j * m x ∂P)

/-- ECON Theorem 20.2. Population residual of the least-squares approximation. -/
def seriesResidual {S : Type*} [MeasurableSpace S] {k : ℕ}
    (P : Measure S) (X : S → Fin k → ℝ) (m : S → ℝ) : S → ℝ :=
  m - seriesPredictor X (seriesCoefficient P X m)

/-- ECON Theorem 20.2. The population approximation error measured in the quadratic norm. -/
def seriesL2Error {S : Type*} [MeasurableSpace S] {k : ℕ}
    (P : Measure S) (X : S → Fin k → ℝ) (m : S → ℝ) : ℝ :=
  Real.sqrt (∫ x, (seriesResidual P X m x)^2 ∂P)

/-- ECON Theorem 20.2. The least achievable uniform error on the support.
The extended-value convention includes an unbounded target function. -/
def seriesUniformError {S : Type*} {k : ℕ}
    (X : S → Fin k → ℝ) (m : S → ℝ) : ℝ≥0∞ :=
  ⨅ b : Fin k → ℝ, ⨆ x : S, ENNReal.ofReal |m x - seriesPredictor X b x|

private theorem predictor_memLp {S : Type*} [MeasurableSpace S] {P : Measure S} {k : ℕ}
    {X : S → Fin k → ℝ} (hX : ∀ j, MemLp (fun x => X x j) 2 P) (b : Fin k → ℝ) :
    MemLp (seriesPredictor X b) 2 P := by
  unfold seriesPredictor
  exact memLp_finsetSum Finset.univ (fun j _ => (hX j).mul_const (b j))

private theorem memLp_integrable_sq {S : Type*} [MeasurableSpace S] {P : Measure S}
    {f : S → ℝ} (hf : MemLp f 2 P) : Integrable (fun x => (f x)^2) P := by
  simp only [pow_two]
  exact (hf.integrable_mul hf : Integrable (fun x => f x * f x) P)

private theorem predictor_normal_residual {S : Type*} [MeasurableSpace S]
    {P : Measure S} {k : ℕ} {X : S → Fin k → ℝ} {m : S → ℝ}
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hm : MemLp m 2 P)
    (hQ : (seriesGram P X).PosDef) (j : Fin k) :
    ∫ x, X x j * seriesResidual P X m x ∂P = 0 := by
  let b := seriesCoefficient P X m
  let r := seriesPredictor X b
  let Q := seriesGram P X
  let c := fun j : Fin k => ∫ x, X x j * m x ∂P
  have hQr : Q *ᵥ b = c := by
    change Q *ᵥ (Q⁻¹ *ᵥ c) = c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit),
      Matrix.one_mulVec]
  have hI₁ : Integrable (fun x => X x j * m x) P := (hX j).integrable_mul hm
  have hI₂ : Integrable (fun x => X x j * r x) P := (hX j).integrable_mul (predictor_memLp hX b)
  have hI (l : Fin k) : Integrable (fun x => (X x j * X x l) * b l) P :=
    ((hX j).integrable_mul (hX l)).mul_const _
  have hCalc : (∫ x, X x j * r x ∂P) = (Q *ᵥ b) j := by
    have hEq (x : S) : X x j * r x = ∑ l, (X x j * X x l) * b l := by
      unfold r seriesPredictor
      simp only [Finset.mul_sum, mul_assoc]
    simp_rw [hEq]
    rw [integral_finsetSum _ (fun l _ => hI l)]
    simp only [integral_mul_const, Matrix.mulVec, dotProduct, Q, seriesGram]
  change ∫ x, X x j * (m x - r x) ∂P = _
  simp_rw [mul_sub]
  rw [integral_sub hI₁ hI₂, hCalc, hQr]
  exact sub_self _

/-- ECON Theorem 20.6. The population series residual has zero cross moment
with each original basis coordinate. -/
theorem series_population_residual_orthogonal {S : Type*} [MeasurableSpace S]
    {P : Measure S} {k : ℕ} {X : S → Fin k → ℝ} {m : S → ℝ}
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hm : MemLp m 2 P)
    (hQ : (seriesGram P X).PosDef) (j : Fin k) :
    ∫ x, X x j * seriesResidual P X m x ∂P = 0 :=
  predictor_normal_residual hX hm hQ j

/-- ECON Theorem 20.2. The population series prediction error is orthogonal to
the sieve, so its squared prediction error is the minimum over all coefficients. -/
theorem series_pythagorean {S : Type*} [MeasurableSpace S]
    {P : Measure S} {k : ℕ} {X : S → Fin k → ℝ} {m : S → ℝ}
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hm : MemLp m 2 P)
    (hQ : (seriesGram P X).PosDef) (b : Fin k → ℝ) :
    (∫ x, (m x - seriesPredictor X b x)^2 ∂P) =
      (∫ x, (seriesResidual P X m x)^2 ∂P) +
      ∫ x, (seriesPredictor X (seriesCoefficient P X m - b) x)^2 ∂P := by
  let r := seriesResidual P X m
  let q := seriesPredictor X (seriesCoefficient P X m - b)
  have hr : MemLp r 2 P := hm.sub (predictor_memLp hX _)
  have hq : MemLp q 2 P := predictor_memLp hX _
  have h1 : Integrable (fun x => (r x)^2) P := memLp_integrable_sq hr
  have h2 : Integrable (fun x => (q x)^2) P := memLp_integrable_sq hq
  have h3 : Integrable (fun x => r x * q x) P := hr.integrable_mul hq
  have h3zero : (∫ x, r x * q x ∂P) = 0 := by
    let d := seriesCoefficient P X m - b
    have hsplit (x : S) : r x * q x = ∑ j, (X x j * r x) * d j := by
      unfold q seriesPredictor
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by dsimp [d]; ring)
    simp_rw [hsplit]
    have hi (j : Fin k) : Integrable (fun x => (X x j * r x) * d j) P :=
      ((hX j).integrable_mul hr).mul_const _
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp only [integral_mul_const, r, predictor_normal_residual hX hm hQ,
      zero_mul, Finset.sum_const_zero]
  have hsplit (x : S) : (m x - seriesPredictor X b x)^2 =
      (r x)^2 + (q x)^2 + 2 * (r x * q x) := by
    have hh : r x + q x = m x - seriesPredictor X b x := by
      unfold r q seriesResidual seriesPredictor
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [← hh]
    ring
  simp_rw [hsplit]
  change (∫ x, ((fun y => r y^2) + (fun y => q y^2)) x + 2 * (r x * q x) ∂P) = _
  rw [integral_add (h1.add h2) (h3.const_mul 2)]
  change (∫ x, r x^2 + q x^2 ∂P) + _ = _
  rw [integral_add h1 h2,
    integral_const_mul, h3zero, mul_zero, add_zero]

/-- ECON Theorem 20.2. The series projection's population quadratic error is at
most the best uniform approximation error in the same sieve. -/
theorem theorem_20_2 {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {k : ℕ} {X : S → Fin k → ℝ} {m : S → ℝ}
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hm : MemLp m 2 P)
    (hQ : (seriesGram P X).PosDef) :
    ENNReal.ofReal (seriesL2Error P X m) ≤ seriesUniformError X m := by
  unfold seriesUniformError
  apply le_iInf
  intro b
  let C := ⨆ x : S, ENNReal.ofReal |m x - seriesPredictor X b x|
  change ENNReal.ofReal (seriesL2Error P X m) ≤ C
  by_cases hC : C = ∞
  · simp [hC]
  have hpt (x : S) : |m x - seriesPredictor X b x| ≤ C.toReal := by
    have h := ENNReal.toReal_mono hC (le_iSup (fun x : S =>
      ENNReal.ofReal |m x - seriesPredictor X b x|) x)
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
  have hI := memLp_integrable_sq (hm.sub (predictor_memLp hX b))
  have hbound : (∫ x, (m x - seriesPredictor X b x)^2 ∂P) ≤ (C.toReal)^2 := by
    have hi : Integrable (fun x => (m x - seriesPredictor X b x)^2) P := hI
    have hd := integral_mono hi (integrable_const ((C.toReal)^2)) (fun x => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2)
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hd
  have hg := series_pythagorean hX hm hQ b
  have hnn : 0 ≤ ∫ x, (seriesPredictor X (seriesCoefficient P X m - b) x)^2 ∂P :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hmain : (∫ x, (seriesResidual P X m x)^2 ∂P) ≤ (C.toReal)^2 := by linarith
  have hR := (Real.sqrt_le_iff).2 ⟨ENNReal.toReal_nonneg, hmain⟩
  exact (ENNReal.ofReal_le_ofReal hR).trans_eq (ENNReal.ofReal_toReal hC)

private theorem seriesGram_coordinates {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (M : Matrix (Fin k) (Fin k) ℝ)
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) :
    seriesGram P (fun x => M *ᵥ X x) = M * seriesGram P X * Mᵀ := by
  ext j l
  change (∫ x, (∑ a, M j a * X x a) * (∑ b, M l b * X x b) ∂P) = _
  have hexpand (x : S) : (∑ a, M j a * X x a) * (∑ b, M l b * X x b) =
      ∑ a, ∑ b, (M j a * X x a) * (M l b * X x b) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [hexpand]
  have integrable_entry (a b : Fin k) :
      Integrable (fun x => (M j a * X x a) * (M l b * X x b)) P :=
    ((hX a).const_mul _).integrable_mul ((hX b).const_mul _)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => integrable_entry a b))]
  simp_rw [integral_finsetSum _ (fun b _ => integrable_entry _ b)]
  conv_lhs =>
    enter [2, a, 2, b]
    rw [show (fun x => (M j a * X x a) * (M l b * X x b)) =
      (fun x => (M j a * M l b) * (X x a * X x b)) from funext (fun _ => by ring),
      integral_const_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, seriesGram]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private theorem seriesGram_sqrt {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (hQ : (seriesGram P X).PosDef) :
    let M := CFC.sqrt (seriesGram P X)
    M.PosDef ∧ Mᵀ = M ∧ M * M = seriesGram P X := by
  have hM := Matrix.IsStrictlyPositive.posDef
    ((CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
      hQ.isStrictlyPositive).1)
  exact ⟨hM, by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ hQ.posSemidef.nonneg⟩

/-- ECON Theorem 20.6. The population Gram square root is positive definite,
symmetric, and squares to the population Gram. -/
theorem series_population_gram_sqrt {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (hQ : (seriesGram P X).PosDef) :
    let M := CFC.sqrt (seriesGram P X)
    M.PosDef ∧ Mᵀ = M ∧ M * M = seriesGram P X :=
  seriesGram_sqrt hQ

/-- ECON Theorem 20.4. The whitened regressors have identity population Gram
matrix before sampling. -/
theorem whitenedSeries_orthonormal {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (hQ : (seriesGram P X).PosDef)
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) :
    seriesGram P (fun x => (whitenedSeries P X x).ofLp) = 1 := by
  dsimp [whitenedSeries]
  obtain ⟨hM, hsymm, hsquare⟩ := seriesGram_sqrt hQ
  let M := CFC.sqrt (seriesGram P X)
  change seriesGram P (fun x => M⁻¹ *ᵥ X x) = _
  change M.PosDef at hM
  change Mᵀ = M at hsymm
  change M * M = seriesGram P X at hsquare
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [seriesGram_coordinates _ hX, Matrix.transpose_nonsing_inv, hsymm, ← hsquare,
    ← Matrix.mul_assoc M⁻¹ M M, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hdet]

/-- ECON Theorem 20.6. The predictor's quadratic norm equals its coefficient
quadratic form in the population Gram matrix. -/
theorem series_predictor_second_moment {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (hX : ∀ j, MemLp (fun x => X x j) 2 P) (b : Fin k → ℝ) :
    (∫ x, (seriesPredictor X b x)^2 ∂P) = b ⬝ᵥ (seriesGram P X *ᵥ b) := by
  have hexpand (x : S) : (seriesPredictor X b x)^2 =
      ∑ a, ∑ b', (X x a * b a) * (X x b' * b b') := by
    rw [pow_two, seriesPredictor, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [hexpand]
  have integrable_entry (a b' : Fin k) :
      Integrable (fun x => (X x a * b a) * (X x b' * b b')) P :=
    ((hX a).mul_const _).integrable_mul ((hX b').mul_const _)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b' _ => integrable_entry a b'))]
  simp_rw [integral_finsetSum _ (fun b' _ => integrable_entry _ b')]
  conv_lhs =>
    enter [2, a, 2, b']
    rw [show (fun x => (X x a * b a) * (X x b' * b b')) =
      (fun x => (b a * b b') * (X x a * X x b')) from funext (fun _ => by ring),
      integral_const_mul]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, seriesGram]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- ECON Theorem 20.6. The integrated squared error equals population
approximation error squared plus coefficient error in the population Gram. -/
theorem series_ISE_identity {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} {m : S → ℝ}
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hm : MemLp m 2 P)
    (hQ : (seriesGram P X).PosDef) (b : Fin k → ℝ) :
    let v := seriesCoefficient P X m - b
    (∫ x, (seriesPredictor X b x - m x)^2 ∂P) =
      (seriesL2Error P X m)^2 + v ⬝ᵥ (seriesGram P X *ᵥ v) := by
  have hswap (x : S) : (seriesPredictor X b x - m x)^2 = (m x - seriesPredictor X b x)^2 := by ring
  simp_rw [hswap]
  have hnn : 0 ≤ ∫ x, (seriesResidual P X m x)^2 ∂P :=
    integral_nonneg (fun _ => sq_nonneg _)
  simpa only [seriesL2Error, Real.sq_sqrt hnn, series_predictor_second_moment hX] using
    series_pythagorean hX hm hQ b

/-- ECON Theorem 20.10. Pointwise evaluation on the series sieve is bounded by
whitened leverage times the population quadratic norm of the predictor. -/
theorem series_predictor_leverage_bound {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (hX : ∀ j, MemLp (fun x => X x j) 2 P)
    (hQ : (seriesGram P X).PosDef) (b : Fin k → ℝ) (x : S) :
    |seriesPredictor X b x| ≤ ‖whitenedSeries P X x‖ *
      Real.sqrt (∫ z, (seriesPredictor X b z)^2 ∂P) := by
  obtain ⟨hM, hMt, hMM⟩ := seriesGram_sqrt hQ
  let M := CFC.sqrt (seriesGram P X)
  change M.PosDef at hM
  change Mᵀ = M at hMt
  change M * M = seriesGram P X at hMM
  let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (M⁻¹ *ᵥ X x)
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (M *ᵥ b)
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hval : v.ofLp ⬝ᵥ w.ofLp = seriesPredictor X b x := by
    change (M *ᵥ b) ⬝ᵥ (M⁻¹ *ᵥ X x) = X x ⬝ᵥ b
    rw [dotProduct_comm (M *ᵥ b), ← Matrix.dotProduct_transpose_mulVec M b (M⁻¹ *ᵥ X x),
      hMt, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, dotProduct_comm]
  have hlen : ‖v‖^2 = ∫ z, (seriesPredictor X b z)^2 ∂P := by
    rw [series_predictor_second_moment hX, ← real_inner_self_eq_norm_sq]
    change (M *ᵥ b) ⬝ᵥ (M *ᵥ b) = _
    rw [← Matrix.dotProduct_transpose_mulVec M b (M *ᵥ b), hMt, Matrix.mulVec_mulVec, hMM]
  have hCS := abs_real_inner_le_norm w v
  change |v.ofLp ⬝ᵥ w.ofLp| ≤ _ at hCS
  rw [hval] at hCS
  change |seriesPredictor X b x| ≤ ‖w‖ * Real.sqrt _
  rwa [← hlen, Real.sqrt_sq (norm_nonneg v)]

/-- ECON Theorem 20.10. The pointwise projection residual is at most the best
uniform error times one plus the pointwise leverage. -/
theorem series_pointwise_bias_bound {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {k : ℕ} {X : S → Fin k → ℝ} {m : S → ℝ}
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hm : MemLp m 2 P)
    (hQ : (seriesGram P X).PosDef) (x : S) :
    ENNReal.ofReal (|seriesResidual P X m x| / (1 + ‖whitenedSeries P X x‖)) ≤
      seriesUniformError X m := by
  unfold seriesUniformError
  apply le_iInf
  intro b
  let C := ⨆ z : S, ENNReal.ofReal |m z - seriesPredictor X b z|
  change ENNReal.ofReal (|seriesResidual P X m x| / (1 + ‖whitenedSeries P X x‖)) ≤ C
  by_cases hc : C = ∞
  · simp [hc]
  have hC (z : S) : |m z - seriesPredictor X b z| ≤ C.toReal := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hc (le_iSup (fun y : S => ENNReal.ofReal |m y - seriesPredictor X b y|) z)
  have hh : (∫ z, (m z - seriesPredictor X b z)^2 ∂P) ≤ (C.toReal)^2 := by
    have h := integral_mono (memLp_integrable_sq (hm.sub (predictor_memLp hX b)))
      (integrable_const ((C.toReal)^2)) (fun z => by
        change (m z - seriesPredictor X b z)^2 ≤ _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2)
    simpa only [Pi.sub_apply, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] using h
  let d := seriesCoefficient P X m - b
  have hd : (∫ z, (seriesPredictor X d z)^2 ∂P) ≤ (C.toReal)^2 := by
    have hnonneg : 0 ≤ ∫ z, (seriesResidual P X m z)^2 ∂P :=
      integral_nonneg fun _ => sq_nonneg _
    have h := series_pythagorean hX hm hQ b
    change (∫ z, (m z - seriesPredictor X b z)^2 ∂P) =
      (∫ z, (seriesResidual P X m z)^2 ∂P) + ∫ z, (seriesPredictor X d z)^2 ∂P at h
    linarith
  have hq := (Real.sqrt_le_iff).2 ⟨ENNReal.toReal_nonneg, hd⟩
  have hpoint := (series_predictor_leverage_bound hX hQ d x).trans
    (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  have hid : seriesResidual P X m x = (m x - seriesPredictor X b x) - seriesPredictor X d x := by
    dsimp [seriesResidual, seriesPredictor, d]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hb : |seriesResidual P X m x| ≤ C.toReal * (1 + ‖whitenedSeries P X x‖) := by
    calc
      _ ≤ |m x - seriesPredictor X b x| + |seriesPredictor X d x| := by rw [hid]; exact abs_sub _ _
      _ ≤ C.toReal + ‖whitenedSeries P X x‖ * C.toReal := add_le_add (hC x) hpoint
      _ = _ := by ring
  have hb' := (div_le_iff₀ (by positivity : 0 < 1 + ‖whitenedSeries P X x‖)).2 hb
  exact (ENNReal.ofReal_le_ofReal hb').trans_eq (ENNReal.ofReal_toReal hc)

end Hansen_METRICS.Ch20

