import StatLean.HypothesisTesting.Bootstrap.Edgeworth
import StatLean.HypothesisTesting.ForMathlib.EsseenSmoothing
import StatLean.HypothesisTesting.ForMathlib.BerryEsseen
import StatLean.AsymptoticStatistics.ForMathlib.Probability.CumulantCharFun
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.RealDeriv
import Hansen_PSE.Common.Cumulants
import Hansen_PSE.Ch05.HermitePolynomials

/-!
Chapter 9, Section 9.8: Two-Term Edgeworth Expansion of the Sample Mean.

Formalizes `Result (9.8 Edgeworth expansion of the sample mean)` (`(9.11)`) of Hansen (2022),
*Probability and Statistics for Economists*:
* `result_9_8_edgeworth_expansion_sample_mean`: uniform two-term `o(n⁻¹)` Edgeworth expansion of the
  standardized sample mean `Z_n = √n (X̄_n - μ) / σ` under i.i.d. sampling, finite fourth moment
  `MemLp (X 0) 4 P`, positive variance `0 < Var[X 0; P]`, and Cramér's condition
  `CramerCondition (P.map (X 0))`, stated with the third and fourth set-partition cumulants
  `StatLean.AsymptoticStatistics.Cumulant.cumulant` (requiring finite moments alone).
* `result_9_8_edgeworth_expansion_sample_mean_centralMoment`: equivalent formulation directly in
  terms of `centralMoment (X 0) 3 P` and `centralMoment (X 0) 4 P - 3 * Var[X 0; P] ^ 2`.
* `result_9_8_edgeworth_expansion_sample_mean_cgf`: equivalent formulation in terms of CGF cumulants
  `Hansen_PSE.Common.cumulant` when `0 ∈ interior (integrableExpSet (X 0) P)`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Polynomial
open scoped ENNReal NNReal Topology Nat Asymptotics

namespace Hansen_PSE.Ch09

/-! ### Part 1: Gaussian Moment Bounds, Hermite Antiderivatives, and Fourier Transforms -/

private lemma abs_pow_le_const_mul_exp_mul_sq {a : ℝ} (ha : 0 < a) (k : ℕ) (u : ℝ) :
    |u| ^ k ≤ (max a⁻¹ 1) ^ k * (k ! : ℝ) * Real.exp (a * u ^ 2) := by
  have hfac : (1 : ℝ) ≤ (k ! : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm1 : (1 : ℝ) ≤ (max a⁻¹ 1) ^ k := one_le_pow₀ (le_max_right _ _)
  have hexp1 : (1 : ℝ) ≤ Real.exp (a * u ^ 2) :=
    Real.one_le_exp (mul_nonneg ha.le (sq_nonneg u))
  rcases le_or_gt |u| 1 with h | h
  · calc |u| ^ k ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg u) h k
      _ = 1 := one_pow k
      _ ≤ (max a⁻¹ 1) ^ k * (k ! : ℝ) * Real.exp (a * u ^ 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hfac) hexp1
  · have hkey : (a * u ^ 2) ^ k / (k ! : ℝ) ≤ Real.exp (a * u ^ 2) :=
      Real.pow_div_factorial_le_exp (a * u ^ 2) (mul_nonneg ha.le (sq_nonneg u)) k
    have h1 : |u| ^ k ≤ |u| ^ (2 * k) := pow_le_pow_right₀ h.le (by omega)
    have h2 : |u| ^ (2 * k) = (u ^ 2) ^ k := by rw [pow_mul, sq_abs]
    have h3 : (a * u ^ 2) ^ k = a ^ k * (u ^ 2) ^ k := mul_pow a (u ^ 2) k
    have h4 : (u ^ 2) ^ k ≤ (a⁻¹) ^ k * (k ! : ℝ) * Real.exp (a * u ^ 2) := by
      rw [h3, div_le_iff₀ (by positivity : (0 : ℝ) < (k ! : ℝ))] at hkey
      have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ (a⁻¹) ^ k)
      have hcanc : (a⁻¹) ^ k * (a ^ k * (u ^ 2) ^ k) = (u ^ 2) ^ k := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
      linarith
    have hmax : (a⁻¹) ^ k ≤ (max a⁻¹ 1) ^ k :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) k
    calc |u| ^ k ≤ (u ^ 2) ^ k := by rwa [← h2]
      _ ≤ (a⁻¹) ^ k * (k ! : ℝ) * Real.exp (a * u ^ 2) := h4
      _ ≤ (max a⁻¹ 1) ^ k * (k ! : ℝ) * Real.exp (a * u ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg _)) (Real.exp_pos _).le

private lemma integrable_abs_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun u : ℝ => |u| ^ k * Real.exp (-(a * u ^ 2))) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hbase : Integrable (fun u : ℝ => Real.exp (-(a / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq ha2
  refine (hbase.const_mul ((max (a / 2)⁻¹ 1) ^ k * (k ! : ℝ))).mono' (by fun_prop)
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb := mul_le_mul_of_nonneg_right (abs_pow_le_const_mul_exp_mul_sq ha2 k u)
    (Real.exp_pos (-(a * u ^ 2))).le
  refine hb.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma stdNormalPDF_eq_inv_sqrt_mul_exp (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma integrable_eval_poly_mul_stdNormalPDF (P : Polynomial ℝ) :
    Integrable (fun u : ℝ => P.eval u * gaussianPDFReal 0 1 u) := by
  have heq : (fun u : ℝ => P.eval u * gaussianPDFReal 0 1 u) =
      fun u => ∑ i ∈ P.support, P.coeff i * (u ^ i * gaussianPDFReal 0 1 u) := by
    ext u
    rw [P.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [heq]
  refine integrable_finsetSum P.support fun i _ => ?_
  refine Integrable.const_mul ?_ (P.coeff i)
  refine ((integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) i).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u),
    stdNormalPDF_eq_inv_sqrt_mul_exp]
  refine le_of_eq ?_
  have hex : -(1 / 2 : ℝ) * u ^ 2 = -((1 / 2 : ℝ) * u ^ 2) := by ring
  rw [hex]
  ring

private lemma exists_bound_eval_poly_mul_stdNormalPDF (P : Polynomial ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |P.eval u * gaussianPDFReal 0 1 u| ≤ B := by
  refine ⟨∑ i ∈ P.support, |P.coeff i| * (max ((1 / 2 : ℝ)⁻¹) 1) ^ i * (i ! : ℝ),
    Finset.sum_nonneg fun i _ => by positivity, fun u => ?_⟩
  have hpdf_le : gaussianPDFReal 0 1 u ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    rw [stdNormalPDF_eq_inv_sqrt_mul_exp]
    have hsqrt1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt1
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)]
  rw [P.eval_eq_sum, Polynomial.sum_def, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
  calc |∑ i ∈ P.support, P.coeff i * u ^ i| * gaussianPDFReal 0 1 u
      ≤ (∑ i ∈ P.support, |P.coeff i * u ^ i|) * gaussianPDFReal 0 1 u :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (gaussianPDFReal_nonneg 0 1 u)
    _ = ∑ i ∈ P.support, |P.coeff i| * (|u| ^ i * gaussianPDFReal 0 1 u) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, mul_assoc]
    _ ≤ ∑ i ∈ P.support, |P.coeff i| * (max ((1 / 2 : ℝ)⁻¹) 1) ^ i * (i ! : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |u| ^ i * gaussianPDFReal 0 1 u ≤
            |u| ^ i * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
          mul_le_mul_of_nonneg_left hpdf_le (by positivity)
        have h2 := mul_le_mul_of_nonneg_right
          (abs_pow_le_const_mul_exp_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) i u)
          (Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)).le
        have h3 : (max ((1 / 2 : ℝ)⁻¹) 1) ^ i * (i ! : ℝ) * Real.exp ((1 / 2 : ℝ) * u ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
            (max ((1 / 2 : ℝ)⁻¹) 1) ^ i * (i ! : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]
          have hz : (1 / 2 : ℝ) * u ^ 2 + -(1 / 2 : ℝ) * u ^ 2 = 0 := by ring
          rw [hz, Real.exp_zero, mul_one]
        have h4 : |u| ^ i * gaussianPDFReal 0 1 u ≤
            (max ((1 / 2 : ℝ)⁻¹) 1) ^ i * (i ! : ℝ) := h1.trans (h2.trans_eq h3)
        calc |P.coeff i| * (|u| ^ i * gaussianPDFReal 0 1 u)
            ≤ |P.coeff i| * ((max ((1 / 2 : ℝ)⁻¹) 1) ^ i * (i ! : ℝ)) :=
              mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
          _ = |P.coeff i| * (max ((1 / 2 : ℝ)⁻¹) 1) ^ i * (i ! : ℝ) := by ring

private lemma integrable_hermite_mul_stdNormalPDF (j : ℕ) :
    Integrable (fun u : ℝ => Polynomial.aeval u (Polynomial.hermite j) * gaussianPDFReal 0 1 u) := by
  let P : Polynomial ℝ := (Polynomial.hermite j).map (Int.castRingHom ℝ)
  refine (integrable_eval_poly_mul_stdNormalPDF P).congr (ae_of_all _ fun u => ?_)
  simp [P, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private lemma setIntegral_Iic_hermite_succ_mul_stdNormalPDF (j : ℕ) (x : ℝ) :
    (∫ u in Set.Iic x,
        Polynomial.aeval u (Polynomial.hermite (j + 1)) * gaussianPDFReal 0 1 u) =
      -(Polynomial.aeval x (Polynomial.hermite j) * gaussianPDFReal 0 1 x) := by
  let f : ℝ → ℝ := fun y => -(Hansen_PSE.Ch05.hermiteReal j y * gaussianPDFReal 0 1 y)
  let f' : ℝ → ℝ := fun y => Hansen_PSE.Ch05.hermiteReal (j + 1) y * gaussianPDFReal 0 1 y
  have hderiv : ∀ y : ℝ, HasDerivAt f (f' y) y := by
    intro y
    have hd := (Hansen_PSE.Ch05.hasDerivAt_hermiteReal_mul_stdNormalPDF j y).neg
    convert hd using 1
    dsimp [f']
    ring
  have hf : Integrable f := (integrable_hermite_mul_stdNormalPDF j).neg
  have hf' : Integrable f' := integrable_hermite_mul_stdNormalPDF (j + 1)
  have hbot : Tendsto f atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun y _ => hderiv y)
      hf'.integrableOn hf.integrableOn
  have hmain := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun y _ => hderiv y)
    (hf'.integrableOn (s := Set.Iic x)) hbot
  simpa [f, f', Hansen_PSE.Ch05.hermiteReal] using hmain

private lemma setIntegral_Iic_stdNormalPDF (x : ℝ) :
    (∫ u in Set.Iic x, gaussianPDFReal 0 1 u) = ProbabilityTheory.cdf (gaussianReal 0 1) x := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0) (Set.Iic x),
    ENNReal.toReal_ofReal (integral_nonneg fun u => gaussianPDFReal_nonneg 0 1 u)]

private lemma integral_cexp_mul_hermite_mul_stdNormalPDF (j : ℕ) (θ : ℝ) :
    (∫ u : ℝ, Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Polynomial.aeval u (Polynomial.hermite j) * gaussianPDFReal 0 1 u : ℝ) : ℂ)) =
      (Complex.I * (θ : ℂ)) ^ j * Complex.exp (-(θ : ℂ) ^ 2 / 2) := by
  induction j with
  | zero =>
    have hq := StatLean.HypothesisTesting.integral_cexp_mul_gaussian θ
    have hlhs : (∫ u : ℝ, Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
          ((Polynomial.aeval u (Polynomial.hermite 0) * gaussianPDFReal 0 1 u : ℝ) : ℂ)) =
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          ∫ u : ℝ, Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) * Complex.exp (-(u : ℂ) ^ 2 / 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [Polynomial.hermite_zero, map_one, one_mul]
      rw [stdNormalPDF_eq_inv_sqrt_mul_exp, Complex.ofReal_mul, Complex.ofReal_exp]
      have hex : (((-(1 / 2 : ℝ) * u ^ 2 : ℝ) : ℂ)) = -(u : ℂ) ^ 2 / 2 := by
        push_cast; ring
      rw [hex]
      ring
    rw [hlhs, hq, pow_zero, one_mul, ← mul_assoc]
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hne, one_mul]
  | succ j ih =>
    let g : ℝ → ℂ := fun u =>
      Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Hansen_PSE.Ch05.hermiteReal j u * gaussianPDFReal 0 1 u : ℝ) : ℂ)
    let g1 : ℝ → ℂ := fun u =>
      Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Hansen_PSE.Ch05.hermiteReal (j + 1) u * gaussianPDFReal 0 1 u : ℝ) : ℂ)
    let g' : ℝ → ℂ := fun u => (Complex.I * (θ : ℂ)) * g u - g1 u
    have hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
      intro u
      have hu : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      have he : HasDerivAt (fun w : ℝ => Complex.exp ((θ : ℂ) * (w : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) * ((θ : ℂ) * Complex.I)) u := by
        have hlin : HasDerivAt (fun w : ℝ => (θ : ℂ) * (w : ℂ) * Complex.I)
            ((θ : ℂ) * Complex.I) u := by
          simpa using (hu.const_mul (θ : ℂ)).mul_const Complex.I
        exact hlin.cexp
      have hh : HasDerivAt
          (fun w : ℝ => ((Hansen_PSE.Ch05.hermiteReal j w * gaussianPDFReal 0 1 w : ℝ) : ℂ))
          (((-Hansen_PSE.Ch05.hermiteReal (j + 1) u * gaussianPDFReal 0 1 u : ℝ) : ℂ)) u :=
        (Hansen_PSE.Ch05.hasDerivAt_hermiteReal_mul_stdNormalPDF j u).ofReal_comp
      convert he.mul hh using 1
      dsimp [g', g, g1]
      push_cast
      ring
    have hnorm_exp : ∀ u : ℝ, ‖Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := fun u => by
      have hre : ((θ : ℂ) * (u : ℂ) * Complex.I).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hg_int : Integrable g :=
      (integrable_hermite_mul_stdNormalPDF j).ofReal.bdd_mul (c := 1) (by fun_prop)
        (ae_of_all _ fun u => le_of_eq (hnorm_exp u))
    have hg1_int : Integrable g1 :=
      (integrable_hermite_mul_stdNormalPDF (j + 1)).ofReal.bdd_mul (c := 1) (by fun_prop)
        (ae_of_all _ fun u => le_of_eq (hnorm_exp u))
    have hg'_int : Integrable g' := (hg_int.const_mul (Complex.I * (θ : ℂ))).sub hg1_int
    have hzero : ∫ u : ℝ, g' u = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable hderiv hg'_int hg_int
    rw [show g' = fun u => (Complex.I * (θ : ℂ)) * g u - g1 u from rfl,
      integral_sub (hg_int.const_mul _) hg1_int, integral_const_mul, sub_eq_zero] at hzero
    change ∫ u : ℝ, g1 u = _
    rw [← hzero, show ∫ u : ℝ, g u = _ from ih, pow_succ']
    ring

/-! ### Part 2: Two-Term Edgeworth Signed Density (`densityCDF` and `charFunDensity`) -/

private def edgeworthDensity2 (γ₃ γ₄ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  gaussianPDFReal 0 1 u *
    (1 + (Real.sqrt (n : ℝ))⁻¹ * (γ₃ / 6) * Polynomial.aeval u (Polynomial.hermite 3) +
      (n : ℝ)⁻¹ * ((γ₄ / 24) * Polynomial.aeval u (Polynomial.hermite 4) +
        (γ₃ ^ 2 / 72) * Polynomial.aeval u (Polynomial.hermite 6)))

private def edgeworthCDF2 (γ₃ γ₄ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x -
    (Real.sqrt (n : ℝ))⁻¹ * (γ₃ / 6) * Polynomial.aeval x (Polynomial.hermite 2) *
      gaussianPDFReal 0 1 x -
    (n : ℝ)⁻¹ * ((γ₄ / 24) * Polynomial.aeval x (Polynomial.hermite 3) +
      (γ₃ ^ 2 / 72) * Polynomial.aeval x (Polynomial.hermite 5)) *
      gaussianPDFReal 0 1 x

private lemma inv_sqrt_nat_le_one (n : ℕ) : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine inv_le_one_of_one_le₀ ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)

private lemma inv_nat_le_one (n : ℕ) : ((n : ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

private lemma edgeworthDensity2_eq_linComb (γ₃ γ₄ : ℝ) (n : ℕ) (u : ℝ) :
    edgeworthDensity2 γ₃ γ₄ n u =
      gaussianPDFReal 0 1 u +
        ((Real.sqrt (n : ℝ))⁻¹ * (γ₃ / 6)) *
          (Polynomial.aeval u (Polynomial.hermite 3) * gaussianPDFReal 0 1 u) +
        ((n : ℝ)⁻¹ * (γ₄ / 24)) *
          (Polynomial.aeval u (Polynomial.hermite 4) * gaussianPDFReal 0 1 u) +
        ((n : ℝ)⁻¹ * (γ₃ ^ 2 / 72)) *
          (Polynomial.aeval u (Polynomial.hermite 6) * gaussianPDFReal 0 1 u) := by
  unfold edgeworthDensity2
  ring

private lemma integrable_edgeworthDensity2 (γ₃ γ₄ : ℝ) (n : ℕ) :
    Integrable (edgeworthDensity2 γ₃ γ₄ n) := by
  have h0 : Integrable (gaussianPDFReal 0 1) := by
    simpa [Polynomial.hermite_zero] using integrable_hermite_mul_stdNormalPDF 0
  have h3 := (integrable_hermite_mul_stdNormalPDF 3).const_mul ((Real.sqrt (n : ℝ))⁻¹ * (γ₃ / 6))
  have h4 := (integrable_hermite_mul_stdNormalPDF 4).const_mul ((n : ℝ)⁻¹ * (γ₄ / 24))
  have h6 := (integrable_hermite_mul_stdNormalPDF 6).const_mul ((n : ℝ)⁻¹ * (γ₃ ^ 2 / 72))
  exact (((h0.add h3).add h4).add h6).congr
    (ae_of_all _ fun u => (edgeworthDensity2_eq_linComb γ₃ γ₄ n u).symm)

private lemma exists_tv_bound_edgeworthDensity2 (γ₃ γ₄ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      (∫ y in Set.Ioc a b, |edgeworthDensity2 γ₃ γ₄ n y|) ≤ A * (b - a) := by
  let P0 : Polynomial ℝ := 1
  let P3 : Polynomial ℝ := (Polynomial.hermite 3).map (Int.castRingHom ℝ)
  let P4 : Polynomial ℝ := (Polynomial.hermite 4).map (Int.castRingHom ℝ)
  let P6 : Polynomial ℝ := (Polynomial.hermite 6).map (Int.castRingHom ℝ)
  obtain ⟨B0, _, hb0⟩ := exists_bound_eval_poly_mul_stdNormalPDF P0
  obtain ⟨B3, _, hb3⟩ := exists_bound_eval_poly_mul_stdNormalPDF P3
  obtain ⟨B4, _, hb4⟩ := exists_bound_eval_poly_mul_stdNormalPDF P4
  obtain ⟨B6, _, hb6⟩ := exists_bound_eval_poly_mul_stdNormalPDF P6
  let A : ℝ := B0 + (|γ₃| / 6) * B3 + (|γ₄| / 24) * B4 + (γ₃ ^ 2 / 72) * B6 + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hpt : ∀ (n : ℕ) (u : ℝ), |edgeworthDensity2 γ₃ γ₄ n u| ≤ A := by
    intro n u
    rw [edgeworthDensity2_eq_linComb]
    have hs := inv_sqrt_nat_le_one n
    have hn := inv_nat_le_one n
    have hs0 : (0 : ℝ) ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
    have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    set a0 := gaussianPDFReal 0 1 u
    set a3 := ((Real.sqrt (n : ℝ))⁻¹ * (γ₃ / 6)) *
      (Polynomial.aeval u (Polynomial.hermite 3) * gaussianPDFReal 0 1 u)
    set a4 := ((n : ℝ)⁻¹ * (γ₄ / 24)) *
      (Polynomial.aeval u (Polynomial.hermite 4) * gaussianPDFReal 0 1 u)
    set a6 := ((n : ℝ)⁻¹ * (γ₃ ^ 2 / 72)) *
      (Polynomial.aeval u (Polynomial.hermite 6) * gaussianPDFReal 0 1 u)
    have h0u : |a0| ≤ B0 := by
      simpa [a0, P0] using hb0 u
    have h3u : |Polynomial.aeval u (Polynomial.hermite 3) * gaussianPDFReal 0 1 u| ≤ B3 := by
      simpa [P3, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hb3 u
    have h4u : |Polynomial.aeval u (Polynomial.hermite 4) * gaussianPDFReal 0 1 u| ≤ B4 := by
      simpa [P4, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hb4 u
    have h6u : |Polynomial.aeval u (Polynomial.hermite 6) * gaussianPDFReal 0 1 u| ≤ B6 := by
      simpa [P6, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hb6 u
    have t3 : |a3| ≤ (|γ₃| / 6) * B3 := by
      dsimp [a3]
      rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hs)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left h3u (by positivity))
    have t4 : |a4| ≤ (|γ₄| / 24) * B4 := by
      dsimp [a4]
      rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hn)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left h4u (by positivity))
    have t6 : |a6| ≤ (γ₃ ^ 2 / 72) * B6 := by
      dsimp [a6]
      rw [abs_mul, abs_mul, abs_of_nonneg hn0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ γ₃ ^ 2 / 72)]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hn)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left h6u (by positivity))
    dsimp [A]
    linarith [abs_add_le (a0 + a3 + a4) a6, abs_add_le (a0 + a3) a4, abs_add_le a0 a3,
      h0u, t3, t4, t6]
  refine ⟨A, hA_pos, fun n a b hab => ?_⟩
  have hconst_int : IntegrableOn (fun _ : ℝ => A) (Set.Ioc a b) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc (∫ y in Set.Ioc a b, |edgeworthDensity2 γ₃ γ₄ n y|)
      ≤ ∫ _y in Set.Ioc a b, A :=
        setIntegral_mono_on (integrable_edgeworthDensity2 γ₃ γ₄ n).abs.integrableOn hconst_int
          measurableSet_Ioc (fun y _ => hpt n y)
    _ = A * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), mul_comm]

private lemma densityCDF_edgeworthDensity2 (γ₃ γ₄ : ℝ) (n : ℕ) (x : ℝ) :
    StatLean.HypothesisTesting.densityCDF (edgeworthDensity2 γ₃ γ₄ n) x =
      edgeworthCDF2 γ₃ γ₄ n x := by
  unfold StatLean.HypothesisTesting.densityCDF
  let g : Fin 4 → ℝ → ℝ := ![
    gaussianPDFReal 0 1,
    fun u => ((Real.sqrt (n : ℝ))⁻¹ * (γ₃ / 6)) *
      (Polynomial.aeval u (Polynomial.hermite 3) * gaussianPDFReal 0 1 u),
    fun u => ((n : ℝ)⁻¹ * (γ₄ / 24)) *
      (Polynomial.aeval u (Polynomial.hermite 4) * gaussianPDFReal 0 1 u),
    fun u => ((n : ℝ)⁻¹ * (γ₃ ^ 2 / 72)) *
      (Polynomial.aeval u (Polynomial.hermite 6) * gaussianPDFReal 0 1 u)]
  have hg_int : ∀ i ∈ (Finset.univ : Finset (Fin 4)), IntegrableOn (g i) (Set.Iic x) := by
    intro i _
    fin_cases i
    · simpa [g, Polynomial.hermite_zero] using (integrable_hermite_mul_stdNormalPDF 0).integrableOn
    · exact ((integrable_hermite_mul_stdNormalPDF 3).const_mul _).integrableOn
    · exact ((integrable_hermite_mul_stdNormalPDF 4).const_mul _).integrableOn
    · exact ((integrable_hermite_mul_stdNormalPDF 6).const_mul _).integrableOn
  have hsum : (fun y : ℝ => edgeworthDensity2 γ₃ γ₄ n y) = fun y => ∑ i : Fin 4, g i y := by
    ext y
    rw [Fin.sum_univ_four, edgeworthDensity2_eq_linComb]
    simp [g, add_assoc]
  rw [hsum, integral_finsetSum Finset.univ hg_int, Fin.sum_univ_four]
  dsimp [g]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    setIntegral_Iic_stdNormalPDF,
    setIntegral_Iic_hermite_succ_mul_stdNormalPDF 2 x,
    setIntegral_Iic_hermite_succ_mul_stdNormalPDF 3 x,
    setIntegral_Iic_hermite_succ_mul_stdNormalPDF 5 x]
  unfold edgeworthCDF2
  ring

private lemma charFunDensity_edgeworthDensity2 (γ₃ γ₄ : ℝ) (n : ℕ) (θ : ℝ) :
    StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n) θ =
      Complex.exp (-(θ : ℂ) ^ 2 / 2) *
        (1 - Complex.I * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (γ₃ : ℂ) / 6 * (θ : ℂ) ^ 3 +
          ((n : ℝ)⁻¹ : ℂ) * ((γ₄ : ℂ) / 24 * (θ : ℂ) ^ 4 -
            (γ₃ : ℂ) ^ 2 / 72 * (θ : ℂ) ^ 6)) := by
  unfold StatLean.HypothesisTesting.charFunDensity
  have hnorm_exp : ∀ u : ℝ, ‖Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := fun u => by
    have hre : ((θ : ℂ) * (u : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint_j : ∀ j : ℕ, Integrable (fun u : ℝ =>
      Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Polynomial.aeval u (Polynomial.hermite j) * gaussianPDFReal 0 1 u : ℝ) : ℂ)) := fun j =>
    (integrable_hermite_mul_stdNormalPDF j).ofReal.bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun u => le_of_eq (hnorm_exp u))
  let c3 : ℂ := (((Real.sqrt (n : ℝ))⁻¹ * (γ₃ / 6) : ℝ) : ℂ)
  let c4 : ℂ := (((n : ℝ)⁻¹ * (γ₄ / 24) : ℝ) : ℂ)
  let c6 : ℂ := (((n : ℝ)⁻¹ * (γ₃ ^ 2 / 72) : ℝ) : ℂ)
  let f : Fin 4 → ℝ → ℂ := ![
    fun u => Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
      ((Polynomial.aeval u (Polynomial.hermite 0) * gaussianPDFReal 0 1 u : ℝ) : ℂ),
    fun u => c3 * (Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
      ((Polynomial.aeval u (Polynomial.hermite 3) * gaussianPDFReal 0 1 u : ℝ) : ℂ)),
    fun u => c4 * (Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
      ((Polynomial.aeval u (Polynomial.hermite 4) * gaussianPDFReal 0 1 u : ℝ) : ℂ)),
    fun u => c6 * (Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
      ((Polynomial.aeval u (Polynomial.hermite 6) * gaussianPDFReal 0 1 u : ℝ) : ℂ))]
  have hf_int : ∀ i ∈ (Finset.univ : Finset (Fin 4)), Integrable (f i) := by
    intro i _
    fin_cases i
    · exact hint_j 0
    · exact (hint_j 3).const_mul c3
    · exact (hint_j 4).const_mul c4
    · exact (hint_j 6).const_mul c6
  have hpt : (fun y : ℝ =>
      Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) * (edgeworthDensity2 γ₃ γ₄ n y : ℂ)) =
      fun y => ∑ i : Fin 4, f i y := by
    ext y
    rw [Fin.sum_univ_four, edgeworthDensity2_eq_linComb]
    change _ = f 0 y + f 1 y + f 2 y + f 3 y
    have hf0 : f 0 y = Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) *
        (gaussianPDFReal 0 1 y : ℂ) := by
      change Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) *
        ((Polynomial.aeval y (Polynomial.hermite 0) * gaussianPDFReal 0 1 y : ℝ) : ℂ) = _
      simp [Polynomial.hermite_zero]
    rw [hf0]
    change _ = Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) * (gaussianPDFReal 0 1 y : ℂ) +
      c3 * (Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) *
        ((Polynomial.aeval y (Polynomial.hermite 3) * gaussianPDFReal 0 1 y : ℝ) : ℂ)) +
      c4 * (Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) *
        ((Polynomial.aeval y (Polynomial.hermite 4) * gaussianPDFReal 0 1 y : ℝ) : ℂ)) +
      c6 * (Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) *
        ((Polynomial.aeval y (Polynomial.hermite 6) * gaussianPDFReal 0 1 y : ℝ) : ℂ))
    dsimp [c3, c4, c6]
    push_cast
    ring
  rw [hpt, integral_finsetSum Finset.univ hf_int, Fin.sum_univ_four]
  change (∫ u : ℝ, Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Polynomial.aeval u (Polynomial.hermite 0) * gaussianPDFReal 0 1 u : ℝ) : ℂ)) +
      (∫ u : ℝ, c3 * (Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Polynomial.aeval u (Polynomial.hermite 3) * gaussianPDFReal 0 1 u : ℝ) : ℂ))) +
      (∫ u : ℝ, c4 * (Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Polynomial.aeval u (Polynomial.hermite 4) * gaussianPDFReal 0 1 u : ℝ) : ℂ))) +
      (∫ u : ℝ, c6 * (Complex.exp ((θ : ℂ) * (u : ℂ) * Complex.I) *
        ((Polynomial.aeval u (Polynomial.hermite 6) * gaussianPDFReal 0 1 u : ℝ) : ℂ))) = _
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cexp_mul_hermite_mul_stdNormalPDF 0 θ,
    integral_cexp_mul_hermite_mul_stdNormalPDF 3 θ,
    integral_cexp_mul_hermite_mul_stdNormalPDF 4 θ,
    integral_cexp_mul_hermite_mul_stdNormalPDF 6 θ]
  dsimp [c3, c4, c6]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI2]; norm_num
  have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, hI2]; norm_num
  push_cast
  rw [pow_zero, mul_pow, mul_pow, mul_pow, hI3, hI4, hI6]
  ring

private lemma exists_tail_bound_charFunDensity2 (γ₃ γ₄ : ℝ) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ (n : ℕ) (θ : ℝ),
      ‖StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n) θ‖ ≤
        C_tail * Real.exp (-(θ ^ 2 / 4)) := by
  let M : ℝ := 1 + (|γ₃| / 6) * ((max ((1 / 4 : ℝ)⁻¹) 1) ^ 3 * (3 ! : ℝ)) +
    (|γ₄| / 24) * ((max ((1 / 4 : ℝ)⁻¹) 1) ^ 4 * (4 ! : ℝ)) +
    (γ₃ ^ 2 / 72) * ((max ((1 / 4 : ℝ)⁻¹) 1) ^ 6 * (6 ! : ℝ))
  refine ⟨M, by dsimp [M]; positivity, fun n θ => ?_⟩
  rw [charFunDensity_edgeworthDensity2, norm_mul]
  have hexp_norm : ‖Complex.exp (-(θ : ℂ) ^ 2 / 2)‖ = Real.exp (-(θ ^ 2 / 2)) := by
    have hre : (-(θ : ℂ) ^ 2 / 2).re = -(θ ^ 2 / 2) := by
      have : (-(θ : ℂ) ^ 2 / 2) = ((-(θ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.norm_exp, hre]
  rw [hexp_norm]
  have hs := inv_sqrt_nat_le_one n
  have hn := inv_nat_le_one n
  have t1 : ‖Complex.I * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (γ₃ : ℂ) / 6 * (θ : ℂ) ^ 3‖ ≤
      (|γ₃| / 6) * |θ| ^ 3 := by
    simp only [norm_mul, norm_div, norm_inv, Complex.norm_I, one_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
    have hle : (Real.sqrt (n : ℝ))⁻¹ * |γ₃| / 6 ≤ |γ₃| / 6 := by
      nlinarith [abs_nonneg γ₃]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have t2 : ‖((n : ℝ)⁻¹ : ℂ) * ((γ₄ : ℂ) / 24 * (θ : ℂ) ^ 4 -
        (γ₃ : ℂ) ^ 2 / 72 * (θ : ℂ) ^ 6)‖ ≤
      (|γ₄| / 24) * |θ| ^ 4 + (γ₃ ^ 2 / 72) * |θ| ^ 6 := by
    have hn_norm : ‖((n : ℝ)⁻¹ : ℂ)‖ = ((n : ℝ))⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, hn_norm]
    refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans ?_
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      norm_num
  have hpoly : ‖(1 : ℂ) - Complex.I * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (γ₃ : ℂ) / 6 * (θ : ℂ) ^ 3 +
        ((n : ℝ)⁻¹ : ℂ) * ((γ₄ : ℂ) / 24 * (θ : ℂ) ^ 4 -
          (γ₃ : ℂ) ^ 2 / 72 * (θ : ℂ) ^ 6)‖ ≤
      M * Real.exp (θ ^ 2 / 4) := by
    have htri : ‖(1 : ℂ) - Complex.I * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (γ₃ : ℂ) / 6 * (θ : ℂ) ^ 3 +
          ((n : ℝ)⁻¹ : ℂ) * ((γ₄ : ℂ) / 24 * (θ : ℂ) ^ 4 -
            (γ₃ : ℂ) ^ 2 / 72 * (θ : ℂ) ^ 6)‖ ≤
        1 + (|γ₃| / 6) * |θ| ^ 3 + ((|γ₄| / 24) * |θ| ^ 4 + (γ₃ ^ 2 / 72) * |θ| ^ 6) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ t2)
      refine (norm_sub_le _ _).trans ?_
      simpa using t1
    have b0 : (1 : ℝ) ≤ 1 * Real.exp (θ ^ 2 / 4) := by
      simpa using Real.one_le_exp (by positivity : (0 : ℝ) ≤ θ ^ 2 / 4)
    have b3 := mul_le_mul_of_nonneg_left
      (abs_pow_le_const_mul_exp_mul_sq (by norm_num : (0 : ℝ) < 1 / 4) 3 θ)
      (by positivity : (0 : ℝ) ≤ |γ₃| / 6)
    have b4 := mul_le_mul_of_nonneg_left
      (abs_pow_le_const_mul_exp_mul_sq (by norm_num : (0 : ℝ) < 1 / 4) 4 θ)
      (by positivity : (0 : ℝ) ≤ |γ₄| / 24)
    have b6 := mul_le_mul_of_nonneg_left
      (abs_pow_le_const_mul_exp_mul_sq (by norm_num : (0 : ℝ) < 1 / 4) 6 θ)
      (by positivity : (0 : ℝ) ≤ γ₃ ^ 2 / 72)
    have quarter_eq : (1 / 4 : ℝ) * θ ^ 2 = θ ^ 2 / 4 := by ring
    rw [quarter_eq] at b3 b4 b6
    have hexpM : M * Real.exp (θ ^ 2 / 4) =
        1 * Real.exp (θ ^ 2 / 4) +
          (|γ₃| / 6) * ((max ((1 / 4 : ℝ)⁻¹) 1) ^ 3 * (3 ! : ℝ) * Real.exp (θ ^ 2 / 4)) +
          (|γ₄| / 24) * ((max ((1 / 4 : ℝ)⁻¹) 1) ^ 4 * (4 ! : ℝ) * Real.exp (θ ^ 2 / 4)) +
          (γ₃ ^ 2 / 72) * ((max ((1 / 4 : ℝ)⁻¹) 1) ^ 6 * (6 ! : ℝ) * Real.exp (θ ^ 2 / 4)) := by
      dsimp [M]; ring
    rw [hexpM]
    linarith [htri, b0, b3, b4, b6]
  calc Real.exp (-(θ ^ 2 / 2)) * _
      ≤ Real.exp (-(θ ^ 2 / 2)) * (M * Real.exp (θ ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = M * (Real.exp (-(θ ^ 2 / 2)) * Real.exp (θ ^ 2 / 4)) := by ring
    _ = M * Real.exp (-(θ ^ 2 / 4)) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-! ### Part 3: Third-Order Binomial Telescoping & Fourth-Order Peano Window Expansion -/

private lemma norm_pow_sub_pow_sub_quad_le {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (m : ℕ) :
    ‖a ^ (m + 3) - b ^ (m + 3) - ((m : ℂ) + 3) * b ^ (m + 2) * (a - b) -
        (((m : ℂ) + 3) * ((m : ℂ) + 2) / 2) * b ^ (m + 1) * (a - b) ^ 2‖ ≤
      ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) / 6 * M ^ m * ‖a - b‖ ^ 3 := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have hbpow : ∀ j : ℕ, ‖b‖ ^ j ≤ M ^ j := fun j => pow_le_pow_left₀ (norm_nonneg b) hb j
  induction m with
  | zero =>
    have heq : a ^ (0 + 3) - b ^ (0 + 3) - (((0 : ℕ) : ℂ) + 3) * b ^ (0 + 2) * (a - b) -
          ((((0 : ℕ) : ℂ) + 3) * (((0 : ℕ) : ℂ) + 2) / 2) * b ^ (0 + 1) * (a - b) ^ 2 =
        (a - b) ^ 3 := by push_cast; ring
    rw [heq, norm_pow]
    norm_num
  | succ k ih =>
    have hkey : a ^ (k + 1 + 3) - b ^ (k + 1 + 3) -
          (((k + 1 : ℕ) : ℂ) + 3) * b ^ (k + 1 + 2) * (a - b) -
          ((((k + 1 : ℕ) : ℂ) + 3) * (((k + 1 : ℕ) : ℂ) + 2) / 2) * b ^ (k + 1 + 1) *
            (a - b) ^ 2 =
        a * (a ^ (k + 3) - b ^ (k + 3) - ((k : ℂ) + 3) * b ^ (k + 2) * (a - b) -
            (((k : ℂ) + 3) * ((k : ℂ) + 2) / 2) * b ^ (k + 1) * (a - b) ^ 2) +
          (((k : ℂ) + 3) * ((k : ℂ) + 2) / 2) * b ^ (k + 1) * (a - b) ^ 3 := by
      push_cast; ring
    have hnc : ‖(((k : ℂ) + 3) * ((k : ℂ) + 2) / 2)‖ = ((k : ℝ) + 3) * ((k : ℝ) + 2) / 2 := by
      have hc : (((k : ℂ) + 3) * ((k : ℂ) + 2) / 2) =
          ((((k : ℝ) + 3) * ((k : ℝ) + 2) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have t1 : ‖a * (a ^ (k + 3) - b ^ (k + 3) - ((k : ℂ) + 3) * b ^ (k + 2) * (a - b) -
          (((k : ℂ) + 3) * ((k : ℂ) + 2) / 2) * b ^ (k + 1) * (a - b) ^ 2)‖ ≤
        M * (((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) / 6 * M ^ k * ‖a - b‖ ^ 3) := by
      rw [norm_mul]
      exact mul_le_mul ha ih (norm_nonneg _) hM
    have t2 : ‖(((k : ℂ) + 3) * ((k : ℂ) + 2) / 2) * b ^ (k + 1) * (a - b) ^ 3‖ ≤
        ((k : ℝ) + 3) * ((k : ℝ) + 2) / 2 * M ^ (k + 1) * ‖a - b‖ ^ 3 := by
      rw [norm_mul, norm_mul, hnc, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbpow (k + 1)) (by positivity)) (by positivity)
    have hMk : M * M ^ k = M ^ (k + 1) := by rw [pow_succ]; ring
    rw [hkey]
    calc ‖a * _ + _‖
        ≤ ‖a * _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ M * (((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) / 6 * M ^ k * ‖a - b‖ ^ 3) +
          ((k : ℝ) + 3) * ((k : ℝ) + 2) / 2 * M ^ (k + 1) * ‖a - b‖ ^ 3 := add_le_add t1 t2
      _ = ((↑(k + 1) : ℝ) + 3) * ((↑(k + 1) : ℝ) + 2) * ((↑(k + 1) : ℝ) + 1) / 6 *
          M ^ (k + 1) * ‖a - b‖ ^ 3 := by
        push_cast; rw [← hMk]; ring

private lemma exp_neg_sub_linear_le {z : ℝ} (hz : 0 ≤ z) :
    |Real.exp (-z) - (1 - z)| ≤ z ^ 2 / 2 := by
  have hquad : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
    let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
    have hdf : ∀ x, HasDerivAt f (-1 + x + Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (0 - 1 + 2 * x ^ 1 / 2) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_neg x).exp
      convert h1.sub h2 using 1; ring
    have hmono : Monotone f := monotone_of_deriv_nonneg (fun x => (hdf x).differentiableAt)
      fun x => by rw [(hdf x).deriv]; linarith [Real.add_one_le_exp (-x)]
    have h0 : f 0 ≤ f z := hmono hz
    simp only [f] at h0
    norm_num at h0
    linarith
  rw [abs_le]
  exact ⟨by linarith [Real.add_one_le_exp (-z), sq_nonneg z], by linarith [hquad]⟩

private lemma exp_neg_sub_quadratic_le {z : ℝ} (hz : 0 ≤ z) :
    |Real.exp (-z) - (1 - z + z ^ 2 / 2)| ≤ z ^ 3 / 6 := by
  have hupper : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
    have := (abs_le.mp (exp_neg_sub_linear_le hz)).2
    linarith
  have hlower : 1 - z + z ^ 2 / 2 - z ^ 3 / 6 ≤ Real.exp (-z) := by
    let g : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
    have hdg : ∀ x, HasDerivAt g (-Real.exp (-x) + 1 - x + x ^ 2 / 2) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_neg x).exp
      have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
          (0 - 1 + 2 * x ^ 1 / 2 - 3 * x ^ 2 / 6) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hdg x).continuousAt.continuousWithinAt)
        (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
        fun x hx => by
          rw [interior_Ici] at hx
          rw [(hdg x).deriv]
          have hux := (abs_le.mp (exp_neg_sub_linear_le hx.out.le)).2
          linarith
    have h0 : g 0 ≤ g z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
    simp only [g] at h0
    norm_num at h0
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private def peanoRem4 (μ : Measure ℝ) (γ₃ γ₄ : ℝ) (s : ℝ) : ℂ :=
  charFun μ s -
    (1 - (s : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) * (s : ℂ) ^ 3 / 6 +
      ((γ₄ + 3 : ℝ) : ℂ) * (s : ℂ) ^ 4 / 24)

private lemma peanoRem4_isLittleO {μ : Measure ℝ} [IsProbabilityMeasure μ] {γ₃ γ₄ : ℝ}
    (hL4 : MemLp (id : ℝ → ℝ) 4 μ)
    (hmean : ∫ x, x ∂μ = 0) (hvar : ∫ x, x ^ 2 ∂μ = 1)
    (h3 : ∫ x, x ^ 3 ∂μ = γ₃) (h4 : ∫ x, x ^ 4 ∂μ = γ₄ + 3) :
    peanoRem4 μ γ₃ γ₄ =o[𝓝 0] (fun s : ℝ => s ^ 4) := by
  have hL4' : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) μ := by simpa using hL4
  have hcd : ContDiff ℝ (4 : ℕ) (charFun μ) := MeasureTheory.contDiff_charFun hL4'
  have htaylor := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hcd
  have hpoly : ∀ s : ℝ, taylorWithinEval (charFun μ) 4 Set.univ 0 s =
      1 - (s : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) * (s : ℂ) ^ 3 / 6 +
        ((γ₄ + 3 : ℝ) : ℂ) * (s : ℂ) ^ 4 / 24 := by
    intro s
    rw [MeasureTheory.taylorWithinEval_charFun_zero hL4' s]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
      integral_const, probReal_univ, smul_eq_mul, Complex.ofReal_one, mul_one,
      Nat.factorial_one, pow_one, hmean, Complex.ofReal_zero, mul_zero, add_zero,
      hvar, h3, h4]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI2]; norm_num
    norm_num [Nat.factorial]
    rw [mul_pow, mul_pow, mul_pow, hI2, hI3, hI4]
    ring
  convert htaylor using 1
  · ext s
    rw [peanoRem4, hpoly s]
  · ext s
    ring

private lemma norm_peanoRem4_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {γ₃ γ₄ : ℝ}
    (hint1 : Integrable (fun x => x) μ) (hint2 : Integrable (fun x => x ^ 2) μ)
    (hint3 : Integrable (fun x => x ^ 3) μ) (hint4 : Integrable (fun x => x ^ 4) μ)
    (hmean : ∫ x, x ∂μ = 0) (hvar : ∫ x, x ^ 2 ∂μ = 1) (h3 : ∫ x, x ^ 3 ∂μ = γ₃) (s : ℝ) :
    ‖peanoRem4 μ γ₃ γ₄ s‖ ≤
      (((∫ x, x ^ 4 ∂μ) + |γ₄ + 3|) / 24 + 1) * |s| ^ 4 := by
  have hcub := StatLean.HypothesisTesting.norm_charFun_sub_cubic_le μ
    hint1 hint2 hint3 hint4 hmean hvar h3 s
  have hsp : peanoRem4 μ γ₃ γ₄ s =
      (charFun μ s - (1 - (1 : ℂ) * (s : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) * (s : ℂ) ^ 3 / 6)) -
        ((γ₄ + 3 : ℝ) : ℂ) * (s : ℂ) ^ 4 / 24 := by
    unfold peanoRem4; ring
  have h4n : ‖((γ₄ + 3 : ℝ) : ℂ) * (s : ℂ) ^ 4 / 24‖ = |γ₄ + 3| * |s| ^ 4 / 24 := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hsp]
  calc ‖_ - _‖
      ≤ ‖charFun μ s - (1 - (1 : ℂ) * (s : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) * (s : ℂ) ^ 3 / 6)‖ +
          ‖((γ₄ + 3 : ℝ) : ℂ) * (s : ℂ) ^ 4 / 24‖ := norm_sub_le _ _
    _ ≤ (∫ x, x ^ 4 ∂μ) * |s| ^ 4 / 24 + |γ₄ + 3| * |s| ^ 4 / 24 := by
        rw [h4n]; exact add_le_add hcub le_rfl
    _ ≤ (((∫ x, x ^ 4 ∂μ) + |γ₄ + 3|) / 24 + 1) * |s| ^ 4 := by
        have hs4 : 0 ≤ |s| ^ 4 := by positivity
        linarith

private lemma pow_le_pow_four_add_pow_nine {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk4 : 4 ≤ k)
    (hk9 : k ≤ 9) :
    y ^ k ≤ y ^ 4 + y ^ 9 := by
  rcases le_total y 1 with h1 | h1
  · have hle : y ^ k ≤ y ^ 4 := pow_le_pow_of_le_one hy h1 hk4
    have h9 : 0 ≤ y ^ 9 := pow_nonneg hy 9
    linarith
  · have hle : y ^ k ≤ y ^ 9 := pow_le_pow_right₀ h1 hk9
    have h4 : 0 ≤ y ^ 4 := pow_nonneg hy 4
    linarith

private lemma edgeworth2_charFun_approx_eq (γ₃ γ₄ θ : ℝ) {n : ℕ} (hn : 0 < n) :
    let s : ℝ := (Real.sqrt (n : ℝ))⁻¹ * θ
    let b : ℂ := ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ)
    let c₁ : ℂ := -Complex.I * (γ₃ : ℂ) * (s : ℂ) ^ 3 / 6
    let c₂ : ℂ := (γ₄ : ℂ) * (s : ℂ) ^ 4 / 24
    StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n) θ =
      b ^ n * (1 + (n : ℂ) * (c₁ + c₂) + ((n : ℂ) ^ 2 / 2) * c₁ ^ 2) := by
  dsimp only
  rw [charFunDensity_edgeworthDensity2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set τ : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hτ2 : (n : ℝ) * τ ^ 2 = 1 := by
    dsimp [τ]; rw [inv_pow, hsq, mul_inv_cancel₀ hn_pos.ne']
  have hτ3 : (n : ℝ) * τ ^ 3 = τ := by
    calc (n : ℝ) * τ ^ 3 = ((n : ℝ) * τ ^ 2) * τ := by ring
      _ = τ := by rw [hτ2, one_mul]
  have hτ4 : (n : ℝ) * τ ^ 4 = (n : ℝ)⁻¹ := by
    have h4 : τ ^ 4 = (τ ^ 2) ^ 2 := by ring
    dsimp [τ] at h4 ⊢
    rw [h4, inv_pow, hsq]
    field_simp [hn_pos.ne']
  have hτ6 : (n : ℝ) ^ 2 * τ ^ 6 = (n : ℝ)⁻¹ := by
    have h6 : τ ^ 6 = (τ ^ 2) ^ 3 := by ring
    dsimp [τ] at h6 ⊢
    rw [h6, inv_pow, hsq]
    field_simp [hn_pos.ne']
  have hb_pow : (((Real.exp (-((τ * θ) ^ 2 / 2)) : ℝ) : ℂ)) ^ n =
      Complex.exp (-(θ : ℂ) ^ 2 / 2) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]
    congr 1
    have hreal : (n : ℝ) * -((τ * θ) ^ 2 / 2) = -(θ ^ 2 / 2) := by
      calc (n : ℝ) * -((τ * θ) ^ 2 / 2) = -(((n : ℝ) * τ ^ 2) * (θ ^ 2 / 2)) := by ring
        _ = -(θ ^ 2 / 2) := by rw [hτ2, one_mul]
    rw [hreal]; push_cast; ring
  rw [hb_pow]
  congr 1
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hτ3C : (n : ℂ) * (τ : ℂ) ^ 3 = (τ : ℂ) := by exact_mod_cast hτ3
  have hτ4C : (n : ℂ) * (τ : ℂ) ^ 4 = ((n : ℝ)⁻¹ : ℂ) := by exact_mod_cast hτ4
  have hτ6C : (n : ℂ) ^ 2 * (τ : ℂ) ^ 6 = ((n : ℝ)⁻¹ : ℂ) := by exact_mod_cast hτ6
  have hlin1 : (n : ℂ) * (-Complex.I * (γ₃ : ℂ) * ((τ * θ : ℝ) : ℂ) ^ 3 / 6) =
      -Complex.I * (τ : ℂ) * (γ₃ : ℂ) / 6 * (θ : ℂ) ^ 3 := by
    push_cast
    linear_combination (-Complex.I * (γ₃ : ℂ) * (θ : ℂ) ^ 3 / 6) * hτ3C
  have hlin2 : (n : ℂ) * ((γ₄ : ℂ) * ((τ * θ : ℝ) : ℂ) ^ 4 / 24) =
      ((n : ℝ)⁻¹ : ℂ) * (γ₄ : ℂ) / 24 * (θ : ℂ) ^ 4 := by
    push_cast
    linear_combination ((γ₄ : ℂ) * (θ : ℂ) ^ 4 / 24) * hτ4C
  have hquad1 : ((n : ℂ) ^ 2 / 2) * (-Complex.I * (γ₃ : ℂ) * ((τ * θ : ℝ) : ℂ) ^ 3 / 6) ^ 2 =
      -((n : ℝ)⁻¹ : ℂ) * (γ₃ : ℂ) ^ 2 / 72 * (θ : ℂ) ^ 6 := by
    push_cast
    linear_combination ((n : ℂ) ^ 2 * (γ₃ : ℂ) ^ 2 * (τ : ℂ) ^ 6 * (θ : ℂ) ^ 6 / 72) * hI2 -
      ((γ₃ : ℂ) ^ 2 * (θ : ℂ) ^ 6 / 72) * hτ6C
  rw [mul_add, hlin1, hlin2, hquad1]
  dsimp [τ]
  push_cast
  ring

private lemma five_piece_window_algebraic_bound
    {a b c₁ c₂ : ℂ} {M D₀ τ u R_p : ℝ} {m : ℕ}
    (hD₀ : 0 < D₀) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1) (hu_nn : 0 ≤ u)
    (hτ2 : ((m + 3 : ℕ) : ℝ) * τ ^ 2 = 1)
    (haM : ‖a‖ ≤ M) (hbM : ‖b‖ ≤ M)
    (h1mb : ‖(1 : ℂ) - b‖ ≤ (τ * u) ^ 2 / 2)
    (h1mb2 : ‖(1 : ℂ) - b ^ 2‖ ≤ (τ * u) ^ 2)
    (hc₁ : ‖c₁‖ ≤ D₀ * (τ * u) ^ 3)
    (hc₁₂ : ‖c₁ + c₂‖ ≤ D₀ * (τ * u) ^ 3)
    (hdc₁ : ‖(a - b) - c₁‖ ≤ D₀ * (τ * u) ^ 4)
    (hd : ‖a - b‖ ≤ D₀ * (τ * u) ^ 3)
    (he₂ : ‖(a - b) - (c₁ + c₂)‖ ≤ R_p + (τ * u) ^ 6 / 48) :
    ((m + 3 : ℕ) : ℝ) *
        ‖a ^ (m + 3) - b ^ (m + 3) *
          (1 + ((m + 3 : ℕ) : ℂ) * (c₁ + c₂) +
            (((m + 3 : ℕ) : ℂ) ^ 2 / 2) * c₁ ^ 2)‖ ≤
      M ^ m * (((m + 3 : ℕ) : ℝ) ^ 2 * R_p +
        (D₀ ^ 3 / 6 + 1 / 48 + D₀ / 2 + D₀ ^ 2 + D₀ ^ 2 + 1) * τ * (u ^ 4 + u ^ 9)) := by
  have hn_pos : 0 < m + 3 := by omega
  have hnR_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr hn_pos
  have hMm_nn : 0 ≤ M ^ m := pow_nonneg hM0 m
  have hs_nn : 0 ≤ τ * u := mul_nonneg hτ_pos.le hu_nn
  have hbm1 : ‖b‖ ^ (m + 1) ≤ M ^ m :=
    (pow_le_pow_left₀ (norm_nonneg b) hbM (m + 1)).trans (pow_le_pow_of_le_one hM0 hM1 (by omega))
  have hbm2 : ‖b‖ ^ (m + 2) ≤ M ^ m :=
    (pow_le_pow_left₀ (norm_nonneg b) hbM (m + 2)).trans (pow_le_pow_of_le_one hM0 hM1 (by omega))
  obtain ⟨NR, hNR_pos, hNR_def⟩ : ∃ NR : ℝ, 0 < NR ∧ NR = ((m + 3 : ℕ) : ℝ) := ⟨_, hnR_pos, rfl⟩
  rw [← hNR_def] at hτ2 ⊢
  have hNR_eq : (m : ℝ) + 3 = NR := by rw [hNR_def]; push_cast; ring
  have hNRinv_le_τ : NR⁻¹ ≤ τ := by
    have hτ2_inv : NR⁻¹ = τ ^ 2 := by field_simp [hNR_pos.ne'] at hτ2 ⊢; linarith
    rw [hτ2_inv, sq]
    exact mul_le_of_le_one_left hτ_pos.le hτ_le1
  -- Pure ℝ scale & polynomial inequalities (before introducing any `ℂ` lets)
  have hr_9 : NR ^ 4 * (τ * u) ^ 9 = τ * u ^ 9 := by
    rw [mul_pow]
    calc NR ^ 4 * (τ ^ 9 * u ^ 9) = (NR * τ ^ 2) ^ 4 * τ * u ^ 9 := by ring
      _ = τ * u ^ 9 := by rw [hτ2, one_pow, one_mul]
  have hr_8 : NR ^ 3 * (τ * u) ^ 8 = NR⁻¹ * u ^ 8 := by
    rw [mul_pow]
    field_simp [hNR_pos.ne']
    calc NR ^ 4 * τ ^ 8 * u ^ 8 = (NR * τ ^ 2) ^ 4 * u ^ 8 := by ring
      _ = u ^ 8 := by rw [hτ2, one_pow, one_mul]
  have hr_7 : NR ^ 3 * (τ * u) ^ 7 = τ * u ^ 7 := by
    rw [mul_pow]
    calc NR ^ 3 * (τ ^ 7 * u ^ 7) = (NR * τ ^ 2) ^ 3 * τ * u ^ 7 := by ring
      _ = τ * u ^ 7 := by rw [hτ2, one_pow, one_mul]
  have hr_6 : NR ^ 2 * (τ * u) ^ 6 = NR⁻¹ * u ^ 6 := by
    rw [mul_pow]
    field_simp [hNR_pos.ne']
    calc NR ^ 3 * τ ^ 6 * u ^ 6 = (NR * τ ^ 2) ^ 3 * u ^ 6 := by ring
      _ = u ^ 6 := by rw [hτ2, one_pow, one_mul]
  have hr_5 : NR ^ 2 * (τ * u) ^ 5 = τ * u ^ 5 := by
    rw [mul_pow]
    calc NR ^ 2 * (τ ^ 5 * u ^ 5) = (NR * τ ^ 2) ^ 2 * τ * u ^ 5 := by ring
      _ = τ * u ^ 5 := by rw [hτ2, one_pow, one_mul]
  have p9 := pow_le_pow_four_add_pow_nine hu_nn (k := 9) (by omega) (by omega)
  have p8 := pow_le_pow_four_add_pow_nine hu_nn (k := 8) (by omega) (by omega)
  have p7 := pow_le_pow_four_add_pow_nine hu_nn (k := 7) (by omega) (by omega)
  have p6 := pow_le_pow_four_add_pow_nine hu_nn (k := 6) (by omega) (by omega)
  have p5 := pow_le_pow_four_add_pow_nine hu_nn (k := 5) (by omega) (by omega)
  have hpoly_le : (D₀ ^ 3 / 6) * (τ * u ^ 9) +
        (1 / 48 + D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 6) +
        (D₀ / 2) * (τ * u ^ 5) +
        D₀ ^ 2 * (τ * u ^ 7) +
        (D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 8) ≤
      (D₀ ^ 3 / 6 + 1 / 48 + D₀ / 2 + D₀ ^ 2 + D₀ ^ 2 + 1) * τ * (u ^ 4 + u ^ 9) := by
    have b9 : (D₀ ^ 3 / 6) * (τ * u ^ 9) ≤ (D₀ ^ 3 / 6) * τ * (u ^ 4 + u ^ 9) := by
      calc (D₀ ^ 3 / 6) * (τ * u ^ 9) = ((D₀ ^ 3 / 6) * τ) * u ^ 9 := by ring
        _ ≤ ((D₀ ^ 3 / 6) * τ) * (u ^ 4 + u ^ 9) :=
          mul_le_mul_of_nonneg_left p9 (by positivity)
    have b6 : (1 / 48 + D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 6) ≤
        (1 / 48 + D₀ ^ 2 / 2) * τ * (u ^ 4 + u ^ 9) := by
      have h1 : NR⁻¹ * u ^ 6 ≤ τ * u ^ 6 := mul_le_mul_of_nonneg_right hNRinv_le_τ (pow_nonneg hu_nn 6)
      have h2 : τ * u ^ 6 ≤ τ * (u ^ 4 + u ^ 9) := mul_le_mul_of_nonneg_left p6 hτ_pos.le
      calc (1 / 48 + D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 6)
          ≤ (1 / 48 + D₀ ^ 2 / 2) * (τ * (u ^ 4 + u ^ 9)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = (1 / 48 + D₀ ^ 2 / 2) * τ * (u ^ 4 + u ^ 9) := by ring
    have b5 : (D₀ / 2) * (τ * u ^ 5) ≤ (D₀ / 2) * τ * (u ^ 4 + u ^ 9) := by
      calc (D₀ / 2) * (τ * u ^ 5) = ((D₀ / 2) * τ) * u ^ 5 := by ring
        _ ≤ ((D₀ / 2) * τ) * (u ^ 4 + u ^ 9) :=
          mul_le_mul_of_nonneg_left p5 (by positivity)
    have b7 : D₀ ^ 2 * (τ * u ^ 7) ≤ D₀ ^ 2 * τ * (u ^ 4 + u ^ 9) := by
      calc D₀ ^ 2 * (τ * u ^ 7) = (D₀ ^ 2 * τ) * u ^ 7 := by ring
        _ ≤ (D₀ ^ 2 * τ) * (u ^ 4 + u ^ 9) :=
          mul_le_mul_of_nonneg_left p7 (by positivity)
    have b8 : (D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 8) ≤
        (D₀ ^ 2 / 2) * τ * (u ^ 4 + u ^ 9) := by
      have h1 : NR⁻¹ * u ^ 8 ≤ τ * u ^ 8 := mul_le_mul_of_nonneg_right hNRinv_le_τ (pow_nonneg hu_nn 8)
      have h2 : τ * u ^ 8 ≤ τ * (u ^ 4 + u ^ 9) := mul_le_mul_of_nonneg_left p8 hτ_pos.le
      calc (D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 8)
          ≤ (D₀ ^ 2 / 2) * (τ * (u ^ 4 + u ^ 9)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = (D₀ ^ 2 / 2) * τ * (u ^ 4 + u ^ 9) := by ring
    have hnn : 0 ≤ τ * (u ^ 4 + u ^ 9) := mul_nonneg hτ_pos.le (add_nonneg (pow_nonneg hu_nn 4) (pow_nonneg hu_nn 9))
    linarith [b9, b6, b5, b7, b8]
  -- Five-piece decomposition on `ℂ` (no `positivity` needed below)
  have hN_norm : ‖(((m + 3 : ℕ) : ℂ))‖ = NR := by
    have hc : (((m + 3 : ℕ) : ℂ)) = (NR : ℂ) := by rw [hNR_def]; push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg hNR_pos.le]
  have hNN1_norm : ‖(((m + 3 : ℕ) : ℂ)) * (((m + 3 : ℕ) : ℂ) - 1) / 2‖ ≤ NR ^ 2 / 2 := by
    have hc : (((m + 3 : ℕ) : ℂ)) * (((m + 3 : ℕ) : ℂ) - 1) / 2 =
        ((NR * (NR - 1) / 2 : ℝ) : ℂ) := by rw [hNR_def]; push_cast; ring
    have h1NR : (1 : ℝ) ≤ NR := by rw [hNR_def]; exact_mod_cast hn_pos
    have hnn : 0 ≤ NR * (NR - 1) / 2 := div_nonneg (mul_nonneg hNR_pos.le (by linarith)) (by norm_num)
    rw [hc, Complex.norm_real, Real.norm_of_nonneg hnn]
    have hle : NR * (NR - 1) = NR ^ 2 - NR := by ring
    linarith [hNR_pos]
  let N : ℂ := ((m + 3 : ℕ) : ℂ)
  let P1 : ℂ := a ^ (m + 3) - b ^ (m + 3) - N * b ^ (m + 2) * (a - b) -
    (N * (N - 1) / 2) * b ^ (m + 1) * (a - b) ^ 2
  let P2 : ℂ := N * b ^ (m + 2) * ((a - b) - (c₁ + c₂))
  let P3 : ℂ := N * b ^ (m + 2) * (1 - b) * (c₁ + c₂)
  let P4 : ℂ := (N * (N - 1) / 2) * b ^ (m + 1) * (((a - b) - c₁) * ((a - b) + c₁))
  let P5 : ℂ := b ^ (m + 1) * ((N ^ 2 / 2) * (1 - b ^ 2) - N / 2) * c₁ ^ 2
  have h5piece : a ^ (m + 3) - b ^ (m + 3) * (1 + N * (c₁ + c₂) + (N ^ 2 / 2) * c₁ ^ 2) =
      P1 + P2 + P3 + P4 + P5 := by
    dsimp [P1, P2, P3, P4, P5]; ring
  have hP1 : ‖P1‖ ≤ M ^ m * ((D₀ ^ 3 / 6) * NR ^ 3 * (τ * u) ^ 9) := by
    have hq := norm_pow_sub_pow_sub_quad_le haM hbM m
    have hNN : P1 = a ^ (m + 3) - b ^ (m + 3) - ((m : ℂ) + 3) * b ^ (m + 2) * (a - b) -
        (((m : ℂ) + 3) * ((m : ℂ) + 2) / 2) * b ^ (m + 1) * (a - b) ^ 2 := by
      dsimp [P1, N]; push_cast; ring
    rw [hNN]
    refine hq.trans ?_
    have h1 : ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) / 6 ≤ NR ^ 3 / 6 := by
      rw [← hNR_eq]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
      have hexp : ((m : ℝ) + 3) ^ 3 - ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) =
          3 * (m : ℝ) ^ 2 + 16 * (m : ℝ) + 21 := by ring
      linarith
    have h2 : ‖a - b‖ ^ 3 ≤ (D₀ * (τ * u) ^ 3) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hd 3
    have h1m_nn : 0 ≤ NR ^ 3 / 6 * M ^ m :=
      mul_nonneg (div_nonneg (pow_nonneg hNR_pos.le 3) (by norm_num)) hMm_nn
    calc ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) / 6 * M ^ m * ‖a - b‖ ^ 3
        ≤ NR ^ 3 / 6 * M ^ m * (D₀ * (τ * u) ^ 3) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hMm_nn) h2 (pow_nonneg (norm_nonneg _) 3) h1m_nn
      _ = M ^ m * ((D₀ ^ 3 / 6) * NR ^ 3 * (τ * u) ^ 9) := by ring
  have hP2 : ‖P2‖ ≤ M ^ m * (NR * R_p + (1 / 48) * NR * (τ * u) ^ 6) := by
    dsimp [P2]
    rw [norm_mul, norm_mul, hN_norm, norm_pow]
    calc NR * ‖b‖ ^ (m + 2) * ‖(a - b) - (c₁ + c₂)‖
        ≤ NR * M ^ m * (R_p + (τ * u) ^ 6 / 48) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbm2 hNR_pos.le) he₂ (norm_nonneg _)
            (mul_nonneg hNR_pos.le hMm_nn)
      _ = M ^ m * (NR * R_p + (1 / 48) * NR * (τ * u) ^ 6) := by ring
  have hP3 : ‖P3‖ ≤ M ^ m * ((D₀ / 2) * NR * (τ * u) ^ 5) := by
    dsimp [P3]
    rw [norm_mul, norm_mul, norm_mul, hN_norm, norm_pow]
    have hmid_nn : 0 ≤ NR * M ^ m * ((τ * u) ^ 2 / 2) :=
      mul_nonneg (mul_nonneg hNR_pos.le hMm_nn) (div_nonneg (sq_nonneg _) (by norm_num))
    calc NR * ‖b‖ ^ (m + 2) * ‖(1 : ℂ) - b‖ * ‖c₁ + c₂‖
        ≤ NR * M ^ m * ((τ * u) ^ 2 / 2) * (D₀ * (τ * u) ^ 3) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hbm2 hNR_pos.le) h1mb (norm_nonneg _)
              (mul_nonneg hNR_pos.le hMm_nn))
            hc₁₂ (norm_nonneg _) hmid_nn
      _ = M ^ m * ((D₀ / 2) * NR * (τ * u) ^ 5) := by ring
  have hP4 : ‖P4‖ ≤ M ^ m * (D₀ ^ 2 * NR ^ 2 * (τ * u) ^ 7) := by
    dsimp [P4]
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hsum_dc : ‖(a - b) + c₁‖ ≤ 2 * D₀ * (τ * u) ^ 3 :=
      (norm_add_le _ _).trans (by linarith [hd, hc₁])
    have h1_nn : 0 ≤ (NR ^ 2 / 2) * M ^ m :=
      mul_nonneg (div_nonneg (sq_nonneg NR) (by norm_num)) hMm_nn
    have h2_nn : 0 ≤ D₀ * (τ * u) ^ 4 := mul_nonneg hD₀.le (pow_nonneg hs_nn 4)
    calc ‖N * (N - 1) / 2‖ * ‖b‖ ^ (m + 1) * (‖(a - b) - c₁‖ * ‖(a - b) + c₁‖)
        ≤ (NR ^ 2 / 2) * M ^ m * ((D₀ * (τ * u) ^ 4) * (2 * D₀ * (τ * u) ^ 3)) :=
          mul_le_mul
            (mul_le_mul hNN1_norm hbm1 (pow_nonneg (norm_nonneg _) _)
              (div_nonneg (sq_nonneg NR) (by norm_num)))
            (mul_le_mul hdc₁ hsum_dc (norm_nonneg _) h2_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1_nn
      _ = M ^ m * (D₀ ^ 2 * NR ^ 2 * (τ * u) ^ 7) := by ring
  have hP5 : ‖P5‖ ≤
      M ^ m * ((D₀ ^ 2 / 2) * NR ^ 2 * (τ * u) ^ 8 + (D₀ ^ 2 / 2) * NR * (τ * u) ^ 6) := by
    dsimp [P5]
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hmid : ‖(N ^ 2 / 2) * (1 - b ^ 2) - N / 2‖ ≤ (NR ^ 2 / 2) * (τ * u) ^ 2 + NR / 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_div, norm_pow, hN_norm]
        have heq2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
        rw [heq2]
        exact mul_le_mul_of_nonneg_left h1mb2 (div_nonneg (sq_nonneg NR) (by norm_num))
      · rw [norm_div, hN_norm]
        have heq2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
        rw [heq2]
    have hc1_sq : ‖c₁‖ ^ 2 ≤ D₀ ^ 2 * (τ * u) ^ 6 := by
      calc ‖c₁‖ ^ 2 ≤ (D₀ * (τ * u) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc₁ 2
        _ = D₀ ^ 2 * (τ * u) ^ 6 := by ring
    have hm_nn : 0 ≤ (NR ^ 2 / 2) * (τ * u) ^ 2 + NR / 2 :=
      add_nonneg (mul_nonneg (div_nonneg (sq_nonneg NR) (by norm_num)) (sq_nonneg _))
        (div_nonneg hNR_pos.le (by norm_num))
    calc ‖b‖ ^ (m + 1) * ‖(N ^ 2 / 2) * (1 - b ^ 2) - N / 2‖ * ‖c₁‖ ^ 2
        ≤ M ^ m * ((NR ^ 2 / 2) * (τ * u) ^ 2 + NR / 2) * (D₀ ^ 2 * (τ * u) ^ 6) :=
          mul_le_mul (mul_le_mul hbm1 hmid (norm_nonneg _) hMm_nn) hc1_sq
            (sq_nonneg _) (mul_nonneg hMm_nn hm_nn)
      _ = M ^ m * ((D₀ ^ 2 / 2) * NR ^ 2 * (τ * u) ^ 8 +
            (D₀ ^ 2 / 2) * NR * (τ * u) ^ 6) := by ring
  have h5sum : ‖P1 + P2 + P3 + P4 + P5‖ ≤ ‖P1‖ + ‖P2‖ + ‖P3‖ + ‖P4‖ + ‖P5‖ := by
    linarith [norm_add_le (P1 + P2 + P3 + P4) P5, norm_add_le (P1 + P2 + P3) P4,
      norm_add_le (P1 + P2) P3, norm_add_le P1 P2]
  change NR * ‖a ^ (m + 3) - b ^ (m + 3) * (1 + N * (c₁ + c₂) + (N ^ 2 / 2) * c₁ ^ 2)‖ ≤ _
  rw [h5piece]
  calc NR * ‖P1 + P2 + P3 + P4 + P5‖
      ≤ NR * (M ^ m * ((D₀ ^ 3 / 6) * NR ^ 3 * (τ * u) ^ 9) +
          M ^ m * (NR * R_p + (1 / 48) * NR * (τ * u) ^ 6) +
          M ^ m * ((D₀ / 2) * NR * (τ * u) ^ 5) +
          M ^ m * (D₀ ^ 2 * NR ^ 2 * (τ * u) ^ 7) +
          M ^ m * ((D₀ ^ 2 / 2) * NR ^ 2 * (τ * u) ^ 8 + (D₀ ^ 2 / 2) * NR * (τ * u) ^ 6)) :=
        mul_le_mul_of_nonneg_left
          (h5sum.trans (add_le_add (add_le_add (add_le_add (add_le_add hP1 hP2) hP3) hP4) hP5))
          hNR_pos.le
    _ = M ^ m * (NR ^ 2 * R_p +
          ((D₀ ^ 3 / 6) * (NR ^ 4 * (τ * u) ^ 9) +
            (1 / 48 + D₀ ^ 2 / 2) * (NR ^ 2 * (τ * u) ^ 6) +
            (D₀ / 2) * (NR ^ 2 * (τ * u) ^ 5) +
            D₀ ^ 2 * (NR ^ 3 * (τ * u) ^ 7) +
            (D₀ ^ 2 / 2) * (NR ^ 3 * (τ * u) ^ 8))) := by ring
    _ = M ^ m * (NR ^ 2 * R_p +
          ((D₀ ^ 3 / 6) * (τ * u ^ 9) +
            (1 / 48 + D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 6) +
            (D₀ / 2) * (τ * u ^ 5) +
            D₀ ^ 2 * (τ * u ^ 7) +
            (D₀ ^ 2 / 2) * (NR⁻¹ * u ^ 8))) := by
          rw [hr_9, hr_6, hr_5, hr_7, hr_8]
    _ ≤ M ^ m * (NR ^ 2 * R_p +
          (D₀ ^ 3 / 6 + 1 / 48 + D₀ / 2 + D₀ ^ 2 + D₀ ^ 2 + 1) * τ * (u ^ 4 + u ^ 9)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hpoly_le) hMm_nn

private lemma norm_pow_charFun_sub_edgeworth2_window_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {γ₃ γ₄ : ℝ}
    (hint1 : Integrable (fun x => x) μ) (hint2 : Integrable (fun x => x ^ 2) μ)
    (hint3_abs : Integrable (fun x => |x| ^ 3) μ) (hint3 : Integrable (fun x => x ^ 3) μ)
    (hint4 : Integrable (fun x => x ^ 4) μ)
    (hmean : ∫ x, x ∂μ = 0) (hvar : ∫ x, x ^ 2 ∂μ = 1) (h3 : ∫ x, x ^ 3 ∂μ = γ₃)
    {c : ℝ} (hc2 : c ≤ 1 / (Real.pi * Real.sqrt 2))
    (hc3 : c ≤ 3 / (4 * Real.pi * ((∫ x, |x| ^ 3 ∂μ) + 1))) :
    ∃ K_rem : ℝ, 0 < K_rem ∧ ∀ {n : ℕ}, 6 ≤ n → ∀ {ξ : ℝ}, |ξ| ≤ c * Real.sqrt (n : ℝ) →
      let θ : ℝ := -(2 * Real.pi * ξ)
      let s : ℝ := (Real.sqrt (n : ℝ))⁻¹ * θ
      (n : ℝ) * ‖charFun μ s ^ n -
          StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n) θ‖ ≤
        Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) *
          ((n : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖ +
            K_rem * (Real.sqrt (n : ℝ))⁻¹ * (|θ| ^ 4 + |θ| ^ 9)) := by
  have h4nn : 0 ≤ ∫ x, x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  obtain ⟨C_η, hC_η_pos, hC_η_def⟩ :
      ∃ C_η : ℝ, 0 < C_η ∧ C_η = ((∫ x, x ^ 4 ∂μ) + |γ₄ + 3|) / 24 + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨D₀, hD₀_pos, hD₀_def⟩ :
      ∃ D₀ : ℝ, 0 < D₀ ∧ D₀ = |γ₃| / 6 + 2 * (|γ₄| / 24 + C_η + 1) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K_rem, hK_rem_pos, hK_rem_def⟩ :
      ∃ K_rem : ℝ, 0 < K_rem ∧ K_rem = D₀ ^ 3 / 6 + 1 / 48 + D₀ / 2 + D₀ ^ 2 + D₀ ^ 2 + 1 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨K_rem, hK_rem_pos, fun {n} hn6 {ξ} hξ => ?_⟩
  dsimp only
  set θ : ℝ := -(2 * Real.pi * ξ)
  set τ : ℝ := (Real.sqrt (n : ℝ))⁻¹
  set s : ℝ := τ * θ
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hm3 : 3 ≤ m := by omega
  have hn_pos : 0 < m + 3 := by omega
  have hnR_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsn_pos : 0 < Real.sqrt ((m + 3 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hτ_pos : 0 < τ := inv_pos.mpr hsn_pos
  have hτ_le1 : τ ≤ 1 := inv_sqrt_nat_le_one (m + 3)
  have hτ2 : ((m + 3 : ℕ) : ℝ) * τ ^ 2 = 1 := by
    dsimp [τ]; rw [inv_pow, Real.sq_sqrt hnR_pos.le, mul_inv_cancel₀ hnR_pos.ne']
  -- Window bounds: `s^2 ≤ 2`, `|s| ≤ 2`, `ρ₃ * |s| ≤ 3 / 2`
  have habs_θ : |θ| = 2 * Real.pi * |ξ| := by
    dsimp [θ]; rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hs_abs : |s| = τ * |θ| := by dsimp [s]; rw [abs_mul, abs_of_pos hτ_pos]
  have habs_s : |s| = 2 * Real.pi * (τ * |ξ|) := by rw [hs_abs, habs_θ]; ring
  have hτξ_le : τ * |ξ| ≤ c := by
    have hmul := mul_le_mul_of_nonneg_left hξ hτ_pos.le
    rwa [← mul_assoc, mul_comm τ c, mul_assoc, inv_mul_cancel₀ hsn_pos.ne', mul_one] at hmul
  have hs_le_sqrt2 : |s| ≤ Real.sqrt 2 := by
    calc |s| = 2 * Real.pi * (τ * |ξ|) := habs_s
      _ ≤ 2 * Real.pi * c := mul_le_mul_of_nonneg_left hτξ_le (by positivity)
      _ ≤ 2 * Real.pi * (1 / (Real.pi * Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
      _ = Real.sqrt 2 := by
          have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
          have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hr20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hπ0, hr20]
          linarith [hr2]
  have hs2_le : (1 : ℝ) * s ^ 2 ≤ 2 := by
    rw [one_mul, ← sq_abs]
    calc |s| ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs_le_sqrt2 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hs_le_two : |s| ≤ 2 := hs_le_sqrt2.trans (by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num))
  have hρ_nn : 0 ≤ ∫ x, |x| ^ 3 ∂μ := integral_nonneg fun x => by positivity
  have hs3_le : (∫ x, |x| ^ 3 ∂μ) * |s| ≤ 3 * (1 : ℝ) / 2 := by
    rw [habs_s]
    calc (∫ x, |x| ^ 3 ∂μ) * (2 * Real.pi * (τ * |ξ|))
        ≤ (∫ x, |x| ^ 3 ∂μ) * (2 * Real.pi * c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτξ_le (by positivity)) hρ_nn
      _ ≤ (∫ x, |x| ^ 3 ∂μ) * (2 * Real.pi * (3 / (4 * Real.pi * ((∫ x, |x| ^ 3 ∂μ) + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc3 (by positivity)) hρ_nn
      _ = (3 / 2) * ((∫ x, |x| ^ 3 ∂μ) / ((∫ x, |x| ^ 3 ∂μ) + 1)) := by
          have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
          have hd0 : (∫ x, |x| ^ 3 ∂μ) + 1 ≠ 0 := by linarith
          field_simp [hπ0, hd0]; ring
      _ ≤ 3 * 1 / 2 := by
          have hdiv1 : (∫ x, |x| ^ 3 ∂μ) / ((∫ x, |x| ^ 3 ∂μ) + 1) ≤ 1 :=
            (div_le_one (by linarith)).mpr (by linarith)
          linarith
  have hs4_le_2s3 : |s| ^ 4 ≤ 2 * |s| ^ 3 := by
    calc |s| ^ 4 = |s| * |s| ^ 3 := by ring
      _ ≤ 2 * |s| ^ 3 := mul_le_mul_of_nonneg_right hs_le_two (pow_nonneg (abs_nonneg s) 3)
  have hs6_le_4s4 : |s| ^ 6 ≤ 4 * |s| ^ 4 := by
    have hs2_4 : |s| ^ 2 ≤ 4 := by
      calc |s| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs_le_two 2
        _ = 4 := by norm_num
    calc |s| ^ 6 = |s| ^ 2 * |s| ^ 4 := by ring
      _ ≤ 4 * |s| ^ 4 := mul_le_mul_of_nonneg_right hs2_4 (pow_nonneg (abs_nonneg s) 4)
  -- Gaussian majorant `M = exp(-s^2 / 4)`
  let M : ℝ := Real.exp (-(s ^ 2 / 4))
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have hM1 : M ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg s])
  have hMm_damp : M ^ m ≤ Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) := by
    dsimp [M]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hs_sq : s ^ 2 = τ ^ 2 * (4 * Real.pi ^ 2 * ξ ^ 2) := by dsimp [s, θ]; ring
    have hm_half : (1 / 2 : ℝ) ≤ (m : ℝ) * τ ^ 2 := by
      have hmn : ((m + 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        push_cast; linarith [show (3 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm3]
      have hmul := mul_le_mul_of_nonneg_right hmn (sq_nonneg τ)
      linarith [hτ2]
    rw [hs_sq]
    have hmul := mul_le_mul_of_nonneg_right hm_half
      (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ξ ^ 2)
    linarith
  -- Bounds on `a`, `b`, `c₁`, `c₂`, `a - b` (no `positivity` after introducing `ℂ` lets)
  let a : ℂ := charFun μ s
  let b : ℂ := ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ)
  let c₁ : ℂ := -Complex.I * (γ₃ : ℂ) * (s : ℂ) ^ 3 / 6
  let c₂ : ℂ := (γ₄ : ℂ) * (s : ℂ) ^ 4 / 24
  have haM : ‖a‖ ≤ M := by
    simpa [a, M] using StatLean.HypothesisTesting.norm_charFun_le_exp_neg_sq μ
      hint1 hint2 hint3_abs hmean hvar hs2_le hs3_le
  have hbM : ‖b‖ ≤ M := by
    have hb_norm : ‖b‖ = Real.exp (-(s ^ 2 / 2)) := by
      dsimp [b]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hb_norm]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg s])
  have he₂_le : ‖(a - b) - (c₁ + c₂)‖ ≤ ‖peanoRem4 μ γ₃ γ₄ s‖ + (τ * |θ|) ^ 6 / 48 := by
    have he₂_eq : (a - b) - (c₁ + c₂) = peanoRem4 μ γ₃ γ₄ s -
        (b - (1 - (s : ℂ) ^ 2 / 2 + 3 * (s : ℂ) ^ 4 / 24)) := by
      dsimp [a, c₁, c₂, peanoRem4]; push_cast; ring
    have hbgap : ‖b - (1 - (s : ℂ) ^ 2 / 2 + 3 * (s : ℂ) ^ 4 / 24)‖ ≤ |s| ^ 6 / 48 := by
      have hc : b - (1 - (s : ℂ) ^ 2 / 2 + 3 * (s : ℂ) ^ 4 / 24) =
          ((Real.exp (-(s ^ 2 / 2)) - (1 - (s ^ 2 / 2) + (s ^ 2 / 2) ^ 2 / 2) : ℝ) : ℂ) := by
        dsimp [b]; push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
      refine (exp_neg_sub_quadratic_le (div_nonneg (sq_nonneg s) (by norm_num))).trans_eq ?_
      have hs6 : (s ^ 2) ^ 3 = |s| ^ 6 := by rw [← sq_abs s, ← pow_mul]
      calc (s ^ 2 / 2) ^ 3 / 6 = (s ^ 2) ^ 3 / 48 := by ring
        _ = |s| ^ 6 / 48 := by rw [hs6]
    rw [he₂_eq, ← hs_abs]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hbgap)
  have hc1n : ‖c₁‖ = (|γ₃| / 6) * |s| ^ 3 := by
    dsimp [c₁]
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num; ring
  have hc2n : ‖c₂‖ = (|γ₄| / 24) * |s| ^ 4 := by
    dsimp [c₂]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    norm_num; ring
  have hc₁_le : ‖c₁‖ ≤ D₀ * (τ * |θ|) ^ 3 := by
    rw [hc1n, ← hs_abs]
    exact mul_le_mul_of_nonneg_right (by rw [hD₀_def]; linarith [abs_nonneg γ₄, hC_η_pos])
      (pow_nonneg (abs_nonneg s) 3)
  have hc₁₂_le : ‖c₁ + c₂‖ ≤ D₀ * (τ * |θ|) ^ 3 := by
    rw [← hs_abs]
    refine (norm_add_le _ _).trans ?_
    rw [hc1n, hc2n]
    have h2 : (|γ₄| / 24) * |s| ^ 4 ≤ (|γ₄| / 12) * |s| ^ 3 := by
      calc (|γ₄| / 24) * |s| ^ 4 ≤ (|γ₄| / 24) * (2 * |s| ^ 3) :=
            mul_le_mul_of_nonneg_left hs4_le_2s3 (div_nonneg (abs_nonneg γ₄) (by norm_num))
        _ = (|γ₄| / 12) * |s| ^ 3 := by ring
    have h3s : (|γ₃| / 6 + |γ₄| / 12) * |s| ^ 3 ≤ D₀ * |s| ^ 3 :=
      mul_le_mul_of_nonneg_right (by rw [hD₀_def]; linarith [hC_η_pos])
        (pow_nonneg (abs_nonneg s) 3)
    linarith
  have hr_gl : ‖peanoRem4 μ γ₃ γ₄ s‖ ≤ C_η * |s| ^ 4 := by
    have h0 := norm_peanoRem4_le (γ₄ := γ₄) hint1 hint2 hint3 hint4 hmean hvar h3 s
    rwa [← hC_η_def] at h0
  have hdc_sharp : ‖(a - b) - c₁‖ ≤ (|γ₄| / 24 + C_η + 1) * |s| ^ 4 := by
    have heq : (a - b) - c₁ = c₂ + ((a - b) - (c₁ + c₂)) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [hc2n]
    have he2_s : ‖(a - b) - (c₁ + c₂)‖ ≤ ‖peanoRem4 μ γ₃ γ₄ s‖ + |s| ^ 6 / 48 := by
      rwa [← hs_abs] at he₂_le
    linarith [he2_s, hr_gl, hs6_le_4s4, pow_nonneg (abs_nonneg s) 4]
  have hdc₁_le : ‖(a - b) - c₁‖ ≤ D₀ * (τ * |θ|) ^ 4 := by
    rw [← hs_abs]
    exact hdc_sharp.trans (mul_le_mul_of_nonneg_right
      (by rw [hD₀_def]; linarith [abs_nonneg γ₃, abs_nonneg γ₄, hC_η_pos])
      (pow_nonneg (abs_nonneg s) 4))
  have hd_le : ‖a - b‖ ≤ D₀ * (τ * |θ|) ^ 3 := by
    rw [← hs_abs]
    have heq : a - b = c₁ + ((a - b) - c₁) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [hc1n]
    have hc0 : 0 ≤ |γ₄| / 24 + C_η + 1 := by
      linarith [div_nonneg (abs_nonneg γ₄) (by norm_num : (0 : ℝ) ≤ 24), hC_η_pos]
    have hdc3 : ‖(a - b) - c₁‖ ≤ 2 * (|γ₄| / 24 + C_η + 1) * |s| ^ 3 := by
      calc ‖(a - b) - c₁‖ ≤ (|γ₄| / 24 + C_η + 1) * |s| ^ 4 := hdc_sharp
        _ ≤ (|γ₄| / 24 + C_η + 1) * (2 * |s| ^ 3) := mul_le_mul_of_nonneg_left hs4_le_2s3 hc0
        _ = 2 * (|γ₄| / 24 + C_η + 1) * |s| ^ 3 := by ring
    have hd0_3 : (|γ₃| / 6 + 2 * (|γ₄| / 24 + C_η + 1)) * |s| ^ 3 ≤ D₀ * |s| ^ 3 :=
      mul_le_mul_of_nonneg_right (by rw [hD₀_def]; linarith) (pow_nonneg (abs_nonneg s) 3)
    linarith
  have h1mb : ‖(1 : ℂ) - b‖ ≤ (τ * |θ|) ^ 2 / 2 := by
    rw [← hs_abs]
    have hc : (1 : ℂ) - b = ((1 - Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) := by dsimp [b]; push_cast; ring
    have hle1 : Real.exp (-(s ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg s])
    have hub : 1 - Real.exp (-(s ^ 2 / 2)) ≤ s ^ 2 / 2 := by
      linarith [Real.add_one_le_exp (-(s ^ 2 / 2))]
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith), sq_abs]
    exact hub
  have h1mb2 : ‖(1 : ℂ) - b ^ 2‖ ≤ (τ * |θ|) ^ 2 := by
    rw [← hs_abs]
    have hb2 : b ^ 2 = ((Real.exp (-(s ^ 2)) : ℝ) : ℂ) := by
      dsimp [b]; rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hc : (1 : ℂ) - b ^ 2 = ((1 - Real.exp (-(s ^ 2)) : ℝ) : ℂ) := by rw [hb2]; push_cast; ring
    have hle1 : Real.exp (-(s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg s])
    have hub : 1 - Real.exp (-(s ^ 2)) ≤ s ^ 2 := by
      linarith [Real.add_one_le_exp (-(s ^ 2))]
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith), sq_abs]
    exact hub
  rw [edgeworth2_charFun_approx_eq γ₃ γ₄ θ hn_pos]
  have hmain := five_piece_window_algebraic_bound hD₀_pos hM0 hM1 hτ_pos hτ_le1 (abs_nonneg θ)
    hτ2 haM hbM h1mb h1mb2 hc₁_le hc₁₂_le hdc₁_le hd_le he₂_le
  rw [← hK_rem_def] at hmain
  have hrhs_nn : 0 ≤ ((m + 3 : ℕ) : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖ +
      K_rem * τ * (|θ| ^ 4 + |θ| ^ 9) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hK_rem_pos.le hτ_pos.le)
        (add_nonneg (pow_nonneg (abs_nonneg θ) 4) (pow_nonneg (abs_nonneg θ) 9)))
  exact hmain.trans (mul_le_mul_of_nonneg_right hMm_damp hrhs_nn)

/-! ### Part 4: Standardized Two-Term `o(n⁻¹)` Esseen Assembly -/

private def windowDom2 (ξ : ℝ) : ℝ :=
  (|ξ| ^ 3 + |ξ| ^ 8) * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2))

private lemma windowDom2_nonneg (ξ : ℝ) : 0 ≤ windowDom2 ξ := by
  unfold windowDom2; positivity

private lemma integrable_windowDom2 : Integrable windowDom2 := by
  have ha : 0 < Real.pi ^ 2 / 4 := by positivity
  have i3 := integrable_abs_pow_mul_exp_neg_mul_sq ha 3
  have i8 := integrable_abs_pow_mul_exp_neg_mul_sq ha 8
  refine (i3.add i8).congr (ae_of_all _ fun ξ => ?_)
  change |ξ| ^ 3 * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) +
      |ξ| ^ 8 * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) = windowDom2 ξ
  unfold windowDom2; ring

private lemma edgeworth2_standardized
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {γ₃ γ₄ : ℝ}
    (hL4 : MemLp (id : ℝ → ℝ) 4 μ)
    (hmean : ∫ x, x ∂μ = 0) (hvar : ∫ x, x ^ 2 ∂μ = 1)
    (h3 : ∫ x, x ^ 3 ∂μ = γ₃) (h4 : ∫ x, x ^ 4 ∂μ = γ₄ + 3)
    (hCramer : StatLean.HypothesisTesting.CramerCondition μ)
    {P_n : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (P_n n)]
    (hcf : ∀ n : ℕ, 0 < n → ∀ θ : ℝ,
      charFun (P_n n) θ = charFun μ ((Real.sqrt (n : ℝ))⁻¹ * θ) ^ n) :
    ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |(P_n n (Set.Iic x)).toReal - edgeworthCDF2 γ₃ γ₄ n x| ≤ ε₀ * (n : ℝ)⁻¹ := by
  have hL4' : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) μ := by simpa using hL4
  have hint4_abs : Integrable (fun x : ℝ => |x| ^ 4) μ := by
    simpa [Real.norm_eq_abs] using hL4'.integrable_norm_pow'
  have hint_le4 : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g μ → ∀ {k : ℕ}, k ≤ 4 →
      (∀ x : ℝ, |g x| ≤ |x| ^ k) → Integrable g μ := by
    intro g hg k hk hle
    refine ((integrable_const (1 : ℝ)).add hint4_abs).mono' hg (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    refine (hle x).trans ?_
    rcases le_total |x| 1 with hx1 | hx1
    · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := k),
        show (0 : ℝ) ≤ |x| ^ 4 from by positivity]
    · linarith [pow_le_pow_right₀ hx1 hk]
  have hint1 : Integrable (fun x => x) μ :=
    hint_le4 (by fun_prop) (k := 1) (by omega) fun x => by simp
  have hint2 : Integrable (fun x => x ^ 2) μ :=
    hint_le4 (by fun_prop) (k := 2) (by omega) fun x => by rw [abs_pow]
  have hint3_abs : Integrable (fun x => |x| ^ 3) μ :=
    hint_le4 (by fun_prop) (k := 3) (by omega) fun x => by rw [abs_of_nonneg (by positivity)]
  have hint3 : Integrable (fun x => x ^ 3) μ :=
    hint_le4 (by fun_prop) (k := 3) (by omega) fun x => by rw [abs_pow]
  have hint4 : Integrable (fun x => x ^ 4) μ :=
    hint_le4 (by fun_prop) (k := 4) le_rfl fun x => by rw [abs_pow]
  -- Law-dependent constants (all opaque so `whnf`/`linarith` never unfold integrals)
  obtain ⟨A, hA_pos, hA_tv⟩ := exists_tv_bound_edgeworthDensity2 γ₃ γ₄
  obtain ⟨C_tail, hC_tail0, hC_tail⟩ := exists_tail_bound_charFunDensity2 γ₃ γ₄
  have hρ0 : 0 ≤ ∫ x, |x| ^ 3 ∂μ := integral_nonneg fun x => by positivity
  obtain ⟨K_rem, hK_rem_pos, hwin_raw0⟩ := norm_pow_charFun_sub_edgeworth2_window_le
    (γ₄ := γ₄) hint1 hint2 hint3_abs hint3 hint4 hmean hvar h3
    (min_le_left (1 / (Real.pi * Real.sqrt 2))
      (3 / (4 * Real.pi * ((∫ x, |x| ^ 3 ∂μ) + 1))))
    (min_le_right (1 / (Real.pi * Real.sqrt 2))
      (3 / (4 * Real.pi * ((∫ x, |x| ^ 3 ∂μ) + 1))))
  obtain ⟨c, hc_pos, hwin_raw⟩ :
      ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 6 ≤ n → ∀ {ξ : ℝ}, |ξ| ≤ c * Real.sqrt (n : ℝ) →
        let θ : ℝ := -(2 * Real.pi * ξ)
        let s : ℝ := (Real.sqrt (n : ℝ))⁻¹ * θ
        (n : ℝ) * ‖charFun μ s ^ n -
            StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n) θ‖ ≤
          Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) *
            ((n : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖ +
              K_rem * (Real.sqrt (n : ℝ))⁻¹ * (|θ| ^ 4 + |θ| ^ 9)) :=
    ⟨_, lt_min (by positivity) (by positivity), hwin_raw0⟩
  -- Cramér bound off `2 * π * c`
  obtain ⟨cr0, hcr0_lt1, hcr0_bd⟩ :=
    StatLean.HypothesisTesting.exists_bound_lt_one_of_cramer hCramer
      (by positivity : 0 < 2 * Real.pi * c)
  obtain ⟨cr, hcr0, hcr1, hcr_ge⟩ : ∃ cr : ℝ, 0 ≤ cr ∧ cr < 1 ∧ cr0 ≤ cr :=
    ⟨max cr0 0, le_max_right _ _, max_lt hcr0_lt1 one_pos, le_max_left _ _⟩
  obtain ⟨d_exp, hd0, hd1, hd_def⟩ :
      ∃ d_exp : ℝ, 0 ≤ d_exp ∧ d_exp < 1 ∧ d_exp = Real.exp (-(Real.pi ^ 2 * c ^ 2)) :=
    ⟨_, (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by
      have : 0 < Real.pi ^ 2 * c ^ 2 := by positivity
      linarith), rfl⟩
  obtain ⟨C_cr, hC_cr_pos, hC_cr⟩ :=
    StatLean.HypothesisTesting.exists_pow_mul_geometric_le hcr0 hcr1 3
  obtain ⟨C_de, hC_de_pos, hC_de⟩ :=
    StatLean.HypothesisTesting.exists_pow_mul_geometric_le hd0 hd1 3
  have h4nn : 0 ≤ ∫ x, x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  obtain ⟨C_η, hC_η_pos, hC_η_bd⟩ :
      ∃ C_η : ℝ, 0 < C_η ∧ ∀ s : ℝ, ‖peanoRem4 μ γ₃ γ₄ s‖ ≤ C_η * |s| ^ 4 := by
    refine ⟨((∫ x, x ^ 4 ∂μ) + |γ₄ + 3|) / 24 + 1, by positivity, fun s => ?_⟩
    exact (norm_peanoRem4_le (γ₄ := γ₄) hint1 hint2 hint3 hint4 hmean hvar h3 s).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hIdom_nn : 0 ≤ ∫ ξ : ℝ, windowDom2 ξ := integral_nonneg windowDom2_nonneg
  obtain ⟨I_dom, hI_dom_pos, hI_le⟩ :
      ∃ I_dom : ℝ, 0 < I_dom ∧ (∫ ξ : ℝ, windowDom2 ξ) ≤ I_dom :=
    ⟨(∫ ξ : ℝ, windowDom2 ξ) + 1, by positivity, by linarith⟩
  have hpeano_o := peanoRem4_isLittleO hL4 hmean hvar h3 h4
  -- Now fix `ε₀ > 0` and choose `δ_n`, `δ_η`, `R`, `s₀`, `N`
  intro ε₀ hε₀
  obtain ⟨ε_δ, hε_δ_pos, hε_δ_def⟩ :
      ∃ ε_δ : ℝ, 0 < ε_δ ∧ ε_δ = ε₀ / (8 * (A + 1)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨δ_η, hδ_η_pos, hδ_η_def⟩ :
      ∃ δ_η : ℝ, 0 < δ_η ∧ δ_η = ε₀ / (128 * Real.pi ^ 3 * I_dom) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨R_target, hR_target_pos, hR_target_ge⟩ :
      ∃ R_target : ℝ, 1 < R_target ∧ 128 * Real.pi ^ 3 * C_η * I_dom / ε₀ ≤ R_target :=
    ⟨128 * Real.pi ^ 3 * C_η * I_dom / ε₀ + 1,
      by linarith [show 0 < 128 * Real.pi ^ 3 * C_η * I_dom / ε₀ from by positivity], by linarith⟩
  have hR_target0 : 0 < R_target := zero_lt_one.trans hR_target_pos
  obtain ⟨R, hR_pos, hexp_R_le⟩ :
      ∃ R : ℝ, 0 < R ∧ Real.exp (-((Real.pi ^ 2 / 4) * R ^ 2)) ≤ R_target⁻¹ := by
    let R0 : ℝ := Real.sqrt (4 * Real.log R_target / Real.pi ^ 2) + 1
    refine ⟨R0, by dsimp [R0]; positivity, ?_⟩
    have hlog_nn : 0 ≤ 4 * Real.log R_target / Real.pi ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_pos hR_target_pos).le) (by positivity)
    have hR2 : 4 * Real.log R_target / Real.pi ^ 2 ≤ R0 ^ 2 := by
      have hle : Real.sqrt (4 * Real.log R_target / Real.pi ^ 2) ≤ R0 := by dsimp [R0]; linarith
      calc 4 * Real.log R_target / Real.pi ^ 2
          = Real.sqrt (4 * Real.log R_target / Real.pi ^ 2) ^ 2 := (Real.sq_sqrt hlog_nn).symm
        _ ≤ R0 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    have hexp_le : -((Real.pi ^ 2 / 4) * R0 ^ 2) ≤ -Real.log R_target := by
      have hπ2 : 0 < Real.pi ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 4)
      have hcanc : (Real.pi ^ 2 / 4) * (4 * Real.log R_target / Real.pi ^ 2) =
          Real.log R_target := by
        field_simp [hπ2.ne']
      linarith
    calc Real.exp (-((Real.pi ^ 2 / 4) * R0 ^ 2))
        ≤ Real.exp (-Real.log R_target) := Real.exp_le_exp.mpr hexp_le
      _ = R_target⁻¹ := by rw [Real.exp_neg, Real.exp_log hR_target0]
  -- Local `o(s^4)` radius `s₀ > 0`
  obtain ⟨s₀, hs₀_pos, hs₀_bd⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ s : ℝ, |s| ≤ s₀ → ‖peanoRem4 μ γ₃ γ₄ s‖ ≤ δ_η * |s| ^ 4 := by
    have hev := hpeano_o.bound hδ_η_pos
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
    refine ⟨r₀ / 2, half_pos hr₀_pos, fun s hs => ?_⟩
    have hdist : dist s 0 < r₀ := by rw [Real.dist_0_eq_abs]; linarith
    have hb := hr₀ hdist
    rwa [Real.norm_eq_abs, abs_pow] at hb
  -- Large-`n` threshold `N₀`
  obtain ⟨K_win_rem, hK_win_rem_pos, hK_win_rem_def⟩ :
      ∃ K_win_rem : ℝ, 0 < K_win_rem ∧
        K_win_rem = K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4) / Real.pi :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K_tail_all, hK_tail_all_pos, hK_tail_all_def⟩ :
      ∃ K_tail_all : ℝ, 0 < K_tail_all ∧
        K_tail_all = 2 * (C_cr + C_tail * C_de) / (ε_δ * Real.pi ^ 2 * c) :=
    ⟨_, by positivity, rfl⟩
  let N₀ : ℕ := max 6 (max (Nat.ceil ((2 * Real.pi * R / s₀) ^ 2) + 1)
    (max (Nat.ceil ((4 * K_win_rem * I_dom / ε₀) ^ 2) + 1)
      (Nat.ceil (4 * K_tail_all / ε₀) + 1)))
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn x => ?_⟩
  have hn6 : 6 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hn_s₀ : (2 * Real.pi * R / s₀) ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((2 * Real.pi * R / s₀) ^ 2) ≤ n := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_rem : (4 * K_win_rem * I_dom / ε₀) ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((4 * K_win_rem * I_dom / ε₀) ^ 2) ≤ n := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_tail : 4 * K_tail_all / ε₀ ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 * K_tail_all / ε₀) ≤ n := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  -- Apply `abs_measure_Iic_sub_densityCDF_le_charFun` at `δ_n := ε_δ * (n : ℝ)⁻¹`
  obtain ⟨δ_n, hδ_n_pos, hδ_n_def⟩ : ∃ δ_n : ℝ, 0 < δ_n ∧ δ_n = ε_δ * (n : ℝ)⁻¹ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨ρ_n, hρ_n_pos, hρ_n_def⟩ : ∃ ρ_n : ℝ, 0 < ρ_n ∧ ρ_n = c * Real.sqrt (n : ℝ) :=
    ⟨_, mul_pos hc_pos hsn_pos, rfl⟩
  let gap : ℝ → ℝ := fun ξ =>
    ‖charFun (P_n n) (-(2 * Real.pi * ξ)) -
      StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n) (-(2 * Real.pi * ξ))‖
  let W_n : ℝ → ℝ := fun ξ => min (1 / (Real.pi * |ξ|)) (1 / (δ_n * Real.pi ^ 2 * ξ ^ 2))
  have hW_nn : ∀ ξ : ℝ, 0 ≤ W_n ξ := fun ξ =>
    le_min (div_nonneg zero_le_one (by positivity))
      (div_nonneg zero_le_one (by positivity))
  have hgap_meas : AEStronglyMeasurable gap volume := by
    have hc1 : Continuous (fun ξ : ℝ => charFun (P_n n) (-(2 * Real.pi * ξ))) :=
      (continuous_charFun (μ := P_n n)).comp (by fun_prop)
    have hc2 : Continuous (fun ξ : ℝ =>
        StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n)
          (-(2 * Real.pi * ξ))) := by
      simp only [charFunDensity_edgeworthDensity2]
      fun_prop
    exact (hc1.sub hc2).norm.aestronglyMeasurable
  -- Pointwise window bound on `|ξ| ≤ ρ_n`
  obtain ⟨C_win_n, hC_win_n_nn, hC_win_n_def⟩ :
      ∃ C_win_n : ℝ, 0 ≤ C_win_n ∧ C_win_n = (n : ℝ)⁻¹ *
        (16 * Real.pi ^ 3 * (δ_η + C_η * R_target⁻¹) + K_win_rem * (Real.sqrt (n : ℝ))⁻¹) :=
    ⟨_, by positivity, rfl⟩
  have hpt_win : ∀ ξ : ℝ, |ξ| ≤ ρ_n → gap ξ * W_n ξ ≤ C_win_n * windowDom2 ξ := by
    intro ξ hξ
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · have hW0 : W_n 0 = 0 := by simp [W_n]
      rw [hW0, mul_zero]
      exact mul_nonneg hC_win_n_nn (windowDom2_nonneg 0)
    · have hξ_abs_pos : 0 < |ξ| := abs_pos.mpr hξ0
      have hW_le : W_n ξ ≤ 1 / (Real.pi * |ξ|) := min_le_left _ _
      have hξ_c : |ξ| ≤ c * Real.sqrt (n : ℝ) := by rwa [← hρ_n_def]
      have hw := hwin_raw hn6 hξ_c
      dsimp only at hw
      rw [← hcf n hn_pos (-(2 * Real.pi * ξ))] at hw
      change (n : ℝ) * gap ξ ≤ _ at hw
      set θ : ℝ := -(2 * Real.pi * ξ)
      set s : ℝ := (Real.sqrt (n : ℝ))⁻¹ * θ
      have habs_θ : |θ| = 2 * Real.pi * |ξ| := by
        dsimp [θ]; rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hs4_eq : (n : ℝ) ^ 2 * |s| ^ 4 = 16 * Real.pi ^ 4 * |ξ| ^ 4 := by
        dsimp [s]
        rw [abs_mul, abs_inv, abs_of_pos hsn_pos, habs_θ, mul_pow, inv_pow]
        have h4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
          calc Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
            _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hnR_pos.le]
        rw [h4]
        field_simp [hnR_pos.ne']
        ring
      have hexp_half : Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) ≤
          Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hnn : 0 ≤ Real.pi ^ 2 * ξ ^ 2 := by positivity
        linarith
      -- Bound the Peano term on `|ξ| ≤ R` vs `|ξ| > R`
      have hpeano_piece : Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) *
            ((n : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖) ≤
          Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
            (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4) := by
        rcases le_or_gt |ξ| R with hξR | hξR
        · have hs_le_s₀ : |s| ≤ s₀ := by
            have h1 : 2 * Real.pi * R / s₀ ≤ Real.sqrt (n : ℝ) := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * R / s₀)]
              exact Real.sqrt_le_sqrt hn_s₀
            have h2 : 2 * Real.pi * R ≤ Real.sqrt (n : ℝ) * s₀ := (div_le_iff₀ hs₀_pos).mp h1
            dsimp [s]
            rw [abs_mul, abs_inv, abs_of_pos hsn_pos, habs_θ]
            rw [inv_mul_le_iff₀ hsn_pos]
            exact (mul_le_mul_of_nonneg_left hξR (by positivity)).trans h2
          have hr_loc := hs₀_bd s hs_le_s₀
          calc Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) * ((n : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖)
              ≤ Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) * ((n : ℝ) ^ 2 * (δ_η * |s| ^ 4)) :=
                mul_le_mul hexp_half (mul_le_mul_of_nonneg_left hr_loc (by positivity))
                  (by positivity) (Real.exp_pos _).le
            _ = Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) * (16 * Real.pi ^ 4 * δ_η * |ξ| ^ 4) := by
                have hrearr : (n : ℝ) ^ 2 * (δ_η * |s| ^ 4) =
                    δ_η * ((n : ℝ) ^ 2 * |s| ^ 4) := by ring
                rw [hrearr, hs4_eq]; ring
            _ ≤ Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                have hpos_r : 0 ≤ C_η * R_target⁻¹ := by positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
        · have hr_gl := hC_η_bd s
          have hexp_split : Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) ≤
              R_target⁻¹ * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) := by
            have hR2_le : R ^ 2 ≤ ξ ^ 2 := by
              rw [← sq_abs ξ]; exact pow_le_pow_left₀ hR_pos.le hξR.le 2
            have heq_e : Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) =
                Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hle_R : Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) ≤ R_target⁻¹ := by
              refine (Real.exp_le_exp.mpr ?_).trans hexp_R_le
              have hmul := mul_le_mul_of_nonneg_left hR2_le (by positivity : 0 ≤ Real.pi ^ 2 / 4)
              linarith
            rw [heq_e]
            exact mul_le_mul_of_nonneg_right hle_R (Real.exp_pos _).le
          calc Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) * ((n : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖)
              ≤ (R_target⁻¹ * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2))) *
                  ((n : ℝ) ^ 2 * (C_η * |s| ^ 4)) :=
                mul_le_mul hexp_split (mul_le_mul_of_nonneg_left hr_gl (by positivity))
                  (by positivity) (by positivity)
            _ = Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  (16 * Real.pi ^ 4 * (C_η * R_target⁻¹) * |ξ| ^ 4) := by
                have hrearr : (n : ℝ) ^ 2 * (C_η * |s| ^ 4) =
                    C_η * ((n : ℝ) ^ 2 * |s| ^ 4) := by ring
                rw [hrearr, hs4_eq]; ring
            _ ≤ Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith [hδ_η_pos]) (by positivity))
                  (by positivity)
      -- Bound the `(√n)⁻¹` remainder piece
      have hrem_piece : Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) *
            (K_rem * (Real.sqrt (n : ℝ))⁻¹ * (|θ| ^ 4 + |θ| ^ 9)) ≤
          Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
            ((K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4)) *
              (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 4 + |ξ| ^ 9)) := by
        have hθ49 : |θ| ^ 4 + |θ| ^ 9 ≤
            ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4) * (|ξ| ^ 4 + |ξ| ^ 9) := by
          rw [habs_θ, mul_pow, mul_pow]
          have h1 : 0 ≤ (2 * Real.pi) ^ 9 * |ξ| ^ 4 := by positivity
          have h2 : 0 ≤ (2 * Real.pi) ^ 4 * |ξ| ^ 9 := by positivity
          linarith
        refine mul_le_mul hexp_half ?_ (by positivity) (Real.exp_pos _).le
        calc K_rem * (Real.sqrt (n : ℝ))⁻¹ * (|θ| ^ 4 + |θ| ^ 9)
            ≤ K_rem * (Real.sqrt (n : ℝ))⁻¹ *
                (((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4) * (|ξ| ^ 4 + |ξ| ^ 9)) :=
              mul_le_mul_of_nonneg_left hθ49 (by positivity)
          _ = (K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4)) *
                (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 4 + |ξ| ^ 9) := by ring
      -- Divide by `n` and multiply by `1 / (π * |ξ|)`
      have hgap_bd : gap ξ ≤ (n : ℝ)⁻¹ * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
          (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4 +
            (K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4)) *
              (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 4 + |ξ| ^ 9)) := by
        have hsum : (n : ℝ) * gap ξ ≤
            Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
              (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4) +
            Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
              ((K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4)) *
                (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 4 + |ξ| ^ 9)) := by
          calc (n : ℝ) * gap ξ
              ≤ Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) *
                  ((n : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖ +
                    K_rem * (Real.sqrt (n : ℝ))⁻¹ * (|θ| ^ 4 + |θ| ^ 9)) := hw
            _ = Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) * ((n : ℝ) ^ 2 * ‖peanoRem4 μ γ₃ γ₄ s‖) +
                  Real.exp (-(Real.pi ^ 2 * ξ ^ 2 / 2)) *
                    (K_rem * (Real.sqrt (n : ℝ))⁻¹ * (|θ| ^ 4 + |θ| ^ 9)) := mul_add _ _ _
            _ ≤ Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4) +
                Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  ((K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4)) *
                    (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 4 + |ξ| ^ 9)) :=
                  add_le_add hpeano_piece hrem_piece
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hnR_pos).le
        rw [inv_mul_cancel_left₀ hnR_pos.ne'] at hmul
        refine hmul.trans_eq ?_
        ring
      calc gap ξ * W_n ξ
          ≤ gap ξ * (1 / (Real.pi * |ξ|)) :=
            mul_le_mul_of_nonneg_left hW_le (norm_nonneg _)
        _ ≤ (n : ℝ)⁻¹ * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
              (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4 +
                (K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4)) *
                  (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 4 + |ξ| ^ 9)) *
              (1 / (Real.pi * |ξ|)) :=
            mul_le_mul_of_nonneg_right hgap_bd (by positivity)
        _ ≤ C_win_n * windowDom2 ξ := by
            have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
            have hξ0' : |ξ| ≠ 0 := hξ_abs_pos.ne'
            have halg : (n : ℝ)⁻¹ * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  (16 * Real.pi ^ 4 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 4 +
                    (K_rem * ((2 * Real.pi) ^ 9 + (2 * Real.pi) ^ 4)) *
                      (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 4 + |ξ| ^ 9)) *
                  (1 / (Real.pi * |ξ|)) =
                (n : ℝ)⁻¹ * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                  (16 * Real.pi ^ 3 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 3 +
                    K_win_rem * (Real.sqrt (n : ℝ))⁻¹ * (|ξ| ^ 3 + |ξ| ^ 8)) := by
              rw [hK_win_rem_def]
              field_simp [hπ0, hξ0']
            rw [halg, hC_win_n_def]
            unfold windowDom2
            have hξ8_nn : 0 ≤ (n : ℝ)⁻¹ * Real.exp (-((Real.pi ^ 2 / 4) * ξ ^ 2)) *
                (16 * Real.pi ^ 3 * (δ_η + C_η * R_target⁻¹) * |ξ| ^ 8) := by positivity
            linarith [hξ8_nn]
  -- Pointwise tail bound on `|ξ| ≥ ρ_n`
  obtain ⟨M_n, hM_n_nn, hM_n_def⟩ :
      ∃ M_n : ℝ, 0 ≤ M_n ∧ M_n = cr ^ n + C_tail * d_exp ^ n :=
    ⟨_, by positivity, rfl⟩
  have hpt_tail : ∀ ξ : ℝ, ρ_n ≤ |ξ| → gap ξ ≤ M_n := by
    intro ξ hξ
    have h1 : ‖charFun (P_n n) (-(2 * Real.pi * ξ))‖ ≤ cr ^ n := by
      rw [hcf n hn_pos, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
      have harg : 2 * Real.pi * c ≤ |(Real.sqrt (n : ℝ))⁻¹ * -(2 * Real.pi * ξ)| := by
        rw [abs_mul, abs_inv, abs_of_pos hsn_pos, abs_neg, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have hmul := mul_le_mul_of_nonneg_left hξ (inv_pos.mpr hsn_pos).le
        rw [hρ_n_def] at hmul
        have hc_le : c ≤ (Real.sqrt (n : ℝ))⁻¹ * |ξ| := by
          have hcanc : (Real.sqrt (n : ℝ))⁻¹ * (c * Real.sqrt (n : ℝ)) = c := by
            field_simp [hsn_pos.ne']
          linarith
        calc 2 * Real.pi * c ≤ 2 * Real.pi * ((Real.sqrt (n : ℝ))⁻¹ * |ξ|) :=
              mul_le_mul_of_nonneg_left hc_le (by positivity)
          _ = (Real.sqrt (n : ℝ))⁻¹ * (2 * Real.pi * |ξ|) := by ring
      exact (hcr0_bd _ harg).trans hcr_ge
    have h2 : ‖StatLean.HypothesisTesting.charFunDensity (edgeworthDensity2 γ₃ γ₄ n)
        (-(2 * Real.pi * ξ))‖ ≤ C_tail * d_exp ^ n := by
      refine (hC_tail n (-(2 * Real.pi * ξ))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC_tail0
      rw [hd_def, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hξ2 : (c * Real.sqrt (n : ℝ)) ^ 2 ≤ ξ ^ 2 := by
        rw [← sq_abs ξ, ← hρ_n_def]; exact pow_le_pow_left₀ hρ_n_pos.le hξ 2
      have h4 : (-(2 * Real.pi * ξ)) ^ 2 / 4 = Real.pi ^ 2 * ξ ^ 2 := by ring
      have hc2n : (c * Real.sqrt (n : ℝ)) ^ 2 = c ^ 2 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hnR_pos.le]
      rw [h4]
      have hmul := mul_le_mul_of_nonneg_left hξ2 (sq_nonneg Real.pi)
      rw [hc2n] at hmul
      linarith
    rw [hM_n_def]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  -- Integrability and split of `∫ gap ξ * W_n ξ`
  have hWin_meas : MeasurableSet {ξ : ℝ | |ξ| ≤ ρ_n} :=
    measurableSet_le (by fun_prop) measurable_const
  have hTail_meas : MeasurableSet {ξ : ℝ | ρ_n ≤ |ξ|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hprod_meas : AEStronglyMeasurable (fun ξ : ℝ => gap ξ * W_n ξ) volume :=
    hgap_meas.mul (by dsimp [W_n]; fun_prop)
  have hWin_int : IntegrableOn (fun ξ : ℝ => gap ξ * W_n ξ) {ξ : ℝ | |ξ| ≤ ρ_n} := by
    refine (integrable_windowDom2.const_mul C_win_n).integrableOn.mono' hprod_meas.restrict ?_
    filter_upwards [ae_restrict_mem hWin_meas] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hW_nn ξ))]
    exact hpt_win ξ hξ
  have hTail_int : IntegrableOn (fun ξ : ℝ => gap ξ * W_n ξ) {ξ : ℝ | ρ_n ≤ |ξ|} := by
    refine ((StatLean.HypothesisTesting.integrableOn_esseenWeight_tail hδ_n_pos hρ_n_pos).const_mul
      M_n).mono' hprod_meas.restrict ?_
    filter_upwards [ae_restrict_mem hTail_meas] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hW_nn ξ))]
    exact mul_le_mul_of_nonneg_right (hpt_tail ξ hξ) (hW_nn ξ)
  have hInt_all : Integrable (fun ξ : ℝ => gap ξ * W_n ξ) := by
    rw [← integrableOn_univ]
    have hcov : {ξ : ℝ | |ξ| ≤ ρ_n} ∪ {ξ : ℝ | ρ_n ≤ |ξ|} = Set.univ := by
      ext ξ; simp [le_total |ξ| ρ_n]
    rw [← hcov]
    exact hWin_int.union hTail_int
  have hsplit_int : (∫ ξ : ℝ, gap ξ * W_n ξ) ≤
      C_win_n * (∫ ξ : ℝ, windowDom2 ξ) + 2 * M_n / (δ_n * Real.pi ^ 2 * ρ_n) := by
    have h1 := integral_add_compl hWin_meas hInt_all
    have hb_win : (∫ ξ in {ξ : ℝ | |ξ| ≤ ρ_n}, gap ξ * W_n ξ) ≤
        C_win_n * ∫ ξ : ℝ, windowDom2 ξ := by
      calc (∫ ξ in {ξ : ℝ | |ξ| ≤ ρ_n}, gap ξ * W_n ξ)
          ≤ ∫ ξ in {ξ : ℝ | |ξ| ≤ ρ_n}, C_win_n * windowDom2 ξ :=
            setIntegral_mono_on hWin_int (integrable_windowDom2.const_mul C_win_n).integrableOn
              hWin_meas hpt_win
        _ ≤ ∫ ξ : ℝ, C_win_n * windowDom2 ξ :=
            setIntegral_le_integral (integrable_windowDom2.const_mul C_win_n)
              (ae_of_all _ fun ξ => mul_nonneg hC_win_n_nn (windowDom2_nonneg ξ))
        _ = C_win_n * ∫ ξ : ℝ, windowDom2 ξ := integral_const_mul _ _
    have hb_tail : (∫ ξ in ({ξ : ℝ | |ξ| ≤ ρ_n})ᶜ, gap ξ * W_n ξ) ≤
        2 * M_n / (δ_n * Real.pi ^ 2 * ρ_n) := by
      have hsub : ({ξ : ℝ | |ξ| ≤ ρ_n})ᶜ ⊆ {ξ : ℝ | ρ_n ≤ |ξ|} := fun ξ hξ => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hξ
        exact hξ.le
      calc (∫ ξ in ({ξ : ℝ | |ξ| ≤ ρ_n})ᶜ, gap ξ * W_n ξ)
          ≤ ∫ ξ in {ξ : ℝ | ρ_n ≤ |ξ|}, gap ξ * W_n ξ :=
            setIntegral_mono_set hTail_int
              (ae_of_all _ fun ξ => mul_nonneg (norm_nonneg _) (hW_nn ξ)) hsub.eventuallyLE
        _ ≤ 2 * M_n / (δ_n * Real.pi ^ 2 * ρ_n) :=
            StatLean.HypothesisTesting.setIntegral_mul_esseenWeight_tail_le hδ_n_pos hρ_n_pos
              hgap_meas (fun _ => norm_nonneg _) hpt_tail
    linarith
  -- Apply `abs_measure_Iic_sub_densityCDF_le_charFun`
  have hesseen := StatLean.HypothesisTesting.abs_measure_Iic_sub_densityCDF_le_charFun
    (P := P_n n) (integrable_edgeworthDensity2 γ₃ γ₄ n) hδ_n_pos (hA_tv n) hInt_all x
  rw [densityCDF_edgeworthDensity2] at hesseen
  -- Verify each of the 4 error slots is `≤ (ε₀ / 4) * (n : ℝ)⁻¹` (or `ε₀ / 8` + `ε₀ / 8`)
  have hslot_smooth : 2 * (A * δ_n) ≤ (ε₀ / 4) * (n : ℝ)⁻¹ := by
    rw [hδ_n_def, hε_δ_def]
    have hA_le : 2 * A / (8 * (A + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc 2 * (A * (ε₀ / (8 * (A + 1)) * (n : ℝ)⁻¹))
        = (2 * A / (8 * (A + 1))) * (ε₀ * (n : ℝ)⁻¹) := by ring
      _ ≤ (1 / 4) * (ε₀ * (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = (ε₀ / 4) * (n : ℝ)⁻¹ := by ring
  have hslot_win1 : (n : ℝ)⁻¹ * (16 * Real.pi ^ 3 * (δ_η + C_η * R_target⁻¹)) *
      (∫ ξ : ℝ, windowDom2 ξ) ≤ (ε₀ / 4) * (n : ℝ)⁻¹ := by
    have hp1 : 16 * Real.pi ^ 3 * δ_η * I_dom = ε₀ / 8 := by
      rw [hδ_η_def]
      have hπ0 : Real.pi ^ 3 ≠ 0 := by positivity
      field_simp [hπ0, hI_dom_pos.ne']; ring
    have hp2 : 16 * Real.pi ^ 3 * (C_η * R_target⁻¹) * I_dom ≤ ε₀ / 8 := by
      have hinv : R_target⁻¹ ≤ ε₀ / (128 * Real.pi ^ 3 * C_η * I_dom) := by
        have hp : 0 < 128 * Real.pi ^ 3 * C_η * I_dom / ε₀ := by positivity
        simpa [one_div] using inv_anti₀ hp hR_target_ge
      calc 16 * Real.pi ^ 3 * (C_η * R_target⁻¹) * I_dom
          ≤ 16 * Real.pi ^ 3 * (C_η * (ε₀ / (128 * Real.pi ^ 3 * C_η * I_dom))) * I_dom :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hC_η_pos.le)
                (by positivity)) hI_dom_pos.le
        _ = ε₀ / 8 := by
            have hπ0 : Real.pi ^ 3 ≠ 0 := by positivity
            field_simp [hπ0, hC_η_pos.ne', hI_dom_pos.ne']; ring
    calc (n : ℝ)⁻¹ * (16 * Real.pi ^ 3 * (δ_η + C_η * R_target⁻¹)) * (∫ ξ : ℝ, windowDom2 ξ)
        ≤ (n : ℝ)⁻¹ * (16 * Real.pi ^ 3 * (δ_η + C_η * R_target⁻¹)) * I_dom :=
          mul_le_mul_of_nonneg_left hI_le (by positivity)
      _ = (n : ℝ)⁻¹ * (16 * Real.pi ^ 3 * δ_η * I_dom +
            16 * Real.pi ^ 3 * (C_η * R_target⁻¹) * I_dom) := by ring
      _ ≤ (n : ℝ)⁻¹ * (ε₀ / 8 + ε₀ / 8) :=
          mul_le_mul_of_nonneg_left (by linarith [hp1, hp2]) (by positivity)
      _ = (ε₀ / 4) * (n : ℝ)⁻¹ := by ring
  have hslot_win2 : (n : ℝ)⁻¹ * (K_win_rem * (Real.sqrt (n : ℝ))⁻¹) *
      (∫ ξ : ℝ, windowDom2 ξ) ≤ (ε₀ / 4) * (n : ℝ)⁻¹ := by
    have hsn_ge : 4 * K_win_rem * I_dom / ε₀ ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * K_win_rem * I_dom / ε₀)]
      exact Real.sqrt_le_sqrt hn_rem
    have hinv : (Real.sqrt (n : ℝ))⁻¹ ≤ ε₀ / (4 * K_win_rem * I_dom) := by
      have hp : 0 < 4 * K_win_rem * I_dom / ε₀ := by positivity
      simpa [one_div] using inv_anti₀ hp hsn_ge
    calc (n : ℝ)⁻¹ * (K_win_rem * (Real.sqrt (n : ℝ))⁻¹) * (∫ ξ : ℝ, windowDom2 ξ)
        ≤ (n : ℝ)⁻¹ * (K_win_rem * (ε₀ / (4 * K_win_rem * I_dom))) * I_dom :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv hK_win_rem_pos.le) (by positivity))
            hI_le hIdom_nn (by positivity)
      _ = (ε₀ / 4) * (n : ℝ)⁻¹ := by
          field_simp [hK_win_rem_pos.ne', hI_dom_pos.ne']
  have hslot_tail : 2 * M_n / (δ_n * Real.pi ^ 2 * ρ_n) ≤ (ε₀ / 4) * (n : ℝ)⁻¹ := by
    have hsn_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right hnR_pos.le h1
      simpa [Real.sqrt_sq hnR_pos.le] using Real.sqrt_le_sqrt hsq
    have hn3_M : (n : ℝ) ^ 3 * M_n ≤ C_cr + C_tail * C_de := by
      have h2 : (n : ℝ) ^ 3 * (C_tail * d_exp ^ n) = C_tail * ((n : ℝ) ^ 3 * d_exp ^ n) := by ring
      rw [hM_n_def, mul_add, h2]
      exact add_le_add (hC_cr n) (mul_le_mul_of_nonneg_left (hC_de n) hC_tail0)
    have hn2_snM : (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * M_n) ≤ C_cr + C_tail * C_de := by
      have hsn_n : (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hsn_le_n (by positivity)
          _ = (n : ℝ) ^ 3 := by ring
      calc (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * M_n)
          = ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) * M_n := by ring
        _ ≤ (n : ℝ) ^ 3 * M_n := mul_le_mul_of_nonneg_right hsn_n hM_n_nn
        _ ≤ C_cr + C_tail * C_de := hn3_M
    have hsnM : Real.sqrt (n : ℝ) * M_n ≤ (C_cr + C_tail * C_de) * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hn2_snM
        (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹)
      have hcanc : ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * M_n)) =
          Real.sqrt (n : ℝ) * M_n := by
        field_simp [hnR_pos.ne']
      rw [hcanc] at hmul
      linarith
    have hrew : 2 * M_n / (δ_n * Real.pi ^ 2 * ρ_n) =
        (2 / (ε_δ * Real.pi ^ 2 * c)) * (Real.sqrt (n : ℝ) * M_n) := by
      rw [hδ_n_def, hρ_n_def]
      have hsq_inv : (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hnR_pos.le]
      rw [hsq_inv]
      field_simp [hε_δ_pos.ne', Real.pi_ne_zero, hc_pos.ne', hsn_pos.ne']
    have hinv_n : (n : ℝ)⁻¹ ≤ ε₀ / (4 * K_tail_all) := by
      have hp : 0 < 4 * K_tail_all / ε₀ := by positivity
      simpa [one_div] using inv_anti₀ hp hn_tail
    rw [hrew]
    calc (2 / (ε_δ * Real.pi ^ 2 * c)) * (Real.sqrt (n : ℝ) * M_n)
        ≤ (2 / (ε_δ * Real.pi ^ 2 * c)) *
            ((C_cr + C_tail * C_de) * (n : ℝ)⁻¹ * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hsnM (by positivity)
      _ = (K_tail_all * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ := by
          rw [hK_tail_all_def]; ring
      _ ≤ (K_tail_all * (ε₀ / (4 * K_tail_all))) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_n hK_tail_all_pos.le) (by positivity)
      _ = (ε₀ / 4) * (n : ℝ)⁻¹ := by
          field_simp [hK_tail_all_pos.ne']
  have hC_win_split : C_win_n * (∫ ξ : ℝ, windowDom2 ξ) =
      (n : ℝ)⁻¹ * (16 * Real.pi ^ 3 * (δ_η + C_η * R_target⁻¹)) * (∫ ξ : ℝ, windowDom2 ξ) +
        (n : ℝ)⁻¹ * (K_win_rem * (Real.sqrt (n : ℝ))⁻¹) * (∫ ξ : ℝ, windowDom2 ξ) := by
    rw [hC_win_n_def]; ring
  change |(P_n n (Set.Iic x)).toReal - edgeworthCDF2 γ₃ γ₄ n x| ≤
    (∫ ξ : ℝ, gap ξ * W_n ξ) + 2 * (A * δ_n) at hesseen
  linarith [hesseen, hsplit_int, hC_win_split, hslot_smooth, hslot_win1, hslot_win2, hslot_tail]

/-! ### Part 5: Standardization Reduction, Cumulant Identities, and Public Theorems -/

private lemma isProbMeasure_map_of_aem {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma integrable_pow_of_memLp_four_id {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF4 : MemLp (fun t : ℝ => t) 4 F) {r : ℕ} (hr : r ≤ 4) :
    Integrable (fun t : ℝ => t ^ r) F := by
  have hF4' : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) F := hF4
  have hint4 : Integrable (fun t : ℝ => |t| ^ 4) F := by
    simpa [Real.norm_eq_abs] using hF4'.integrable_norm_pow'
  refine ((integrable_const (1 : ℝ)).add hint4).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_total |t| 1 with ht1 | ht1
  · linarith [pow_le_one₀ (abs_nonneg t) ht1 (n := r),
      show (0 : ℝ) ≤ |t| ^ 4 from by positivity]
  · linarith [pow_le_pow_right₀ ht1 hr]

private lemma integrable_id_of_memLp_four_id {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF4 : MemLp (fun t : ℝ => t) 4 F) :
    Integrable (fun t : ℝ => t) F := by
  simpa using integrable_pow_of_memLp_four_id hF4 (r := 1) (by omega)

private lemma mobiusCumulant_eq_centredLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hL4 : MemLp Z 4 P)
    {j : ℕ} (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    StatLean.AsymptoticStatistics.Cumulant.cumulant Z j P =
      StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) j
        (StatLean.HypothesisTesting.centredLaw (P.map Z)) := by
  have hZaem : AEMeasurable Z P := hL4.aestronglyMeasurable.aemeasurable
  let F : Measure ℝ := P.map Z
  have : IsProbabilityMeasure F := isProbMeasure_map_of_aem hZaem
  have hF4 : MemLp (fun t : ℝ => t) 4 F :=
    (memLp_map_measure_iff (by fun_prop) hZaem).mpr hL4
  have hmap1 : StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) j F =
      StatLean.AsymptoticStatistics.Cumulant.cumulant Z j P :=
    StatLean.AsymptoticStatistics.Cumulant.cumulant_map P hZaem id measurable_id j
  have hmap2 : StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) j
        (StatLean.HypothesisTesting.centredLaw F) =
      StatLean.AsymptoticStatistics.Cumulant.cumulant (fun t : ℝ => id t + -(∫ s, s ∂F)) j F := by
    rw [StatLean.HypothesisTesting.centredLaw,
      StatLean.AsymptoticStatistics.Cumulant.cumulant_map F (by fun_prop) id measurable_id j]
    rfl
  rw [← hmap1, hmap2, StatLean.AsymptoticStatistics.Cumulant.cumulant_add_const id measurable_id
    (-(∫ s, s ∂F)) hj2 F (fun r hr => integrable_pow_of_memLp_four_id hF4 (hr.trans hj4))]

private lemma integral_pow_centredLaw_eq_centralMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZaem : AEMeasurable Z P) (k : ℕ) :
    (∫ x, x ^ k ∂(StatLean.HypothesisTesting.centredLaw (P.map Z))) = centralMoment Z k P := by
  let F : Measure ℝ := P.map Z
  have : IsProbabilityMeasure F := isProbMeasure_map_of_aem hZaem
  have hm : (∫ s, s ∂F) = P[Z] := integral_map hZaem (by fun_prop)
  rw [StatLean.HypothesisTesting.integral_centredLaw F (g := fun x : ℝ => x ^ k) (by fun_prop),
    hm, integral_map hZaem (by fun_prop)]
  rfl

private lemma mobiusCumulant_three_eq_centralMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hL4 : MemLp Z 4 P) :
    StatLean.AsymptoticStatistics.Cumulant.cumulant Z 3 P = centralMoment Z 3 P := by
  have hZaem : AEMeasurable Z P := hL4.aestronglyMeasurable.aemeasurable
  let F : Measure ℝ := P.map Z
  have : IsProbabilityMeasure F := isProbMeasure_map_of_aem hZaem
  have hF4 : MemLp (fun t : ℝ => t) 4 F :=
    (memLp_map_measure_iff (by fun_prop) hZaem).mpr hL4
  let Fc : Measure ℝ := StatLean.HypothesisTesting.centredLaw F
  have hm1 : (∫ x, x ∂Fc) = 0 :=
    StatLean.HypothesisTesting.integral_id_centredLaw F (integrable_id_of_memLp_four_id hF4)
  have hk1 : StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) 1 Fc = 0 := by
    rw [StatLean.AsymptoticStatistics.Cumulant.cumulant_one]; exact hm1
  have hrec := StatLean.AsymptoticStatistics.Cumulant.moment_recursion Fc (id : ℝ → ℝ) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose, id_eq] at hrec
  norm_num [integral_const, probReal_univ] at hrec
  rw [mobiusCumulant_eq_centredLaw hL4 (by omega) (by omega),
    ← integral_pow_centredLaw_eq_centralMoment hZaem 3]
  change StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) 3 Fc = ∫ x, x ^ 3 ∂Fc
  rw [hk1, hm1] at hrec
  linarith

private lemma mobiusCumulant_four_eq_centralMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hL4 : MemLp Z 4 P) :
    StatLean.AsymptoticStatistics.Cumulant.cumulant Z 4 P =
      centralMoment Z 4 P - 3 * Var[Z; P] ^ 2 := by
  have hZaem : AEMeasurable Z P := hL4.aestronglyMeasurable.aemeasurable
  let F : Measure ℝ := P.map Z
  have : IsProbabilityMeasure F := isProbMeasure_map_of_aem hZaem
  have hF4 : MemLp (fun t : ℝ => t) 4 F :=
    (memLp_map_measure_iff (by fun_prop) hZaem).mpr hL4
  let Fc : Measure ℝ := StatLean.HypothesisTesting.centredLaw F
  have hm1 : (∫ x, x ∂Fc) = 0 :=
    StatLean.HypothesisTesting.integral_id_centredLaw F (integrable_id_of_memLp_four_id hF4)
  have hk1 : StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) 1 Fc = 0 := by
    rw [StatLean.AsymptoticStatistics.Cumulant.cumulant_one]; exact hm1
  have hvarF : Var[fun t : ℝ => t; F] = Var[Z; P] :=
    variance_map aemeasurable_id hZaem
  have hm2 : (∫ x, x ^ 2 ∂Fc) = Var[Z; P] := by
    rw [StatLean.HypothesisTesting.integral_sq_centredLaw F, hvarF]
  have hk2 : StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) 2 Fc = Var[Z; P] := by
    have heq := mobiusCumulant_eq_centredLaw hL4 (j := 2) (by omega) (by omega)
    have h2 : StatLean.AsymptoticStatistics.Cumulant.cumulant Z 2 P = Var[Z; P] :=
      StatLean.AsymptoticStatistics.Cumulant.cumulant_two_eq_variance
        (hL4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    linarith
  have hrec := StatLean.AsymptoticStatistics.Cumulant.moment_recursion Fc (id : ℝ → ℝ) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose, id_eq] at hrec
  norm_num [integral_const, probReal_univ] at hrec
  rw [mobiusCumulant_eq_centredLaw hL4 (by omega) le_rfl,
    ← integral_pow_centredLaw_eq_centralMoment hZaem 4]
  change StatLean.AsymptoticStatistics.Cumulant.cumulant (id : ℝ → ℝ) 4 Fc =
    (∫ x, x ^ 4 ∂Fc) - 3 * Var[Z; P] ^ 2
  rw [hk1, hk2, hm1, hm2] at hrec
  linarith

private lemma cramerCondition_scale_centredLaw {F : Measure ℝ} [IsProbabilityMeasure F]
    {σ : ℝ} (hσ : 0 < σ) (hCramer : StatLean.HypothesisTesting.CramerCondition F) :
    StatLean.HypothesisTesting.CramerCondition
      ((StatLean.HypothesisTesting.centredLaw F).map (fun z : ℝ => σ⁻¹ * z)) := by
  obtain ⟨cr, hcr1, hcr⟩ :=
    StatLean.HypothesisTesting.exists_bound_lt_one_of_cramer
      (StatLean.HypothesisTesting.cramerCondition_centredLaw F hCramer) one_pos
  refine ⟨cr, hcr1, Filter.mem_of_superset (isCompact_Icc (a := -σ) (b := σ)).compl_mem_cocompact
    fun s hs => ?_⟩
  change ‖charFun ((StatLean.HypothesisTesting.centredLaw F).map (fun z : ℝ => σ⁻¹ * z)) s‖ ≤ cr
  rw [charFun_map_mul]
  refine hcr (σ⁻¹ * s) ?_
  have hlt : σ < |s| := by
    by_contra hle
    push Not at hle
    exact hs (abs_le.mp hle)
  rw [abs_mul, abs_inv, abs_of_pos hσ]
  have hmul := mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr hσ).le
  rwa [inv_mul_cancel₀ hσ.ne'] at hmul

/-- PSE Result (9.8 Edgeworth expansion of the sample mean).
Uniform two-term `o(n⁻¹)` Edgeworth expansion `(9.11)` of the standardized sample mean
`Z_n = √n (X̄_n - μ) / σ` for an i.i.d. sequence with finite fourth moment `MemLp (X 0) 4 P`,
positive variance `0 < Var[X 0; P]`, and Cramér's condition
`CramerCondition (P.map (X 0))`, stated with the standardized cumulants `κ₃ / σ³` and `κ₄ / σ⁴`
(where `κ₃` and `κ₄` are the third and fourth set-partition cumulants of `X 0`, defined under
finite moments alone without requiring a moment generating function). -/
theorem result_9_8_edgeworth_expansion_sample_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hL4 : MemLp (X 0) 4 P)
    (hvar : 0 < Var[X 0; P])
    (hCramer : StatLean.HypothesisTesting.CramerCondition (P.map (X 0))) :
    let σ : ℝ := Real.sqrt Var[X 0; P]
    let κ₃ : ℝ := StatLean.AsymptoticStatistics.Cumulant.cumulant (X 0) 3 P
    let κ₄ : ℝ := StatLean.AsymptoticStatistics.Cumulant.cumulant (X 0) 4 P
    (fun n : ℕ =>
      ⨆ x : ℝ,
        |P.real {ω |
            Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - P[X 0]) / σ ≤ x} -
          (ProbabilityTheory.cdf (gaussianReal 0 1) x -
            (Real.sqrt (n : ℝ))⁻¹ * (κ₃ / (6 * σ ^ 3)) *
              Polynomial.aeval x (Polynomial.hermite 2) * gaussianPDFReal 0 1 x -
            (n : ℝ)⁻¹ *
              ((κ₄ / (24 * σ ^ 4)) * Polynomial.aeval x (Polynomial.hermite 3) +
                (κ₃ ^ 2 / (72 * σ ^ 6)) * Polynomial.aeval x (Polynomial.hermite 5)) *
              gaussianPDFReal 0 1 x)|)
      =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  dsimp only
  set σ : ℝ := Real.sqrt Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ2 : σ ^ 2 = Var[X 0; P] := Real.sq_sqrt hvar.le
  set κ₃ : ℝ := StatLean.AsymptoticStatistics.Cumulant.cumulant (X 0) 3 P
  set κ₄ : ℝ := StatLean.AsymptoticStatistics.Cumulant.cumulant (X 0) 4 P
  set γ₃ : ℝ := κ₃ / σ ^ 3
  set γ₄ : ℝ := κ₄ / σ ^ 4
  have hX0_aem : AEMeasurable (X 0) P := hL4.aestronglyMeasurable.aemeasurable
  let F : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure F := isProbMeasure_map_of_aem hX0_aem
  have hF4 : MemLp (fun t : ℝ => t) 4 F :=
    (memLp_map_measure_iff (by fun_prop) hX0_aem).mpr hL4
  let Fc : Measure ℝ := StatLean.HypothesisTesting.centredLaw F
  have hFc4 : MemLp (fun z : ℝ => z) 4 Fc :=
    StatLean.HypothesisTesting.memLp_four_centredLaw F hF4
  -- Standardized i.i.d. sequence `Y i = g_std ∘ X i` and its common law `μ`
  let g_std : ℝ → ℝ := fun u => σ⁻¹ * (u - P[X 0])
  have hg_std_meas : Measurable g_std := by dsimp [g_std]; fun_prop
  let Y : ℕ → Ω → ℝ := fun i => g_std ∘ X i
  have hindepY : iIndepFun Y P := hindep.comp (fun _ => g_std) (fun _ => hg_std_meas)
  have hidentY : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P :=
    fun i => (hident i).comp hg_std_meas
  let μ : Measure ℝ := P.map (Y 0)
  have hY0_aem : AEMeasurable (Y 0) P := (hidentY 0).aemeasurable_fst
  have : IsProbabilityMeasure μ := isProbMeasure_map_of_aem hY0_aem
  have hμ_eq_scale : μ = Fc.map (fun z : ℝ => σ⁻¹ * z) := by
    have hmF : (∫ s, s ∂F) = P[X 0] := integral_map hX0_aem (by fun_prop)
    have h1 : Fc = P.map (fun ω => X 0 ω - P[X 0]) := by
      dsimp [Fc, F, StatLean.HypothesisTesting.centredLaw]
      rw [hmF, AEMeasurable.map_map_of_aemeasurable
        (by fun_prop : AEMeasurable (fun t : ℝ => t - P[X 0]) (P.map (X 0))) hX0_aem]
      rfl
    rw [h1, AEMeasurable.map_map_of_aemeasurable
      (by fun_prop : AEMeasurable (fun z : ℝ => σ⁻¹ * z) (P.map (fun ω => X 0 ω - P[X 0])))
      ((by fun_prop : Measurable fun t : ℝ => t - P[X 0]).comp_aemeasurable hX0_aem)]
    rfl
  -- Verify all hypotheses of `edgeworth2_standardized` for `μ`
  have hμ_L4 : MemLp (id : ℝ → ℝ) 4 μ := by
    rw [hμ_eq_scale]
    exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr (hFc4.const_mul σ⁻¹)
  have hμ_mean : ∫ y, y ∂μ = 0 := by
    rw [hμ_eq_scale, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
      StatLean.HypothesisTesting.integral_id_centredLaw F (integrable_id_of_memLp_four_id hF4),
      mul_zero]
  have hμ_var : ∫ y, y ^ 2 ∂μ = 1 := by
    have hvarF : Var[fun t : ℝ => t; F] = Var[X 0; P] := variance_map aemeasurable_id hX0_aem
    rw [hμ_eq_scale, integral_map (by fun_prop) (by fun_prop)]
    have hpt : (fun z : ℝ => (σ⁻¹ * z) ^ 2) = fun z => σ⁻¹ ^ 2 * z ^ 2 := by ext z; ring
    rw [hpt, integral_const_mul, StatLean.HypothesisTesting.integral_sq_centredLaw F, hvarF,
      ← hσ2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
  have hμ_3 : ∫ y, y ^ 3 ∂μ = γ₃ := by
    rw [hμ_eq_scale, integral_map (by fun_prop) (by fun_prop)]
    have hpt : (fun z : ℝ => (σ⁻¹ * z) ^ 3) = fun z => σ⁻¹ ^ 3 * z ^ 3 := by ext z; ring
    rw [hpt, integral_const_mul, integral_pow_centredLaw_eq_centralMoment hX0_aem 3,
      ← mobiusCumulant_three_eq_centralMoment hL4]
    dsimp [γ₃, κ₃]; ring
  have hμ_4 : ∫ y, y ^ 4 ∂μ = γ₄ + 3 := by
    rw [hμ_eq_scale, integral_map (by fun_prop) (by fun_prop)]
    have hpt : (fun z : ℝ => (σ⁻¹ * z) ^ 4) = fun z => σ⁻¹ ^ 4 * z ^ 4 := by ext z; ring
    rw [hpt, integral_const_mul, integral_pow_centredLaw_eq_centralMoment hX0_aem 4]
    have hk4 := mobiusCumulant_four_eq_centralMoment hL4
    have hcm4 : centralMoment (X 0) 4 P = κ₄ + 3 * (σ ^ 2) ^ 2 := by
      dsimp [κ₄]; rw [hσ2]; linarith
    rw [hcm4]
    dsimp [γ₄]
    field_simp [hσ_pos.ne']
  have hμ_Cramer : StatLean.HypothesisTesting.CramerCondition μ := by
    rw [hμ_eq_scale]
    exact cramerCondition_scale_centredLaw hσ_pos hCramer
  -- Standardized sum laws `P_n n`
  let S_n : ℕ → Ω → ℝ := fun n ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Y i ω
  have hS_aem : ∀ n : ℕ, AEMeasurable (S_n n) P := fun n =>
    (Finset.aemeasurable_fun_sum _ fun i _ => (hidentY i).aemeasurable_fst).const_mul _
  let P_n : ℕ → Measure ℝ := fun n => P.map (S_n n)
  have : ∀ n : ℕ, IsProbabilityMeasure (P_n n) := fun n =>
    isProbMeasure_map_of_aem (hS_aem n)
  have hcf_Pn : ∀ n : ℕ, 0 < n → ∀ θ : ℝ,
      charFun (P_n n) θ = charFun μ ((Real.sqrt (n : ℝ))⁻¹ * θ) ^ n := by
    intro n _ θ
    exact ProbabilityTheory.charFun_inv_sqrt_mul_sum hindepY hidentY
  have hmain := edgeworth2_standardized hμ_L4 hμ_mean hμ_var hμ_3 hμ_4 hμ_Cramer hcf_Pn
  -- Conclude `=o[atTop] (fun n => (n : ℝ)⁻¹)` via `IsLittleO.of_bound`
  refine Asymptotics.IsLittleO.of_bound fun ε₀ hε₀ => ?_
  filter_upwards [hmain ε₀ hε₀, Filter.eventually_gt_atTop 0] with n hn_bd hn_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  let f_err : ℝ → ℝ := fun x =>
    |P.real {ω |
        Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - P[X 0]) / σ ≤ x} -
      (ProbabilityTheory.cdf (gaussianReal 0 1) x -
        (Real.sqrt (n : ℝ))⁻¹ * (κ₃ / (6 * σ ^ 3)) *
          Polynomial.aeval x (Polynomial.hermite 2) * gaussianPDFReal 0 1 x -
        (n : ℝ)⁻¹ *
          ((κ₄ / (24 * σ ^ 4)) * Polynomial.aeval x (Polynomial.hermite 3) +
            (κ₃ ^ 2 / (72 * σ ^ 6)) * Polynomial.aeval x (Polynomial.hermite 5)) *
          gaussianPDFReal 0 1 x)|
  have hf_eq : ∀ x : ℝ, f_err x = |(P_n n (Set.Iic x)).toReal - edgeworthCDF2 γ₃ γ₄ n x| := by
    intro x
    have hZ_eq : ∀ ω : Ω,
        Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - P[X 0]) / σ = S_n n ω := by
      intro ω
      dsimp [S_n, Y, g_std]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      set r : ℝ := Real.sqrt (n : ℝ)
      have hr2 : (n : ℝ) = r * r := (Real.mul_self_sqrt hnR_pos.le).symm
      have hr_pos : 0 < r := hsn_pos
      rw [hr2]
      field_simp [hr_pos.ne', hσ_pos.ne']
    have hprob : P.real {ω |
          Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - P[X 0]) / σ ≤ x} =
        (P_n n (Set.Iic x)).toReal := by
      have hset : {ω : Ω |
          Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - P[X 0]) / σ ≤ x} =
          S_n n ⁻¹' Set.Iic x := by
        ext ω; simp [hZ_eq ω]
      rw [hset, measureReal_def, Measure.map_apply_of_aemeasurable (hS_aem n) measurableSet_Iic]
    have hcdf : ProbabilityTheory.cdf (gaussianReal 0 1) x -
          (Real.sqrt (n : ℝ))⁻¹ * (κ₃ / (6 * σ ^ 3)) *
            Polynomial.aeval x (Polynomial.hermite 2) * gaussianPDFReal 0 1 x -
          (n : ℝ)⁻¹ *
            ((κ₄ / (24 * σ ^ 4)) * Polynomial.aeval x (Polynomial.hermite 3) +
              (κ₃ ^ 2 / (72 * σ ^ 6)) * Polynomial.aeval x (Polynomial.hermite 5)) *
            gaussianPDFReal 0 1 x = edgeworthCDF2 γ₃ γ₄ n x := by
      unfold edgeworthCDF2
      dsimp [γ₃, γ₄]
      ring
    dsimp [f_err]
    rw [hprob, hcdf]
  have hf_le : ∀ x : ℝ, f_err x ≤ ε₀ * (n : ℝ)⁻¹ := fun x => by
    rw [hf_eq x]; exact hn_bd x
  have hbdd : BddAbove (Set.range f_err) := ⟨ε₀ * (n : ℝ)⁻¹, by rintro _ ⟨x, rfl⟩; exact hf_le x⟩
  have hsup_nn : 0 ≤ ⨆ x : ℝ, f_err x :=
    (abs_nonneg _).trans (le_ciSup hbdd (0 : ℝ))
  have hsup_le : (⨆ x : ℝ, f_err x) ≤ ε₀ * (n : ℝ)⁻¹ := ciSup_le hf_le
  rw [Real.norm_of_nonneg hsup_nn, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  exact hsup_le

/-- PSE Result (9.8 Edgeworth expansion of the sample mean).
Central-moment formulation of `(9.11)`: identical uniform `o(n⁻¹)` two-term Edgeworth expansion
expressed directly in terms of `centralMoment (X 0) 3 P` and
`centralMoment (X 0) 4 P - 3 * Var[X 0; P] ^ 2`. -/
theorem result_9_8_edgeworth_expansion_sample_mean_centralMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hL4 : MemLp (X 0) 4 P)
    (hvar : 0 < Var[X 0; P])
    (hCramer : StatLean.HypothesisTesting.CramerCondition (P.map (X 0))) :
    let σ : ℝ := Real.sqrt Var[X 0; P]
    let κ₃ : ℝ := centralMoment (X 0) 3 P
    let κ₄ : ℝ := centralMoment (X 0) 4 P - 3 * Var[X 0; P] ^ 2
    (fun n : ℕ =>
      ⨆ x : ℝ,
        |P.real {ω |
            Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - P[X 0]) / σ ≤ x} -
          (ProbabilityTheory.cdf (gaussianReal 0 1) x -
            (Real.sqrt (n : ℝ))⁻¹ * (κ₃ / (6 * σ ^ 3)) *
              Polynomial.aeval x (Polynomial.hermite 2) * gaussianPDFReal 0 1 x -
            (n : ℝ)⁻¹ *
              ((κ₄ / (24 * σ ^ 4)) * Polynomial.aeval x (Polynomial.hermite 3) +
                (κ₃ ^ 2 / (72 * σ ^ 6)) * Polynomial.aeval x (Polynomial.hermite 5)) *
              gaussianPDFReal 0 1 x)|)
      =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  have h := result_9_8_edgeworth_expansion_sample_mean hindep hident hL4 hvar hCramer
  dsimp only at h ⊢
  rwa [mobiusCumulant_three_eq_centralMoment hL4, mobiusCumulant_four_eq_centralMoment hL4] at h

/-- PSE Result (9.8 Edgeworth expansion of the sample mean).
CGF-cumulant formulation of `(9.11)`: when the moment generating function of `X 0` is finite in a
neighborhood of `0` (`0 ∈ interior (integrableExpSet (X 0) P)`), the CGF cumulants
`Hansen_PSE.Common.cumulant (X 0) P 3` and `Hansen_PSE.Common.cumulant (X 0) P 4` coincide with the
moment cumulants and yield the same uniform `o(n⁻¹)` two-term Edgeworth expansion. -/
theorem result_9_8_edgeworth_expansion_sample_mean_cgf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hmgf : 0 ∈ interior (integrableExpSet (X 0) P))
    (hvar : 0 < Var[X 0; P])
    (hCramer : StatLean.HypothesisTesting.CramerCondition (P.map (X 0))) :
    let σ : ℝ := Real.sqrt Var[X 0; P]
    let κ₃ : ℝ := Hansen_PSE.Common.cumulant (X 0) P 3
    let κ₄ : ℝ := Hansen_PSE.Common.cumulant (X 0) P 4
    (fun n : ℕ =>
      ⨆ x : ℝ,
        |P.real {ω |
            Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - P[X 0]) / σ ≤ x} -
          (ProbabilityTheory.cdf (gaussianReal 0 1) x -
            (Real.sqrt (n : ℝ))⁻¹ * (κ₃ / (6 * σ ^ 3)) *
              Polynomial.aeval x (Polynomial.hermite 2) * gaussianPDFReal 0 1 x -
            (n : ℝ)⁻¹ *
              ((κ₄ / (24 * σ ^ 4)) * Polynomial.aeval x (Polynomial.hermite 3) +
                (κ₃ ^ 2 / (72 * σ ^ 6)) * Polynomial.aeval x (Polynomial.hermite 5)) *
              gaussianPDFReal 0 1 x)|)
      =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  have hL4 : MemLp (X 0) 4 P := memLp_of_mem_interior_integrableExpSet hmgf 4
  have h := result_9_8_edgeworth_expansion_sample_mean_centralMoment hindep hident hL4 hvar hCramer
  dsimp only at h ⊢
  rwa [← Hansen_PSE.Common.cumulant_three hmgf, ← Hansen_PSE.Common.cumulant_four hmgf] at h

end Hansen_PSE.Ch09
