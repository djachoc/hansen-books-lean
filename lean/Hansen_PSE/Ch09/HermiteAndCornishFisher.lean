import Hansen_PSE.Ch05.HermitePolynomials
import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Mathlib.Analysis.Calculus.MeanValue

/-!
PSE Chapter 9, Part 3: Gaussian Hermite Transform, Edgeworth Transfer, and Cornish-Fisher.

Formalizes the self-contained Hermite-transform, normal-approximation-error, Edgeworth-transfer,
and second-order Cornish-Fisher quantile inversion results of Chapter 9 of Bruce E. Hansen's
*Probability and Statistics for Economists* (2022):

(1) `result_9_8_gaussian_hermite_transform`: Result (9.8 Gaussian Hermite transform).
(2) `result_9_9_normal_approximation_errors_t`: Result (9.9 normal approximation errors for t-ratios).
(3) `theorem_9_13`: Theorem 9.13 (transfer of a uniform Edgeworth expansion, corrected).
(4) `theorem_9_14`: Theorem 9.14 (second-order Cornish-Fisher quantile expansion).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Polynomial Finset
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch09

/-! ### Section 9.8b: Gaussian Hermite Transform -/

private lemma integrable_pow_gaussianReal_unit (t : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal t 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) (k : ℝ≥0) (gaussianReal t 1) := memLp_id_gaussianReal k
    have hnorm := hmem.integrable_norm_pow hk.ne'
    refine Integrable.mono' hnorm (by fun_prop) (ae_of_all _ fun x => ?_)
    simp

private lemma integrable_eval_poly_mul_gaussianPDFReal_unit (t : ℝ) (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x * gaussianPDFReal t 1 x) volume := by
  have hg : Integrable (fun x : ℝ => P.eval x) (gaussianReal t 1) := by
    rw [show (fun x : ℝ => P.eval x) = fun x => ∑ i ∈ P.support, P.coeff i * x ^ i from by
      ext x; exact P.eval_eq_sum]
    exact integrable_finsetSum _ fun i _ => (integrable_pow_gaussianReal_unit t i).const_mul (P.coeff i)
  rw [gaussianReal_of_var_ne_zero t (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF t 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp [toReal_gaussianPDF, smul_eq_mul, mul_comm]

private lemma exp_mul_stdNormalPDF_eq_shifted (t x : ℝ) :
    Real.exp (t * x) * gaussianPDFReal 0 1 x =
      Real.exp (t ^ 2 / 2) * gaussianPDFReal t 1 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  calc Real.exp (t * x) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (t * x) * Real.exp (-x ^ 2 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t * x + (-x ^ 2 / 2)) := by rw [← Real.exp_add]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2 + (-(x - t) ^ 2 / 2)) := by
          congr 2; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (t ^ 2 / 2) * Real.exp (-(x - t) ^ 2 / 2)) := by
          rw [Real.exp_add]
    _ = Real.exp (t ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - t) ^ 2 / 2)) := by
          ring

private lemma integrable_exp_mul_poly_mul_stdNormalPDF (t : ℝ) (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x) * P.eval x * gaussianPDFReal 0 1 x) volume := by
  refine ((integrable_eval_poly_mul_gaussianPDFReal_unit t P).const_mul
    (Real.exp (t ^ 2 / 2))).congr (ae_of_all _ fun x => ?_)
  dsimp only
  calc Real.exp (t ^ 2 / 2) * (P.eval x * gaussianPDFReal t 1 x)
      = P.eval x * (Real.exp (t ^ 2 / 2) * gaussianPDFReal t 1 x) := by ring
    _ = P.eval x * (Real.exp (t * x) * gaussianPDFReal 0 1 x) := by
          rw [← exp_mul_stdNormalPDF_eq_shifted]
    _ = Real.exp (t * x) * P.eval x * gaussianPDFReal 0 1 x := by ring

/-- PSE Result (9.8 Gaussian Hermite transform).
For every `j : ℕ` and every `t : ℝ`,
`∫ x : ℝ, Real.exp (t * x) * Polynomial.aeval x (Polynomial.hermite j) * gaussianPDFReal 0 1 x = t ^ j * Real.exp (t ^ 2 / 2)`. -/
theorem result_9_8_gaussian_hermite_transform (j : ℕ) (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x) * Polynomial.aeval x (Polynomial.hermite j) *
      gaussianPDFReal 0 1 x) = t ^ j * Real.exp (t ^ 2 / 2) := by
  induction j with
  | zero =>
    have hrew : (fun x : ℝ => Real.exp (t * x) * Polynomial.aeval x (Polynomial.hermite 0) *
        gaussianPDFReal 0 1 x) = fun x => Real.exp (t ^ 2 / 2) * gaussianPDFReal t 1 x := by
      ext x
      simp [Polynomial.hermite_zero, exp_mul_stdNormalPDF_eq_shifted]
    rw [hrew, integral_const_mul,
      integral_gaussianPDFReal_eq_one t (by norm_num : (1 : ℝ≥0) ≠ 0), pow_zero, one_mul, mul_one]
  | succ j ih =>
    let u : ℝ → ℝ := fun x => Real.exp (t * x)
    let u' : ℝ → ℝ := fun x => t * Real.exp (t * x)
    let v : ℝ → ℝ := fun x => Hansen_PSE.Ch05.hermiteReal j x * gaussianPDFReal 0 1 x
    let v' : ℝ → ℝ := fun x => -Hansen_PSE.Ch05.hermiteReal (j + 1) x * gaussianPDFReal 0 1 x
    let Hj : Polynomial ℝ := (Polynomial.hermite j).map (Int.castRingHom ℝ)
    let Hj1 : Polynomial ℝ := (Polynomial.hermite (j + 1)).map (Int.castRingHom ℝ)
    have hHj : ∀ x, Hansen_PSE.Ch05.hermiteReal j x = Hj.eval x := fun x => by
      simp [Hansen_PSE.Ch05.hermiteReal, Hj, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hHj1 : ∀ x, Hansen_PSE.Ch05.hermiteReal (j + 1) x = Hj1.eval x := fun x => by
      simp [Hansen_PSE.Ch05.hermiteReal, Hj1, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
      intro x
      have hlin : HasDerivAt (fun y : ℝ => t * y) t x := by
        simpa using (hasDerivAt_id x).const_mul t
      exact hlin.exp.congr_deriv (by dsimp [u']; ring)
    have huv' : Integrable (u * v') volume := by
      refine (integrable_exp_mul_poly_mul_stdNormalPDF t (-Hj1)).congr (ae_of_all _ fun x => ?_)
      simp [u, v', hHj1]; ring
    have hu'v : Integrable (u' * v) volume := by
      refine (integrable_exp_mul_poly_mul_stdNormalPDF t (Polynomial.C t * Hj)).congr
        (ae_of_all _ fun x => ?_)
      simp [u', v, hHj]; ring
    have huv : Integrable (u * v) volume := by
      refine (integrable_exp_mul_poly_mul_stdNormalPDF t Hj).congr (ae_of_all _ fun x => ?_)
      simp [u, v, hHj]; ring
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := u) (u' := u') (v := v) (v' := v')
      (fun x _ => hu_deriv x)
      (fun x _ => Hansen_PSE.Ch05.hasDerivAt_hermiteReal_mul_stdNormalPDF j x)
      huv' hu'v huv
    have hL : (∫ x : ℝ, u x * v' x) =
        -∫ x : ℝ, Real.exp (t * x) * Polynomial.aeval x (Polynomial.hermite (j + 1)) *
          gaussianPDFReal 0 1 x := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [u, v', Hansen_PSE.Ch05.hermiteReal]; ring
    have hR : -(∫ x : ℝ, u' x * v x) =
        -(t * ∫ x : ℝ, Real.exp (t * x) * Polynomial.aeval x (Polynomial.hermite j) *
          gaussianPDFReal 0 1 x) := by
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [u', v, Hansen_PSE.Ch05.hermiteReal]; ring
    rw [hL, hR, neg_inj] at hibp
    rw [hibp, ih, pow_succ]
    ring

/-- PSE Result (9.8 Gaussian Hermite transform).
Integrability companion of the complex Hermite transform: for every real polynomial `Q` and
every `z : ℂ`, `x ↦ exp(z x) Q(x) φ(x)` is Lebesgue integrable on `ℝ`. -/
theorem result_9_8_gaussian_hermite_transform_integrable (Q : Polynomial ℝ) (z : ℂ) :
    Integrable (fun x : ℝ =>
      Complex.exp (z * x) * ((Q.eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ)) := by
  have hint : z.re ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by
    simp [integrableExpSet_fun_id_gaussianReal]
  set g : ℝ → ℝ := fun x =>
    ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * (|x| ^ i * Real.exp (z.re * x)) with hg_def
  have hgγ : Integrable g (gaussianReal 0 1) :=
    integrable_finsetSum _ fun i _ =>
      (integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hint i).const_mul _
  have hgvol : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * g x) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hgγ
    refine hgγ.congr (ae_of_all _ fun x => ?_)
    simp [toReal_gaussianPDF, smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun x : ℝ =>
      Complex.exp (z * x) * ((Q.eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ)) volume := by
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact Complex.measurable_exp.comp (measurable_const.mul Complex.measurable_ofReal)
    · exact Complex.measurable_ofReal.comp
        ((Polynomial.continuous Q).measurable.mul (measurable_gaussianPDFReal 0 1))
  refine hgvol.mono' hmeas (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (z * (x : ℂ)).re = z.re * x := by simp
  rw [hre, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  have hQ : |Q.eval x| ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * |x| ^ i := by
    rw [Q.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, abs_pow]
  have hφ := gaussianPDFReal_nonneg 0 1 x
  have hE := Real.exp_pos (z.re * x)
  calc Real.exp (z.re * x) * (|Q.eval x| * gaussianPDFReal 0 1 x)
      ≤ Real.exp (z.re * x) *
          ((∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * |x| ^ i) *
            gaussianPDFReal 0 1 x) := by gcongr
    _ = gaussianPDFReal 0 1 x * g x := by
        simp only [hg_def, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- PSE Result (9.8 Gaussian Hermite transform).
Complex-argument form of the Gaussian Hermite transform: for every `j : ℕ` and every `z : ℂ`
(including `z = 0` and the pure-imaginary `z = i s` used in characteristic-function Edgeworth
inversion), `∫ exp(z x) He_j(x) φ(x) dx = z ^ j * exp(z ^ 2 / 2)`. -/
theorem result_9_8_gaussian_hermite_transform_complex (j : ℕ) (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z * x) *
      ((Polynomial.aeval x (Polynomial.hermite j) * gaussianPDFReal 0 1 x : ℝ) : ℂ)) =
      z ^ j * Complex.exp (z ^ 2 / 2) := by
  have hH : ∀ (k : ℕ) (x : ℝ), Polynomial.aeval x (Polynomial.hermite k) =
      ((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval x := fun k x => by
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ => Complex.exp (z * x) *
      ((Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x : ℝ) : ℂ)) :=
    fun k => by
      simpa only [hH] using result_9_8_gaussian_hermite_transform_integrable
        ((Polynomial.hermite k).map (Int.castRingHom ℝ)) z
  induction j with
  | zero =>
    have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
    rw [complexMGF, integral_gaussianReal_eq_integral_smul (by norm_num)] at h
    simp only [Polynomial.hermite_zero, map_one, one_mul, pow_zero]
    convert h using 1
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Complex.real_smul, mul_comm]
    · simp
  | succ j ih =>
    let g : ℝ → ℂ := fun x =>
      Complex.exp (z * x) * ((Hansen_PSE.Ch05.hermiteReal j x * gaussianPDFReal 0 1 x : ℝ) : ℂ)
    let g1 : ℝ → ℂ := fun x =>
      Complex.exp (z * x) *
        ((Hansen_PSE.Ch05.hermiteReal (j + 1) x * gaussianPDFReal 0 1 x : ℝ) : ℂ)
    have hderiv : ∀ x : ℝ, HasDerivAt g (z * g x - g1 x) x := by
      intro x
      have hu : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      have he : HasDerivAt (fun w : ℝ => Complex.exp (z * (w : ℂ)))
          (Complex.exp (z * (x : ℂ)) * z) x := by
        have hlin : HasDerivAt (fun w : ℝ => z * (w : ℂ)) z x := by
          simpa using hu.const_mul z
        exact hlin.cexp
      have hh : HasDerivAt
          (fun w : ℝ => ((Hansen_PSE.Ch05.hermiteReal j w * gaussianPDFReal 0 1 w : ℝ) : ℂ))
          (((-Hansen_PSE.Ch05.hermiteReal (j + 1) x * gaussianPDFReal 0 1 x : ℝ) : ℂ)) x :=
        (Hansen_PSE.Ch05.hasDerivAt_hermiteReal_mul_stdNormalPDF j x).ofReal_comp
      convert he.mul hh using 1
      dsimp [g, g1]
      push_cast
      ring
    have hg_int : Integrable g := by simpa [g, Hansen_PSE.Ch05.hermiteReal] using hint j
    have hg1_int : Integrable g1 := by simpa [g1, Hansen_PSE.Ch05.hermiteReal] using hint (j + 1)
    have hzero : ∫ x : ℝ, (z * g x - g1 x) = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable hderiv ((hg_int.const_mul z).sub hg1_int)
        hg_int
    rw [integral_sub (hg_int.const_mul z) hg1_int, integral_const_mul, sub_eq_zero] at hzero
    have hg_eq : ∫ x : ℝ, g x = z ^ j * Complex.exp (z ^ 2 / 2) := by
      simpa [g, Hansen_PSE.Ch05.hermiteReal] using ih
    have hg1_eq : (∫ x : ℝ, Complex.exp (z * x) *
        ((Polynomial.aeval x (Polynomial.hermite (j + 1)) * gaussianPDFReal 0 1 x : ℝ) : ℂ)) =
        ∫ x : ℝ, g1 x := by
      simp [g1, Hansen_PSE.Ch05.hermiteReal]
    rw [hg1_eq, ← hzero, hg_eq, pow_succ']
    ring

/-! ### Smoothness, Boundedness, and Taylor Helpers for Gaussian-Weighted Polynomials -/

private lemma abs_pow_mul_stdNormalPDF_le (k : ℕ) (x : ℝ) :
    |x| ^ k * gaussianPDFReal 0 1 x ≤ (2 : ℝ) ^ k * (k ! : ℝ) := by
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    linarith [Real.pi_gt_three]
  have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hfac_ge1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpow2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpdf_le : gaussianPDFReal 0 1 x ≤ Real.exp (-x ^ 2 / 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ 1 * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hinv_le1 (Real.exp_pos _).le
      _ = Real.exp (-x ^ 2 / 2) := one_mul _
  by_cases hx1 : |x| ≤ 1
  · have hpk : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
    have hexp_le1 : Real.exp (-x ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hprod_le1 : |x| ^ k * gaussianPDFReal 0 1 x ≤ 1 := by
      calc |x| ^ k * gaussianPDFReal 0 1 x
          ≤ 1 * 1 := mul_le_mul hpk (hpdf_le.trans hexp_le1) (gaussianPDFReal_nonneg 0 1 x) zero_le_one
        _ = 1 := one_mul 1
    exact hprod_le1.trans (by nlinarith)
  · have hx_gt1 : 1 < |x| := not_le.mp hx1
    have hpk_le_2k : |x| ^ k ≤ |x| ^ (2 * k) :=
      pow_le_pow_right₀ hx_gt1.le (by omega)
    have hrew_2k : |x| ^ (2 * k) = (2 : ℝ) ^ k * (x ^ 2 / 2) ^ k := by
      rw [pow_mul, sq_abs, ← mul_pow]
      congr 1; ring
    have hexp_bound : (x ^ 2 / 2) ^ k ≤ Real.exp (x ^ 2 / 2) * (k ! : ℝ) :=
      (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) k)
    calc |x| ^ k * gaussianPDFReal 0 1 x
        ≤ |x| ^ (2 * k) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul hpk_le_2k hpdf_le (gaussianPDFReal_nonneg 0 1 x) (pow_nonneg (abs_nonneg x) _)
      _ = (2 : ℝ) ^ k * ((x ^ 2 / 2) ^ k * Real.exp (-x ^ 2 / 2)) := by
          rw [hrew_2k]; ring
      _ ≤ (2 : ℝ) ^ k * ((Real.exp (x ^ 2 / 2) * (k ! : ℝ)) * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le) (by positivity)
      _ = (2 : ℝ) ^ k * (k ! : ℝ) := by
          have hexp0 : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
            rw [← Real.exp_add, show x ^ 2 / 2 + (-x ^ 2 / 2) = 0 from by ring, Real.exp_zero]
          calc (2 : ℝ) ^ k * ((Real.exp (x ^ 2 / 2) * (k ! : ℝ)) * Real.exp (-x ^ 2 / 2))
              = (2 : ℝ) ^ k * (k ! : ℝ) * (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by ring
            _ = (2 : ℝ) ^ k * (k ! : ℝ) := by rw [hexp0, mul_one]

private lemma exists_bound_poly_mul_stdNormalPDF (P : Polynomial ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |P.eval x * gaussianPDFReal 0 1 x| ≤ B := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * ((2 : ℝ) ^ k * (k ! : ℝ)),
    Finset.sum_nonneg fun k _ => by positivity, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_assoc, abs_mul, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_stdNormalPDF_le k x) (abs_nonneg _)

private lemma hasDerivAt_poly_mul_stdNormalPDF (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => P.eval y * gaussianPDFReal 0 1 y)
      ((Polynomial.derivative P - Polynomial.X * P).eval x * gaussianPDFReal 0 1 x) x := by
  have hmul := (P.hasDerivAt x).fun_mul (Hansen_PSE.Ch05.hasDerivAt_stdNormalPDF' x)
  exact hmul.congr_deriv (by
    simp only [Hansen_PSE.Ch05.stdNormalPDF, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X]
    ring)

private lemma exists_lipschitz_poly_mul_stdNormalPDF (P : Polynomial ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |P.eval x * gaussianPDFReal 0 1 x - P.eval y * gaussianPDFReal 0 1 y| ≤ L * |x - y| := by
  obtain ⟨L, hL_nn, hL_bdd⟩ :=
    exists_bound_poly_mul_stdNormalPDF (Polynomial.derivative P - Polynomial.X * P)
  refine ⟨L, hL_nn, fun x y => ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => P.eval z * gaussianPDFReal 0 1 z)
    (f' := fun z : ℝ => (Polynomial.derivative P - Polynomial.X * P).eval z * gaussianPDFReal 0 1 z)
    (x := y) (y := x)
    (fun z _ => (hasDerivAt_poly_mul_stdNormalPDF P z).hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using hL_bdd z)
    trivial trivial
  simpa only [Real.norm_eq_abs] using hmvt

private lemma stdNormalPDF_le_inv_sqrt_two_pi (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

private lemma abs_stdNormalCDF_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * |x - y| := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Hansen_PSE.Ch05.stdNormalCDF)
    (f' := Hansen_PSE.Ch05.stdNormalPDF)
    (x := y) (y := x)
    (fun z _ => (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF z).hasDerivWithinAt)
    (fun z _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
      exact stdNormalPDF_le_inv_sqrt_two_pi z)
    trivial trivial
  simpa only [Real.norm_eq_abs, Hansen_PSE.Ch05.stdNormalCDF] using hmvt

private lemma abs_sub_linear_le_sq_of_deriv2_bdd
    {f f' f'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hbdd : ∀ z, |f'' z| ≤ M) (x h : ℝ) :
    |f (x + h) - f x - h * f' x| ≤ M * h ^ 2 := by
  let g : ℝ → ℝ := fun t => f (x + t * h) - f x - t * h * f' x
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (h * (f' (x + t * h) - f' x)) t := by
    intro t
    have hinner : HasDerivAt (fun s : ℝ => x + s * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add x
    have hcomp : HasDerivAt (fun s : ℝ => f (x + s * h)) (f' (x + t * h) * h) t :=
      (hf (x + t * h)).comp t hinner
    have hlin : HasDerivAt (fun s : ℝ => s * h * f' x) (h * f' x) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).mul_const h).mul_const (f' x)
    have hsub := (hcomp.sub_const (f x)).fun_sub hlin
    have hg_eq : (fun s : ℝ => (f (x + s * h) - f x) - s * h * f' x) = g := rfl
    rw [hg_eq] at hsub
    exact hsub.congr_deriv (by ring)
  have hf'_lip : ∀ z w : ℝ, |f' z - f' w| ≤ M * |z - w| := by
    intro z w
    have hm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (x := w) (y := z)
      (fun u _ => (hf' u).hasDerivWithinAt)
      (fun u _ => by simpa only [Real.norm_eq_abs] using hbdd u)
      trivial trivial
    simpa only [Real.norm_eq_abs] using hm
  have hg'_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h * (f' (x + t * h) - f' x)‖ ≤ M * h ^ 2 := by
    intro t ht
    rw [Set.mem_Icc] at ht
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hf'_lip (x + t * h) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at h1
    have ht_le : M * (t * |h|) ≤ M * (1 * |h|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg h)) hM
    calc |h| * |f' (x + t * h) - f' x|
        ≤ |h| * (M * (1 * |h|)) := mul_le_mul_of_nonneg_left (h1.trans ht_le) (abs_nonneg h)
      _ = M * |h| ^ 2 := by ring
      _ = M * h ^ 2 := by rw [sq_abs]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := 1)
    (fun t _ => (hg_deriv t).hasDerivWithinAt) hg'_bdd
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = f (x + h) - f x - h * f' x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

private lemma abs_sub_quad_le_cube_of_deriv3_bdd
    {f f' f'' f''' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hf'' : ∀ z, HasDerivAt f'' (f''' z) z)
    (hbdd : ∀ z, |f''' z| ≤ M) (x h : ℝ) :
    |f (x + h) - f x - h * f' x - (h ^ 2 / 2) * f'' x| ≤ M * |h| ^ 3 := by
  let g : ℝ → ℝ := fun t => f (x + t * h) - f x - t * h * f' x - (t ^ 2 / 2) * h ^ 2 * f'' x
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (h * (f' (x + t * h) - f' x - (t * h) * f'' x)) t := by
    intro t
    have hinner : HasDerivAt (fun s : ℝ => x + s * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add x
    have hcomp : HasDerivAt (fun s : ℝ => f (x + s * h)) (f' (x + t * h) * h) t :=
      (hf (x + t * h)).comp t hinner
    have hlin : HasDerivAt (fun s : ℝ => s * h * f' x) (h * f' x) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).mul_const h).mul_const (f' x)
    have hquad : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * h ^ 2 * f'' x)
        (t * h ^ 2 * f'' x) t := by
      exact ((((hasDerivAt_pow 2 t).div_const 2).mul_const (h ^ 2)).mul_const (f'' x)).congr_deriv
        (by ring)
    have hsub := ((hcomp.sub_const (f x)).fun_sub hlin).fun_sub hquad
    have hg_eq : (fun s : ℝ => ((f (x + s * h) - f x) - s * h * f' x) -
        (s ^ 2 / 2) * h ^ 2 * f'' x) = g := rfl
    rw [hg_eq] at hsub
    exact hsub.congr_deriv (by ring)
  have hg'_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖h * (f' (x + t * h) - f' x - (t * h) * f'' x)‖ ≤ M * |h| ^ 3 := by
    intro t ht
    rw [Set.mem_Icc] at ht
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_sub_linear_le_sq_of_deriv2_bdd hM hf' hf'' hbdd x (t * h)
    have ht2 : (t * h) ^ 2 ≤ h ^ 2 := by
      have ht_sq : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
      calc (t * h) ^ 2 = t ^ 2 * h ^ 2 := mul_pow t h 2
        _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right ht_sq (sq_nonneg h)
        _ = h ^ 2 := one_mul _
    calc |h| * |f' (x + t * h) - f' x - t * h * f'' x|
        ≤ |h| * (M * h ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ht2 hM)) (abs_nonneg h)
      _ = M * (|h| * |h| ^ 2) := by rw [← sq_abs]; ring
      _ = M * |h| ^ 3 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := 1)
    (fun t _ => (hg_deriv t).hasDerivWithinAt) hg'_bdd
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = f (x + h) - f x - h * f' x - (h ^ 2 / 2) * f'' x := by
    dsimp [g]; rw [one_mul]; ring
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-! ### Edgeworth Expansion Predicates -/

/-- PSE Result (9.9 normal approximation errors for t-ratios).
Uniform two-term `o(n⁻¹)` Edgeworth expansion predicate (`Definition 9.8`): `G n x` is approximated
uniformly in `x : ℝ` by `Φ(x) + n^{-1/2} p₁(x) φ(x) + n⁻¹ p₂(x) φ(x)` up to `o(n⁻¹)`. -/
def HasEdgeworth (G : ℕ → ℝ → ℝ) (p₁ p₂ : Polynomial ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
    |G n x - (cdf (gaussianReal 0 1) x +
      (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
      (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)| ≤ η * (n : ℝ)⁻¹

private lemma bddAbove_edgeworth_err_of_bdd
    {G : ℕ → ℝ → ℝ} {C : ℝ} (hC : ∀ x : ℝ, |G 0 x| ≤ C)
    (p₁ p₂ : Polynomial ℝ) {n : ℕ} (hGn : ∀ x : ℝ, |G n x| ≤ C) :
    BddAbove (Set.range fun x : ℝ =>
      |G n x - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
        (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|) := by
  have _ := hC
  obtain ⟨B₁, _, hB₁⟩ := exists_bound_poly_mul_stdNormalPDF p₁
  obtain ⟨B₂, _, hB₂⟩ := exists_bound_poly_mul_stdNormalPDF p₂
  refine ⟨C + 1 + (Real.sqrt (n : ℝ))⁻¹ * B₁ + (n : ℝ)⁻¹ * B₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hcdf_bdd : |cdf (gaussianReal 0 1) x| ≤ 1 := by
    rw [abs_of_nonneg (cdf_nonneg _ x)]
    exact cdf_le_one _ x
  have ht1 : |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x| ≤
      (Real.sqrt (n : ℝ))⁻¹ * B₁ := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB₁ x) (by positivity)
  have ht2 : |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| ≤ (n : ℝ)⁻¹ * B₂ := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB₂ x) (by positivity)
  have htri1 := abs_sub (G n x)
    (cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
      (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)
  have htri2 := abs_add_le
    (cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x)
    ((n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)
  have htri3 := abs_add_le (cdf (gaussianReal 0 1) x)
    ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x)
  linarith [hGn x]

private lemma hasEdgeworth_iff_tendsto_iSup_of_bdd
    {G : ℕ → ℝ → ℝ} {C : ℝ} (hC : ∀ n x, |G n x| ≤ C) (p₁ p₂ : Polynomial ℝ) :
    HasEdgeworth G p₁ p₂ ↔
      Tendsto (fun n : ℕ => (n : ℝ) * ⨆ x : ℝ,
        |G n x - (cdf (gaussianReal 0 1) x +
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
          (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|) atTop (𝓝 0) := by
  let E_fn : ℕ → ℝ → ℝ := fun n x =>
    |G n x - (cdf (gaussianReal 0 1) x +
      (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
      (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|
  have hbdd : ∀ n : ℕ, BddAbove (Set.range (E_fn n)) :=
    fun n => bddAbove_edgeworth_err_of_bdd (hC 0) p₁ p₂ (hC n)
  constructor
  · intro hEdge
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hEdge (ε / 2) (half_pos hε)] with n hn1 hn_err
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsup_nn : 0 ≤ ⨆ x : ℝ, E_fn n x :=
      (abs_nonneg (G n 0 - _)).trans (le_ciSup (hbdd n) 0)
    have hsup_le : (⨆ x : ℝ, E_fn n x) ≤ (ε / 2) * (n : ℝ)⁻¹ :=
      ciSup_le fun x => hn_err x
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hn_pos.le hsup_nn)]
    have hmul := mul_le_mul_of_nonneg_left hsup_le hn_pos.le
    have hrhs : (n : ℝ) * (ε / 2 * (n : ℝ)⁻¹) = ε / 2 := by field_simp [hn_pos.ne']
    linarith
  · intro htend η hη
    filter_upwards [eventually_ge_atTop 1,
      htend.eventually (Iio_mem_nhds hη)] with n hn1 hn_lt x
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hx_le : E_fn n x ≤ ⨆ y : ℝ, E_fn n y := le_ciSup (hbdd n) x
    have hmul : (n : ℝ) * E_fn n x ≤ η :=
      (mul_le_mul_of_nonneg_left hx_le hn_pos.le).trans hn_lt.le
    exact (le_mul_inv_iff₀' hn_pos).mpr hmul

/-! ### Section 9.9: Normal Approximation Errors for t-Ratios (Result 9.9) -/

/-- PSE Result (9.9 normal approximation errors for t-ratios).
Suppose `T : ∀ n, Ω n → ℝ` has a uniform two-term Edgeworth expansion `(9.12)` with `p₁` even
(`∀ x, p₁.eval (-x) = p₁.eval x`) and `p₂` odd (`∀ x, p₂.eval (-x) = -p₂.eval x`). Then:
1. One-sided normal approximation error is `O(n^{-1/2})` uniformly over `x : ℝ`:
   `∃ C ≥ 0, ∀ n ≥ 1, (⨆ x : ℝ, |P(T_n ≤ x) - Φ(x)|) ≤ C * (√n)⁻¹`.
2. Two-sided normal approximation error cancels the `n^{-1/2} p₁` skewness term and doubles the
   `n⁻¹ p₂` kurtosis term uniformly over `x ≥ 0`:
   `P(|T_n| ≤ x) - (2 Φ(x) - 1) = 2 n⁻¹ p₂(x) φ(x) + o(n⁻¹)` uniformly in `x ∈ Ici 0`. -/
theorem result_9_9_normal_approximation_errors_t
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : ∀ n, Ω n → ℝ} {p₁ p₂ : Polynomial ℝ}
    (hmeas : ∀ n, Measurable (T n))
    (hp₁_even : ∀ x : ℝ, p₁.eval (-x) = p₁.eval x)
    (hp₂_odd : ∀ x : ℝ, p₂.eval (-x) = -p₂.eval x)
    (hEdge : Tendsto (fun n : ℕ => (n : ℝ) * ⨆ x : ℝ,
      |(P n).real {ω | T n ω ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
        (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|) atTop (𝓝 0)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (⨆ x : ℝ, |(P n).real {ω | T n ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤
        C * (Real.sqrt (n : ℝ))⁻¹) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ⨆ x : Set.Ici (0 : ℝ),
      |(P n).real {ω | |T n ω| ≤ x.1} - (2 * cdf (gaussianReal 0 1) x.1 - 1) -
        2 * (n : ℝ)⁻¹ * p₂.eval x.1 * gaussianPDFReal 0 1 x.1|) atTop (𝓝 0) := by
  let G : ℕ → ℝ → ℝ := fun n x => (P n).real {ω | T n ω ≤ x}
  have hG_bdd : ∀ n x, |G n x| ≤ 1 := by
    intro n x
    dsimp [G]
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hEdge_prop : HasEdgeworth G p₁ p₂ :=
    (hasEdgeworth_iff_tendsto_iSup_of_bdd hG_bdd p₁ p₂).mpr hEdge
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_poly_mul_stdNormalPDF p₁
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_poly_mul_stdNormalPDF p₂
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := exists_lipschitz_poly_mul_stdNormalPDF p₁
  obtain ⟨L₂, hL₂_nn, hL₂⟩ := exists_lipschitz_poly_mul_stdNormalPDF p₂
  constructor
  · -- Part 1: `⨆ x, |P(T_n ≤ x) - Φ(x)| ≤ C * (√n)⁻¹` for all `n ≥ 1`
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hEdge_prop 1 zero_lt_one)
    set C : ℝ := max (B₁ + B₂ + 1) (2 * Real.sqrt (N₀ : ℝ))
    refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun n hn1 => ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hbdd_sup : BddAbove (Set.range fun x : ℝ => |G n x - cdf (gaussianReal 0 1) x|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 := hG_bdd n x
      have h2 : |cdf (gaussianReal 0 1) x| ≤ 1 := by
        rw [abs_of_nonneg (cdf_nonneg _ x)]; exact cdf_le_one _ x
      linarith [abs_sub (G n x) (cdf (gaussianReal 0 1) x)]
    refine ciSup_le fun x => ?_
    by_cases hnN : N₀ ≤ n
    · have herr := hN₀ n hnN x
      have hinv_le_rsqrt : (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        have hge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
        have hle_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          calc Real.sqrt (n : ℝ) = 1 * Real.sqrt (n : ℝ) := (one_mul _).symm
            _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_right hge1 (Real.sqrt_nonneg _)
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        exact inv_anti₀ (Real.sqrt_pos.mpr hn_pos) hle_n
      have ht1 : |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x| ≤
          B₁ * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB₁ x) (by positivity)
      have ht2 : |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| ≤
          B₂ * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
        calc (n : ℝ)⁻¹ * |p₂.eval x * gaussianPDFReal 0 1 x|
            ≤ (Real.sqrt (n : ℝ))⁻¹ * B₂ :=
              mul_le_mul hinv_le_rsqrt (hB₂ x) (abs_nonneg _) (by positivity)
          _ = B₂ * (Real.sqrt (n : ℝ))⁻¹ := mul_comm _ _
      have htri : |G n x - cdf (gaussianReal 0 1) x| ≤
          |G n x - (cdf (gaussianReal 0 1) x +
            (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
            (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)| +
          |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x| +
          |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| := by
        set a := G n x - cdf (gaussianReal 0 1) x
        set b := (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x
        set c := (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x
        have heq : G n x - (cdf (gaussianReal 0 1) x + b + c) = a - (b + c) := by ring
        rw [heq]
        have h1 := abs_sub_le a (b + c) 0
        have h2 := abs_add_le b c
        simp only [sub_zero] at h1
        linarith [abs_sub_comm a (b + c)]
      have hC_ge : B₁ + B₂ + 1 ≤ C := le_max_left _ _
      have herr' : |G n x - (cdf (gaussianReal 0 1) x +
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
          (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)| ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ :=
        herr.trans (by simpa using hinv_le_rsqrt)
      calc |G n x - cdf (gaussianReal 0 1) x|
          ≤ (B₁ + B₂ + 1) * (Real.sqrt (n : ℝ))⁻¹ := by linarith
        _ ≤ C * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
    · have hn_lt : n < N₀ := not_le.mp hnN
      have hle2 : |G n x - cdf (gaussianReal 0 1) x| ≤ 2 := by
        have h1 := hG_bdd n x
        have h2 : |cdf (gaussianReal 0 1) x| ≤ 1 := by
          rw [abs_of_nonneg (cdf_nonneg _ x)]; exact cdf_le_one _ x
        linarith [abs_sub (G n x) (cdf (gaussianReal 0 1) x)]
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N₀ : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hn_lt.le)
      have hC_ge : 2 * Real.sqrt (N₀ : ℝ) ≤ C := le_max_right _ _
      calc |G n x - cdf (gaussianReal 0 1) x|
          ≤ 2 := hle2
        _ = (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
        _ ≤ (2 * Real.sqrt (N₀ : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ C * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · -- Part 2: Two-sided error `P(|T_n| ≤ x) - (2 Φ(x) - 1) - 2 n⁻¹ p₂(x) φ(x) = o(n⁻¹)` uniformly on `x ≥ 0`
    let G_hat : ℕ → ℝ → ℝ := fun n y =>
      cdf (gaussianReal 0 1) y +
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y +
        (n : ℝ)⁻¹ * p₂.eval y * gaussianPDFReal 0 1 y
    set L : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ + L₁ + L₂
    have hL_nn : 0 ≤ L := by positivity
    have hGhat_lip : ∀ {n : ℕ}, 1 ≤ n → ∀ u v : ℝ, |G_hat n u - G_hat n v| ≤ L * |u - v| := by
      intro n hn1 u v
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hrs_le1 : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
      have hn_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
      have hc := abs_stdNormalCDF_sub_le u v
      have hp1 : |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v| ≤ L₁ * |u - v| := by
        have hrew : (Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
            (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v =
            (Real.sqrt (n : ℝ))⁻¹ *
              (p₁.eval u * gaussianPDFReal 0 1 u - p₁.eval v * gaussianPDFReal 0 1 v) := by ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
        calc (Real.sqrt (n : ℝ))⁻¹ * |p₁.eval u * gaussianPDFReal 0 1 u -
              p₁.eval v * gaussianPDFReal 0 1 v|
            ≤ 1 * (L₁ * |u - v|) :=
              mul_le_mul hrs_le1 (hL₁ u v) (abs_nonneg _) zero_le_one
          _ = L₁ * |u - v| := one_mul _
      have hp2 : |(n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
          (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v| ≤ L₂ * |u - v| := by
        have hrew : (n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
            (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v =
            (n : ℝ)⁻¹ *
              (p₂.eval u * gaussianPDFReal 0 1 u - p₂.eval v * gaussianPDFReal 0 1 v) := by ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
        calc (n : ℝ)⁻¹ * |p₂.eval u * gaussianPDFReal 0 1 u -
              p₂.eval v * gaussianPDFReal 0 1 v|
            ≤ 1 * (L₂ * |u - v|) :=
              mul_le_mul hn_le1 (hL₂ u v) (abs_nonneg _) zero_le_one
          _ = L₂ * |u - v| := one_mul _
      have hdecomp : G_hat n u - G_hat n v =
          (cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v) +
          ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
            (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v) +
          ((n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
            (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v) := by
        dsimp [G_hat]; ring
      rw [hdecomp]
      have htri1 := abs_add_le
        ((cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v) +
          ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
            (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v))
        ((n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
          (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v)
      have htri2 := abs_add_le
        (cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v)
        ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v)
      have hL_sum : (Real.sqrt (2 * Real.pi))⁻¹ * |u - v| + L₁ * |u - v| + L₂ * |u - v| =
          L * |u - v| := by dsimp [L]; ring
      linarith
    let E2 : ℕ → Set.Ici (0 : ℝ) → ℝ := fun n x =>
      |(P n).real {ω | |T n ω| ≤ x.1} - (2 * cdf (gaussianReal 0 1) x.1 - 1) -
        2 * (n : ℝ)⁻¹ * p₂.eval x.1 * gaussianPDFReal 0 1 x.1|
    have hE2_bdd : ∀ n : ℕ, BddAbove (Set.range (E2 n)) := by
      intro n
      refine ⟨4 + 2 * (n : ℝ)⁻¹ * B₂, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp [E2]
      have h1 : |(P n).real {ω | |T n ω| ≤ x.1}| ≤ 1 := by
        rw [abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h2 : |2 * cdf (gaussianReal 0 1) x.1 - 1| ≤ 3 := by
        have hc0 := cdf_nonneg (gaussianReal 0 1) x.1
        have hc1 := cdf_le_one (gaussianReal 0 1) x.1
        rw [abs_le]; constructor <;> linarith
      have h3 : |2 * (n : ℝ)⁻¹ * p₂.eval x.1 * gaussianPDFReal 0 1 x.1| ≤
          2 * (n : ℝ)⁻¹ * B₂ := by
        rw [show 2 * (n : ℝ)⁻¹ * p₂.eval x.1 * gaussianPDFReal 0 1 x.1 =
          (2 * (n : ℝ)⁻¹) * (p₂.eval x.1 * gaussianPDFReal 0 1 x.1) from by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hB₂ x.1) (by positivity)
      have ht1 := abs_sub
        ((P n).real {ω | |T n ω| ≤ x.1} - (2 * cdf (gaussianReal 0 1) x.1 - 1))
        (2 * (n : ℝ)⁻¹ * p₂.eval x.1 * gaussianPDFReal 0 1 x.1)
      have ht2 := abs_sub ((P n).real {ω | |T n ω| ≤ x.1}) (2 * cdf (gaussianReal 0 1) x.1 - 1)
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * L / ε)
    filter_upwards [eventually_ge_atTop (max N₁ 1),
      hEdge_prop (ε / 4) (by positivity)] with n hn_ge hn_err
    have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn_ge
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_N1 : 2 * L / ε < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left N₁ 1).trans hn_ge))
    have hpt_bound : ∀ x : Set.Ici (0 : ℝ),
        E2 n x ≤ (ε / 2) * (n : ℝ)⁻¹ + L * ((n : ℝ) ^ 2)⁻¹ := by
      intro x
      have hx0 : 0 ≤ x.1 := x.2
      -- Probability decomposition `P(|T_n| ≤ x) = P(T_n ≤ x) - P(T_n < -x)`
      have hprob_split : (P n).real {ω | |T n ω| ≤ x.1} =
          G n x.1 - (P n).real {ω | T n ω < -x.1} := by
        have hunion : {ω : Ω n | T n ω < -x.1} ∪ {ω : Ω n | |T n ω| ≤ x.1} =
            {ω : Ω n | T n ω ≤ x.1} := by
          ext ω
          simp only [Set.mem_union, Set.mem_ofPred_eq, abs_le]
          constructor
          · rintro (hlt | ⟨_, hle⟩)
            · linarith
            · exact hle
          · intro hle
            by_cases hlt : T n ω < -x.1
            · exact Or.inl hlt
            · exact Or.inr ⟨not_lt.mp hlt, hle⟩
        have hdisj : Disjoint {ω : Ω n | T n ω < -x.1} {ω : Ω n | |T n ω| ≤ x.1} := by
          rw [Set.disjoint_left]
          intro ω hlt habs
          simp only [Set.mem_ofPred_eq, abs_le] at hlt habs
          linarith
        have hm_abs : MeasurableSet {ω : Ω n | |T n ω| ≤ x.1} :=
          measurableSet_le (continuous_abs.measurable.comp (hmeas n)) measurable_const
        have hu := measureReal_union (μ := P n) hdisj hm_abs
        rw [hunion] at hu
        dsimp [G]
        linarith
      -- Sandwich `P(T_n < -x)` between `G_n(-x - n⁻²)` and `G_n(-x)`
      set δ_n : ℝ := ((n : ℝ) ^ 2)⁻¹
      have hδ_pos : 0 < δ_n := by positivity
      have hlt_le : (P n).real {ω | T n ω < -x.1} ≤ G n (-x.1) :=
        measureReal_mono (fun ω (hω : T n ω < -x.1) => show T n ω ≤ -x.1 from le_of_lt hω)
      have hge_shift : G n (-x.1 - δ_n) ≤ (P n).real {ω | T n ω < -x.1} :=
        measureReal_mono (fun ω (hω : T n ω ≤ -x.1 - δ_n) => by
          show T n ω < -x.1; linarith)
      have hlt_err : |(P n).real {ω | T n ω < -x.1} - G_hat n (-x.1)| ≤
          (ε / 4) * (n : ℝ)⁻¹ + L * δ_n := by
        have hup : (P n).real {ω | T n ω < -x.1} - G_hat n (-x.1) ≤
            (ε / 4) * (n : ℝ)⁻¹ + L * δ_n := by
          have he1 := (abs_le.mp (hn_err (-x.1))).2
          linarith [mul_nonneg hL_nn hδ_pos.le]
        have hlo : -((ε / 4) * (n : ℝ)⁻¹ + L * δ_n) ≤
            (P n).real {ω | T n ω < -x.1} - G_hat n (-x.1) := by
          have he2 := (abs_le.mp (hn_err (-x.1 - δ_n))).1
          have hlip := hGhat_lip hn1 (-x.1) (-x.1 - δ_n)
          have hdiff_eq : |-x.1 - (-x.1 - δ_n)| = δ_n := by
            rw [show -x.1 - (-x.1 - δ_n) = δ_n from by ring, abs_of_pos hδ_pos]
          rw [hdiff_eq] at hlip
          have hlip' := (abs_le.mp hlip).2
          linarith
        exact abs_le.mpr ⟨hlo, hup⟩
      -- Parity identity for `G_hat n x - G_hat n (-x)`
      have hparity : G_hat n x.1 - G_hat n (-x.1) =
          (2 * cdf (gaussianReal 0 1) x.1 - 1) +
            2 * (n : ℝ)⁻¹ * p₂.eval x.1 * gaussianPDFReal 0 1 x.1 := by
        have hsym := Hansen_PSE.Ch05.result_5_2_standard_normal_symmetry (-x.1)
        simp only [neg_neg] at hsym
        dsimp [G_hat]
        rw [hsym.2, ← hsym.1, hp₁_even x.1, hp₂_odd x.1]
        ring
      have htarget_eq : (P n).real {ω | |T n ω| ≤ x.1} - (2 * cdf (gaussianReal 0 1) x.1 - 1) -
          2 * (n : ℝ)⁻¹ * p₂.eval x.1 * gaussianPDFReal 0 1 x.1 =
          (G n x.1 - G_hat n x.1) - ((P n).real {ω | T n ω < -x.1} - G_hat n (-x.1)) := by
        rw [hprob_split]
        linarith [hparity]
      dsimp [E2]
      rw [htarget_eq]
      have htri := abs_sub (G n x.1 - G_hat n x.1)
        ((P n).real {ω | T n ω < -x.1} - G_hat n (-x.1))
      have hx_err := hn_err x.1
      dsimp [G_hat] at htri ⊢
      linarith
    have hsup_nn : 0 ≤ ⨆ x : Set.Ici (0 : ℝ), E2 n x :=
      (abs_nonneg _).trans (le_ciSup (hE2_bdd n) ⟨0, Set.mem_Ici.mpr le_rfl⟩)
    have hsup_le : (⨆ x : Set.Ici (0 : ℝ), E2 n x) ≤
        (ε / 2) * (n : ℝ)⁻¹ + L * ((n : ℝ) ^ 2)⁻¹ :=
      ciSup_le hpt_bound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hn_pos.le hsup_nn)]
    have hmul := mul_le_mul_of_nonneg_left hsup_le hn_pos.le
    have hrhs : (n : ℝ) * ((ε / 2) * (n : ℝ)⁻¹ + L * ((n : ℝ) ^ 2)⁻¹) =
        ε / 2 + L / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have hLn_lt : L / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have h1 := (div_lt_iff₀ hε).mp hn_N1
      linarith
    linarith

/-- PSE Result (9.9 normal approximation errors for t-ratios).
Leading-term form of the one-sided error: under the uniform two-term Edgeworth expansion,
`P(T_n ≤ x) - Φ(x) = n^{-1/2} p₁(x) φ(x) + O(n⁻¹)` uniformly in `x : ℝ`. -/
theorem result_9_9_normal_approximation_errors_t_leading
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : ∀ n, Ω n → ℝ} {p₁ p₂ : Polynomial ℝ}
    (hEdge : Tendsto (fun n : ℕ => (n : ℝ) * ⨆ x : ℝ,
      |(P n).real {ω | T n ω ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
        (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |(P n).real {ω | T n ω ≤ x} - cdf (gaussianReal 0 1) x -
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x| ≤ C * (n : ℝ)⁻¹ := by
  have hbound : ∀ Q : Polynomial ℝ, ∃ B : ℝ, ∀ x : ℝ,
      |Q.eval x * gaussianPDFReal 0 1 x| ≤ B := by
    intro Q
    refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * ((i ! : ℝ) * Real.exp (1 / 2)),
      fun x => ?_⟩
    have hφ_nn := gaussianPDFReal_nonneg 0 1 x
    have hφ_le : gaussianPDFReal 0 1 x ≤ Real.exp (-x ^ 2 / 2) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
      have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have h3 := Real.exp_pos (-x ^ 2 / 2)
      nlinarith
    have hmono : ∀ i : ℕ, |x| ^ i * gaussianPDFReal 0 1 x ≤ (i ! : ℝ) * Real.exp (1 / 2) := by
      intro i
      have hfac : (0 : ℝ) < (i ! : ℝ) := by exact_mod_cast Nat.factorial_pos i
      have hpow : |x| ^ i ≤ (i ! : ℝ) * Real.exp |x| := by
        have h := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) i
        rw [div_le_iff₀ hfac] at h
        linarith
      have hexp : Real.exp |x| * Real.exp (-x ^ 2 / 2) ≤ Real.exp (1 / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      calc |x| ^ i * gaussianPDFReal 0 1 x ≤ ((i ! : ℝ) * Real.exp |x|) * Real.exp (-x ^ 2 / 2) :=
            mul_le_mul hpow hφ_le hφ_nn (by positivity)
        _ = (i ! : ℝ) * (Real.exp |x| * Real.exp (-x ^ 2 / 2)) := by ring
        _ ≤ (i ! : ℝ) * Real.exp (1 / 2) := mul_le_mul_of_nonneg_left hexp hfac.le
    have hQ : |Q.eval x| ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * |x| ^ i := by
      rw [Q.eval_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_pow]
    rw [abs_mul, abs_of_nonneg hφ_nn]
    calc |Q.eval x| * gaussianPDFReal 0 1 x
        ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * |x| ^ i) *
            gaussianPDFReal 0 1 x := mul_le_mul_of_nonneg_right hQ hφ_nn
      _ = ∑ i ∈ Finset.range (Q.natDegree + 1),
            |Q.coeff i| * (|x| ^ i * gaussianPDFReal 0 1 x) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * ((i ! : ℝ) * Real.exp (1 / 2)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmono i) (abs_nonneg _)
  obtain ⟨B₁, hB₁⟩ := hbound p₁
  obtain ⟨B₂, hB₂⟩ := hbound p₂
  refine ⟨1 + B₂, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hEdge.eventually (Iio_mem_nhds zero_lt_one)]
    with n hn1 hlt x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set E : ℝ → ℝ := fun y => |(P n).real {ω | T n ω ≤ y} - (cdf (gaussianReal 0 1) y +
      (Real.sqrt (n : ℝ))⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y +
      (n : ℝ)⁻¹ * p₂.eval y * gaussianPDFReal 0 1 y)| with hE_def
  have hbdd : BddAbove (Set.range E) := by
    refine ⟨2 + (Real.sqrt (n : ℝ))⁻¹ * B₁ + (n : ℝ)⁻¹ * B₂, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hG : |(P n).real {ω | T n ω ≤ y}| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hΦ : |cdf (gaussianReal 0 1) y| ≤ 1 := by
      rw [abs_of_nonneg (cdf_nonneg _ y)]; exact cdf_le_one _ y
    have h1 : |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y| ≤
        (Real.sqrt (n : ℝ))⁻¹ * B₁ := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB₁ y) (by positivity)
    have h2 : |(n : ℝ)⁻¹ * p₂.eval y * gaussianPDFReal 0 1 y| ≤ (n : ℝ)⁻¹ * B₂ := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB₂ y) (by positivity)
    have t1 := abs_sub ((P n).real {ω | T n ω ≤ y})
      (cdf (gaussianReal 0 1) y + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y +
        (n : ℝ)⁻¹ * p₂.eval y * gaussianPDFReal 0 1 y)
    have t2 := abs_add_le
      (cdf (gaussianReal 0 1) y + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y)
      ((n : ℝ)⁻¹ * p₂.eval y * gaussianPDFReal 0 1 y)
    have t3 := abs_add_le (cdf (gaussianReal 0 1) y)
      ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y)
    simp only [hE_def]
    linarith
  have hEx : E x < (n : ℝ)⁻¹ := by
    have hlt' : (n : ℝ) * (⨆ y : ℝ, E y) < 1 := hlt
    have hmul : (n : ℝ) * E x < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_ciSup hbdd x) hn_pos.le) hlt'
    rw [← one_div, lt_div_iff₀ hn_pos]
    linarith
  have h2 : |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| ≤ (n : ℝ)⁻¹ * B₂ := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB₂ x) (by positivity)
  have hsplit : (P n).real {ω | T n ω ≤ x} - cdf (gaussianReal 0 1) x -
      (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x =
      ((P n).real {ω | T n ω ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
        (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)) +
      (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x := by ring
  rw [hsplit]
  calc _ ≤ E x + |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| := abs_add_le _ _
    _ ≤ (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * B₂ := by linarith
    _ = (1 + B₂) * (n : ℝ)⁻¹ := by ring

/-! ### Section 9.9: Transfer of a Uniform Edgeworth Expansion (Theorem 9.13) -/

/-- PSE Theorem 9.13.
Transfer of a uniform one-term Edgeworth expansion under the strengthened tail-probability
perturbation condition `∀ δ > 0, a_n * P(|X_n - T_n| > δ / a_n) → 0` (replacing bare `o_p(a_n⁻¹)`,
for which the printed statement has a counterexample): if `a_n → ∞` and
`a_n * ⨆ y, |P(T_n ≤ y) - Φ(y) - a_n⁻¹ p₁(y) φ(y)| → 0`, then
`a_n * ⨆ x, |P(X_n ≤ x) - Φ(x) - a_n⁻¹ p₁(x) φ(x)| → 0`. -/
theorem theorem_9_13
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X T : ∀ n, Ω n → ℝ} {a : ℕ → ℝ} {p₁ : Polynomial ℝ}
    (ha : Tendsto a atTop atTop)
    (hT_edge : Tendsto (fun n : ℕ => a n * ⨆ y : ℝ,
      |(P n).real {ω | T n ω ≤ y} - cdf (gaussianReal 0 1) y -
        (a n)⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y|) atTop (𝓝 0))
    (hdiff : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ => a n * (P n).real {ω | δ / a n < |X n ω - T n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => a n * ⨆ x : ℝ,
      |(P n).real {ω | X n ω ≤ x} - cdf (gaussianReal 0 1) x -
        (a n)⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x|) atTop (𝓝 0) := by
  obtain ⟨B₁, _, hB₁⟩ := exists_bound_poly_mul_stdNormalPDF p₁
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := exists_lipschitz_poly_mul_stdNormalPDF p₁
  let errF : (∀ n, Ω n → ℝ) → ℕ → ℝ → ℝ := fun Y n y =>
    |(P n).real {ω | Y n ω ≤ y} - cdf (gaussianReal 0 1) y -
      (a n)⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y|
  have hbdd_err : ∀ (Y : ∀ n, Ω n → ℝ) (n : ℕ), BddAbove (Set.range (errF Y n)) := by
    intro Y n
    refine ⟨2 + |(a n)⁻¹| * B₁, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp [errF]
    have h1 : |(P n).real {ω | Y n ω ≤ y}| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h2 : |cdf (gaussianReal 0 1) y| ≤ 1 := by
      rw [abs_of_nonneg (cdf_nonneg _ y)]; exact cdf_le_one _ y
    have h3 : |(a n)⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y| ≤ |(a n)⁻¹| * B₁ := by
      rw [mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB₁ y) (abs_nonneg _)
    have ht1 := abs_sub ((P n).real {ω | Y n ω ≤ y} - cdf (gaussianReal 0 1) y)
      ((a n)⁻¹ * p₁.eval y * gaussianPDFReal 0 1 y)
    have ht2 := abs_sub ((P n).real {ω | Y n ω ≤ y}) (cdf (gaussianReal 0 1) y)
    linarith
  have hpi_inv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    linarith [Real.pi_gt_three]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / 5
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [ha.eventually_ge_atTop (max 1 (5 * L₁ * δ / ε)),
    hT_edge.eventually (Iio_mem_nhds hδ_pos),
    (hdiff δ hδ_pos).eventually (Iio_mem_nhds hδ_pos)] with n ha_ge hT_lt hdiff_lt
  have ha_ge1 : 1 ≤ a n := (le_max_left _ _).trans ha_ge
  have ha_pos : 0 < a n := lt_of_lt_of_le zero_lt_one ha_ge1
  have ha_L : 5 * L₁ * δ / ε ≤ a n := (le_max_right _ _).trans ha_ge
  set r_n : ℝ := ⨆ y : ℝ, errF T n y
  set d_n : ℝ := (P n).real {ω | δ / a n < |X n ω - T n ω|}
  have hpt_X : ∀ x : ℝ,
      errF X n x ≤ δ * (a n)⁻¹ + L₁ * δ * ((a n) ^ 2)⁻¹ + r_n + d_n := by
    intro x
    set h : ℝ := δ / a n
    have hh_pos : 0 < h := div_pos hδ_pos ha_pos
    have hh_eq : h = δ * (a n)⁻¹ := div_eq_mul_inv δ (a n)
    -- Upper inclusion `{X_n ≤ x} ⊆ {T_n ≤ x + h} ∪ {|X_n - T_n| > h}`
    have hsub_up : {ω : Ω n | X n ω ≤ x} ⊆
        {ω : Ω n | T n ω ≤ x + h} ∪ {ω : Ω n | h < |X n ω - T n ω|} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_cases hd : h < |X n ω - T n ω|
      · exact Or.inr hd
      · have hle := (abs_le.mp (not_lt.mp hd)).1
        exact Or.inl (by linarith)
    have hprob_up : (P n).real {ω | X n ω ≤ x} ≤ (P n).real {ω | T n ω ≤ x + h} + d_n :=
      (measureReal_mono hsub_up).trans (measureReal_union_le _ _)
    -- Lower inclusion `{T_n ≤ x - h} ⊆ {X_n ≤ x} ∪ {|X_n - T_n| > h}`
    have hsub_lo : {ω : Ω n | T n ω ≤ x - h} ⊆
        {ω : Ω n | X n ω ≤ x} ∪ {ω : Ω n | h < |X n ω - T n ω|} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_cases hd : h < |X n ω - T n ω|
      · exact Or.inr hd
      · have hle := (abs_le.mp (not_lt.mp hd)).2
        exact Or.inl (by linarith)
    have hprob_lo : (P n).real {ω | T n ω ≤ x - h} - d_n ≤ (P n).real {ω | X n ω ≤ x} := by
      have hu := (measureReal_mono (μ := P n) hsub_lo).trans (measureReal_union_le _ _)
      linarith
    -- Variation of `Φ + a_n⁻¹ p₁ φ` at `x + h` and `x - h`
    have hcdf_up : cdf (gaussianReal 0 1) (x + h) - cdf (gaussianReal 0 1) x ≤ h := by
      have hm := abs_stdNormalCDF_sub_le (x + h) x
      rw [add_sub_cancel_left, abs_of_pos hh_pos] at hm
      have hm' : |cdf (gaussianReal 0 1) (x + h) - cdf (gaussianReal 0 1) x| ≤ 1 * h :=
        hm.trans (mul_le_mul_of_nonneg_right hpi_inv_le1 hh_pos.le)
      linarith [(abs_le.mp hm').2]
    have hcdf_lo : -h ≤ cdf (gaussianReal 0 1) (x - h) - cdf (gaussianReal 0 1) x := by
      have hm := abs_stdNormalCDF_sub_le (x - h) x
      rw [show x - h - x = -h from by ring, abs_neg, abs_of_pos hh_pos] at hm
      have hm' : |cdf (gaussianReal 0 1) (x - h) - cdf (gaussianReal 0 1) x| ≤ 1 * h :=
        hm.trans (mul_le_mul_of_nonneg_right hpi_inv_le1 hh_pos.le)
      linarith [(abs_le.mp hm').1]
    have hg1_up : (a n)⁻¹ * p₁.eval (x + h) * gaussianPDFReal 0 1 (x + h) -
        (a n)⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x ≤ L₁ * δ * ((a n) ^ 2)⁻¹ := by
      have hl := hL₁ (x + h) x
      rw [add_sub_cancel_left, abs_of_pos hh_pos] at hl
      have hmul := mul_le_mul_of_nonneg_left ((abs_le.mp hl).2) (inv_nonneg.mpr ha_pos.le)
      calc (a n)⁻¹ * p₁.eval (x + h) * gaussianPDFReal 0 1 (x + h) -
            (a n)⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x
          = (a n)⁻¹ * (p₁.eval (x + h) * gaussianPDFReal 0 1 (x + h) -
              p₁.eval x * gaussianPDFReal 0 1 x) := by ring
        _ ≤ (a n)⁻¹ * (L₁ * h) := hmul
        _ = L₁ * δ * ((a n) ^ 2)⁻¹ := by rw [hh_eq]; ring
    have hg1_lo : -(L₁ * δ * ((a n) ^ 2)⁻¹) ≤
        (a n)⁻¹ * p₁.eval (x - h) * gaussianPDFReal 0 1 (x - h) -
          (a n)⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x := by
      have hl := hL₁ (x - h) x
      rw [show x - h - x = -h from by ring, abs_neg, abs_of_pos hh_pos] at hl
      have hmul := mul_le_mul_of_nonneg_left ((abs_le.mp hl).1) (inv_nonneg.mpr ha_pos.le)
      have heq1 : (a n)⁻¹ * (-(L₁ * h)) = -(L₁ * δ * ((a n) ^ 2)⁻¹) := by
        rw [hh_eq]; ring
      have heq2 : (a n)⁻¹ * (p₁.eval (x - h) * gaussianPDFReal 0 1 (x - h) -
          p₁.eval x * gaussianPDFReal 0 1 x) =
          (a n)⁻¹ * p₁.eval (x - h) * gaussianPDFReal 0 1 (x - h) -
            (a n)⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x := by ring
      linarith
    have hT_xh : errF T n (x + h) ≤ r_n := le_ciSup (hbdd_err T n) (x + h)
    have hT_xmh : errF T n (x - h) ≤ r_n := le_ciSup (hbdd_err T n) (x - h)
    have hT_up := (abs_le.mp hT_xh).2
    have hT_lo := (abs_le.mp hT_xmh).1
    dsimp [errF] at hT_up hT_lo ⊢
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [hh_eq]
    · linarith [hh_eq]
  have hsup_nn : 0 ≤ ⨆ x : ℝ, errF X n x :=
    (abs_nonneg _).trans (le_ciSup (hbdd_err X n) 0)
  have hsup_le : (⨆ x : ℝ, errF X n x) ≤
      δ * (a n)⁻¹ + L₁ * δ * ((a n) ^ 2)⁻¹ + r_n + d_n :=
    ciSup_le hpt_X
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ha_pos.le hsup_nn)]
  have hmul := mul_le_mul_of_nonneg_left hsup_le ha_pos.le
  have hexpand : a n * (δ * (a n)⁻¹ + L₁ * δ * ((a n) ^ 2)⁻¹ + r_n + d_n) =
      δ + (L₁ * δ) / a n + a n * r_n + a n * d_n := by
    field_simp [ha_pos.ne']
  have hLa_le : (L₁ * δ) / a n ≤ ε / 5 := by
    rw [div_le_iff₀ ha_pos]
    have h1 := (div_le_iff₀ hε).mp ha_L
    linarith
  have hδ_def : δ = ε / 5 := rfl
  linarith

/-! ### Section 9.10: Second-Order Cornish-Fisher Quantile Inversion (Theorem 9.14) -/

private lemma strictMono_stdNormalCDF_ch09 : StrictMono (cdf (gaussianReal 0 1)) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [show cdf (gaussianReal 0 1) = Hansen_PSE.Ch05.stdNormalCDF from rfl,
    (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF x).deriv, Hansen_PSE.Ch05.stdNormalPDF,
    gaussianPDFReal_def]
  positivity

private lemma exists_stdNormalCDF_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ q : ℝ, cdf (gaussianReal 0 1) q = α := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF x).continuousAt
  obtain ⟨a, ha⟩ := Filter.Eventually.exists
    ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually (Iio_mem_nhds hα0))
  obtain ⟨b, hb⟩ := Filter.Eventually.exists
    ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually (Ioi_mem_nhds hα1))
  have hab : a ≤ b := by
    by_contra hgt
    have hlt := strictMono_stdNormalCDF_ch09 (not_le.mp hgt)
    linarith
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨q, hq⟩

/-- PSE Theorem 9.14.
Standard normal quantile `Φ⁻¹(α)` on `α ∈ (0, 1)`, chosen as the unique solution to
`cdf (gaussianReal 0 1) q = α` (`0` outside `(0, 1)`). -/
def normalQuantile (α : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then Classical.choose (exists_stdNormalCDF_eq h.1 h.2) else 0

/-- PSE Theorem 9.14.
Characterization of `normalQuantile`: for every `α ∈ (0, 1)`,
`cdf (gaussianReal 0 1) (normalQuantile α) = α`. -/
theorem cdf_normalQuantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cdf (gaussianReal 0 1) (normalQuantile α) = α := by
  have h : 0 < α ∧ α < 1 := ⟨hα0, hα1⟩
  simp only [normalQuantile, h]
  exact Classical.choose_spec (exists_stdNormalCDF_eq hα0 hα1)

/-- PSE Theorem 9.14.
Second-order Cornish-Fisher quantile expansion (`(9.13)`-`(9.15)`), uniform over compact interior
quantile levels `α ∈ [ε, 1 - ε]` (`0 < ε < 1/2`): if `G` admits a uniform two-term Edgeworth
expansion `HasEdgeworth G p₁ p₂`, `q` satisfies `Φ(q α) = α` on `[ε, 1 - ε]`, and `q_n` is any
generalized quantile sequence satisfying `G_n(q_n-) ≤ α ≤ G_n(q_n)` (`∀ y < q_n n α, G n y ≤ α` and
`α ≤ G n (q_n n α)`), then uniformly in `α ∈ [ε, 1 - ε]`,
`q_n(α) = q(α) - n^{-1/2} p₁(q(α)) + n⁻¹ (-p₂(q(α)) + p₁(q(α)) p₁'(q(α)) - (1/2) q(α) p₁(q(α))²) + o(n⁻¹)`. -/
theorem theorem_9_14
    {G : ℕ → ℝ → ℝ} {p₁ p₂ : Polynomial ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hEdge : HasEdgeworth G p₁ p₂)
    {q : ℝ → ℝ}
    (hq : ∀ α ∈ Set.Icc ε (1 - ε), cdf (gaussianReal 0 1) (q α) = α)
    {q_n : ℕ → ℝ → ℝ}
    (hq_n : ∀ n : ℕ, ∀ α ∈ Set.Icc ε (1 - ε),
      (∀ y : ℝ, y < q_n n α → G n y ≤ α) ∧ α ≤ G n (q_n n α)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ⨆ α : Set.Icc ε (1 - ε),
      |q_n n α.1 - (q α.1 - (Real.sqrt (n : ℝ))⁻¹ * p₁.eval (q α.1) +
        (n : ℝ)⁻¹ * (-p₂.eval (q α.1) + p₁.eval (q α.1) * p₁.derivative.eval (q α.1) -
          (1 / 2 : ℝ) * q α.1 * (p₁.eval (q α.1)) ^ 2))|) atTop (𝓝 0) := by
  have hε_le : ε ≤ 1 - ε := by linarith
  have hmem_lo : ε ∈ Set.Icc ε (1 - ε) := ⟨le_rfl, hε_le⟩
  have hmem_hi : 1 - ε ∈ Set.Icc ε (1 - ε) := ⟨hε_le, le_rfl⟩
  -- Step 1: Uniform bound `|q α| ≤ K` for `α ∈ [ε, 1 - ε]` via `StrictMono Φ`
  set K : ℝ := max |q ε| |q (1 - ε)|
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  have hq_bdd : ∀ α ∈ Set.Icc ε (1 - ε), |q α| ≤ K := by
    intro α hα
    have hlo_cdf : cdf (gaussianReal 0 1) (q ε) ≤ cdf (gaussianReal 0 1) (q α) := by
      rw [hq ε hmem_lo, hq α hα]; exact hα.1
    have hhi_cdf : cdf (gaussianReal 0 1) (q α) ≤ cdf (gaussianReal 0 1) (q (1 - ε)) := by
      rw [hq α hα, hq (1 - ε) hmem_hi]; exact hα.2
    have hlo_q : q ε ≤ q α := strictMono_stdNormalCDF_ch09.le_iff_le.mp hlo_cdf
    have hhi_q : q α ≤ q (1 - ε) := strictMono_stdNormalCDF_ch09.le_iff_le.mp hhi_cdf
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (q ε), le_max_left |q ε| |q (1 - ε)|]
    · linarith [le_abs_self (q (1 - ε)), le_max_right |q ε| |q (1 - ε)|]
  -- Density lower bound `c₀ = φ(K + 1) > 0` on `[-K - 1, K + 1]`
  set c₀ : ℝ := gaussianPDFReal 0 1 (K + 1)
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]; rw [gaussianPDFReal_def]; positivity
  have hφ_lb : ∀ z : ℝ, |z| ≤ K + 1 → c₀ ≤ gaussianPDFReal 0 1 z := by
    intro z hz
    dsimp [c₀]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : z ^ 2 ≤ (K + 1) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg z) hz 2
    linarith
  -- Smoothness and derivative bounds for `Φ`, `g₁ = p₁ φ`, `g₂ = p₂ φ`
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_poly_mul_stdNormalPDF p₁
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_poly_mul_stdNormalPDF p₂
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := exists_lipschitz_poly_mul_stdNormalPDF p₁
  obtain ⟨L₂, hL₂_nn, hL₂⟩ := exists_lipschitz_poly_mul_stdNormalPDF p₂
  -- `Φ'''(z) = (z² - 1) φ(z)` bound for 2nd-order Taylor of `Φ`
  let P_Φ3 : Polynomial ℝ := Polynomial.X ^ 2 - 1
  obtain ⟨M_Φ3, hM_Φ3_nn, hM_Φ3⟩ := exists_bound_poly_mul_stdNormalPDF P_Φ3
  have hΦ_d1 : ∀ z, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 z) z :=
    Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF
  have hΦ_d2 : ∀ z, HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z :=
    Hansen_PSE.Ch05.hasDerivAt_stdNormalPDF'
  have hΦ_d3 : ∀ z, HasDerivAt (fun y : ℝ => -y * gaussianPDFReal 0 1 y)
      (P_Φ3.eval z * gaussianPDFReal 0 1 z) z := by
    intro z
    have h := hasDerivAt_poly_mul_stdNormalPDF (-Polynomial.X) z
    have hfn : (fun y : ℝ => (-Polynomial.X : Polynomial ℝ).eval y * gaussianPDFReal 0 1 y) =
        fun y => -y * gaussianPDFReal 0 1 y := by ext y; simp
    rw [hfn] at h
    exact h.congr_deriv (by
      simp only [P_Φ3, Polynomial.derivative_neg, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_neg, Polynomial.eval_mul]
      ring)
  -- `g₁ = p₁ φ` first and second derivatives for 1st-order Taylor of `p₁ φ`
  let Q₁ : Polynomial ℝ := Polynomial.derivative p₁ - Polynomial.X * p₁
  let Q₁_2 : Polynomial ℝ := Polynomial.derivative Q₁ - Polynomial.X * Q₁
  obtain ⟨M_g1_2, hM_g1_2_nn, hM_g1_2⟩ := exists_bound_poly_mul_stdNormalPDF Q₁_2
  obtain ⟨B_Q₁, hB_Q₁_nn, hB_Q₁⟩ := exists_bound_poly_mul_stdNormalPDF Q₁
  let G_hat : ℕ → ℝ → ℝ := fun n x =>
    cdf (gaussianReal 0 1) x +
      (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
      (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x
  -- Lower slope of `Φ` on `[-K - 1, K + 1]`: `Φ(z) - Φ(z - 1) ≥ c₀` and `Φ(z + 1) - Φ(z) ≥ c₀`
  have hΦ_step : ∀ z : ℝ, |z| ≤ K →
      cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - 1) ≥ c₀ ∧
      cdf (gaussianReal 0 1) (z + 1) - cdf (gaussianReal 0 1) z ≥ c₀ := by
    intro z hz
    have hd_sub : ∀ u : ℝ, HasDerivAt (fun s : ℝ => cdf (gaussianReal 0 1) s - c₀ * s)
        (gaussianPDFReal 0 1 u - c₀ * 1) u := fun u =>
      (hΦ_d1 u).fun_sub (show HasDerivAt (fun s : ℝ => c₀ * s) (c₀ * 1) u from
        (hasDerivAt_id u).const_mul c₀)
    have hmono_aux : MonotoneOn (fun u : ℝ => cdf (gaussianReal 0 1) u - c₀ * u)
        (Set.Icc (-K - 1) (K + 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun u _ => (hd_sub u).continuousAt.continuousWithinAt)
        (fun u _ => (hd_sub u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hd_sub u).deriv]
      have hu_abs : |u| ≤ K + 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hlb := hφ_lb u hu_abs
      linarith
    obtain ⟨hz_lo, hz_hi⟩ := abs_le.mp hz
    have hm1 : z - 1 ∈ Set.Icc (-K - 1) (K + 1) := ⟨by linarith, by linarith⟩
    have hm0 : z ∈ Set.Icc (-K - 1) (K + 1) := ⟨by linarith, by linarith⟩
    have hp1 : z + 1 ∈ Set.Icc (-K - 1) (K + 1) := ⟨by linarith, by linarith⟩
    have h1 := hmono_aux hm1 hm0 (by linarith)
    have h2 := hmono_aux hm0 hp1 (by linarith)
    dsimp only at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Polynomials `p₁₁` and `p₂₁` and uniform bounds on `[-K, K]`
  let p₁₁_poly : Polynomial ℝ := -p₁
  let p₂₁_poly : Polynomial ℝ :=
    -p₂ + p₁ * Polynomial.derivative p₁ - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * p₁ ^ 2
  have hp_poly_bdd : ∀ P : Polynomial ℝ, ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ z : ℝ, |z| ≤ K → |P.eval z| ≤ C_P := by
    intro P
    refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * K ^ k,
      Finset.sum_nonneg fun k _ => by positivity, fun z hz => ?_⟩
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz k) (abs_nonneg _)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := hp_poly_bdd p₁₁_poly
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := hp_poly_bdd p₂₁_poly
  set C_δ : ℝ := C₁ + C₂
  have hC_δ_nn : 0 ≤ C_δ := by positivity
  let q_star : ℕ → ℝ → ℝ := fun n α =>
    q α - (Real.sqrt (n : ℝ))⁻¹ * p₁.eval (q α) +
      (n : ℝ)⁻¹ * (-p₂.eval (q α) + p₁.eval (q α) * p₁.derivative.eval (q α) -
        (1 / 2 : ℝ) * q α * (p₁.eval (q α)) ^ 2)
  -- Global Lipschitz constant of `G_hat n` for `n ≥ 1`
  set L_G : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ + L₁ + L₂
  have hL_G_nn : 0 ≤ L_G := by positivity
  have hGhat_lip : ∀ {n : ℕ}, 1 ≤ n → ∀ u v : ℝ, |G_hat n u - G_hat n v| ≤ L_G * |u - v| := by
    intro n hn1 u v
    have hrs_le1 : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have hn_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
    have hc := abs_stdNormalCDF_sub_le u v
    have hp1 : |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v| ≤ L₁ * |u - v| := by
      have hrew : (Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v =
          (Real.sqrt (n : ℝ))⁻¹ *
            (p₁.eval u * gaussianPDFReal 0 1 u - p₁.eval v * gaussianPDFReal 0 1 v) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul hrs_le1 (hL₁ u v) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hp2 : |(n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
        (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v| ≤ L₂ * |u - v| := by
      have hrew : (n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
          (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v =
          (n : ℝ)⁻¹ *
            (p₂.eval u * gaussianPDFReal 0 1 u - p₂.eval v * gaussianPDFReal 0 1 v) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul hn_le1 (hL₂ u v) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdecomp : G_hat n u - G_hat n v =
        (cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v) +
        ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v) +
        ((n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
          (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v) := by dsimp [G_hat]; ring
    rw [hdecomp]
    have ht1 := abs_add_le
      ((cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v) +
        ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v))
      ((n : ℝ)⁻¹ * p₂.eval u * gaussianPDFReal 0 1 u -
        (n : ℝ)⁻¹ * p₂.eval v * gaussianPDFReal 0 1 v)
    have ht2 := abs_add_le
      (cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v)
      ((Real.sqrt (n : ℝ))⁻¹ * p₁.eval u * gaussianPDFReal 0 1 u -
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval v * gaussianPDFReal 0 1 v)
    have hL_eq : (Real.sqrt (2 * Real.pi))⁻¹ * |u - v| + L₁ * |u - v| + L₂ * |u - v| =
        L_G * |u - v| := by dsimp [L_G]; ring
    linarith
  -- Step 2 constant `C_star` so `|G_hat n (q_star n α) - α| ≤ C_star * (√n)⁻³` for `n ≥ 1`
  set C_alg : ℝ := (K / 2) * (2 * C₁ * C₂ + C₂ ^ 2) + C₂ * B_Q₁
  set C_star : ℝ := M_Φ3 * C_δ ^ 3 + M_g1_2 * C_δ ^ 2 + L₂ * C_δ + C_alg
  have hC_star_nn : 0 ≤ C_star := by positivity
  have hqstar_approx : ∀ {n : ℕ}, 1 ≤ n → ∀ α ∈ Set.Icc ε (1 - ε),
      |G_hat n (q_star n α) - α| ≤ C_star * ((Real.sqrt (n : ℝ))⁻¹) ^ 3 := by
    intro n hn1 α hα
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    set s : ℝ := (Real.sqrt (n : ℝ))⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hs_le1 : s ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have hs_sq : s ^ 2 = (n : ℝ)⁻¹ := by
      dsimp [s]; rw [inv_pow, Real.sq_sqrt hn_pos.le]
    set z : ℝ := q α
    have hz_bdd : |z| ≤ K := hq_bdd α hα
    set a₁ : ℝ := p₁₁_poly.eval z
    set a₂ : ℝ := p₂₁_poly.eval z
    have ha₁_bdd : |a₁| ≤ C₁ := hC₁ z hz_bdd
    have ha₂_bdd : |a₂| ≤ C₂ := hC₂ z hz_bdd
    have ha₁_def : a₁ = -p₁.eval z := by simp [a₁, p₁₁_poly]
    have ha₂_def : a₂ = -p₂.eval z + p₁.eval z * p₁.derivative.eval z -
        (1 / 2 : ℝ) * z * (p₁.eval z) ^ 2 := by simp [a₂, p₂₁_poly]
    set δ : ℝ := s * a₁ + s ^ 2 * a₂
    have hq_star_eq : q_star n α = z + δ := by
      dsimp [q_star, z, δ]
      rw [hs_sq, ha₁_def, ha₂_def]
      ring
    have hδ_bdd : |δ| ≤ C_δ * s := by
      have hs2_le_s : s ^ 2 ≤ s := by
        calc s ^ 2 = s * s := sq s
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs_le1 hs_pos.le
          _ = s := one_mul s
      calc |δ| ≤ |s * a₁| + |s ^ 2 * a₂| := abs_add_le _ _
        _ = s * |a₁| + s ^ 2 * |a₂| := by
            rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos (sq_pos_of_pos hs_pos)]
        _ ≤ s * C₁ + s * C₂ := add_le_add
            (mul_le_mul_of_nonneg_left ha₁_bdd hs_pos.le)
            (mul_le_mul hs2_le_s ha₂_bdd (abs_nonneg _) hs_pos.le)
        _ = C_δ * s := by dsimp [C_δ]; ring
    -- Taylor bounds on the 3 summands of `G_hat n (z + δ)`
    have ht_Φ : |cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) z -
        δ * gaussianPDFReal 0 1 z - (δ ^ 2 / 2) * (-z * gaussianPDFReal 0 1 z)| ≤
        M_Φ3 * C_δ ^ 3 * s ^ 3 := by
      have h1 := abs_sub_quad_le_cube_of_deriv3_bdd hM_Φ3_nn hΦ_d1 hΦ_d2 hΦ_d3 hM_Φ3 z δ
      have hd3 : |δ| ^ 3 ≤ (C_δ * s) ^ 3 := pow_le_pow_left₀ (abs_nonneg δ) hδ_bdd 3
      calc |cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) z -
            δ * gaussianPDFReal 0 1 z - (δ ^ 2 / 2) * (-z * gaussianPDFReal 0 1 z)|
          ≤ M_Φ3 * |δ| ^ 3 := h1
        _ ≤ M_Φ3 * (C_δ * s) ^ 3 := mul_le_mul_of_nonneg_left hd3 hM_Φ3_nn
        _ = M_Φ3 * C_δ ^ 3 * s ^ 3 := by ring
    have ht_g1 : |s * (p₁.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
        s * (p₁.eval z * gaussianPDFReal 0 1 z +
          δ * (Q₁.eval z * gaussianPDFReal 0 1 z))| ≤ M_g1_2 * C_δ ^ 2 * s ^ 3 := by
      have h1 := abs_sub_linear_le_sq_of_deriv2_bdd hM_g1_2_nn
        (hasDerivAt_poly_mul_stdNormalPDF p₁)
        (hasDerivAt_poly_mul_stdNormalPDF Q₁) hM_g1_2 z δ
      have hd2 : δ ^ 2 ≤ (C_δ * s) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg δ) hδ_bdd 2
      have hrew : s * (p₁.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
          s * (p₁.eval z * gaussianPDFReal 0 1 z + δ * (Q₁.eval z * gaussianPDFReal 0 1 z)) =
          s * (p₁.eval (z + δ) * gaussianPDFReal 0 1 (z + δ) -
            p₁.eval z * gaussianPDFReal 0 1 z - δ * (Q₁.eval z * gaussianPDFReal 0 1 z)) := by ring
      rw [hrew, abs_mul, abs_of_pos hs_pos]
      calc s * |p₁.eval (z + δ) * gaussianPDFReal 0 1 (z + δ) -
            p₁.eval z * gaussianPDFReal 0 1 z - δ * (Q₁.eval z * gaussianPDFReal 0 1 z)|
          ≤ s * (M_g1_2 * (C_δ * s) ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hd2 hM_g1_2_nn)) hs_pos.le
        _ = M_g1_2 * C_δ ^ 2 * s ^ 3 := by ring
    have ht_g2 : |s ^ 2 * (p₂.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
        s ^ 2 * (p₂.eval z * gaussianPDFReal 0 1 z)| ≤ L₂ * C_δ * s ^ 3 := by
      have h1 := hL₂ (z + δ) z
      rw [add_sub_cancel_left] at h1
      have hrew : s ^ 2 * (p₂.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
          s ^ 2 * (p₂.eval z * gaussianPDFReal 0 1 z) =
          s ^ 2 * (p₂.eval (z + δ) * gaussianPDFReal 0 1 (z + δ) -
            p₁.eval z * 0 - p₂.eval z * gaussianPDFReal 0 1 z) := by ring
      have hrew2 : p₁.eval z * 0 = 0 := mul_zero _
      rw [hrew, hrew2, sub_zero, abs_mul, abs_of_pos (sq_pos_of_pos hs_pos)]
      calc s ^ 2 * |p₂.eval (z + δ) * gaussianPDFReal 0 1 (z + δ) -
            p₂.eval z * gaussianPDFReal 0 1 z|
          ≤ s ^ 2 * (L₂ * (C_δ * s)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hδ_bdd hL₂_nn))
              (sq_nonneg s)
        _ = L₂ * C_δ * s ^ 3 := by ring
    -- Exact cancellation of the `s` and `s²` polynomial terms at `z`
    have hQ₁_eval : Q₁.eval z = p₁.derivative.eval z - z * p₁.eval z := by
      simp [Q₁]
    have halg_cancel : cdf (gaussianReal 0 1) z + δ * gaussianPDFReal 0 1 z +
        (δ ^ 2 / 2) * (-z * gaussianPDFReal 0 1 z) +
        s * (p₁.eval z * gaussianPDFReal 0 1 z + δ * (Q₁.eval z * gaussianPDFReal 0 1 z)) +
        s ^ 2 * (p₂.eval z * gaussianPDFReal 0 1 z) - α =
        s ^ 3 * ((-z / 2) * (2 * a₁ * a₂ + s * a₂ ^ 2) * gaussianPDFReal 0 1 z +
          a₂ * (Q₁.eval z * gaussianPDFReal 0 1 z)) := by
      rw [hq α hα]
      dsimp [δ]
      rw [hQ₁_eval, ha₁_def, ha₂_def]
      ring
    have halg_bdd : |s ^ 3 * ((-z / 2) * (2 * a₁ * a₂ + s * a₂ ^ 2) * gaussianPDFReal 0 1 z +
        a₂ * (Q₁.eval z * gaussianPDFReal 0 1 z))| ≤ C_alg * s ^ 3 := by
      rw [abs_mul, abs_of_pos (pow_pos hs_pos 3), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hφ_le1 : gaussianPDFReal 0 1 z ≤ 1 := by
        refine (stdNormalPDF_le_inv_sqrt_two_pi z).trans ?_
        refine inv_le_one_of_one_le₀ ?_
        rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_; linarith [Real.pi_gt_three]
      have hterm1 : |(-z / 2) * (2 * a₁ * a₂ + s * a₂ ^ 2) * gaussianPDFReal 0 1 z| ≤
          (K / 2) * (2 * C₁ * C₂ + C₂ ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
        have hz2 : |-z / 2| ≤ K / 2 := by
          rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right hz_bdd zero_le_two
        have hmid : |2 * a₁ * a₂ + s * a₂ ^ 2| ≤ 2 * C₁ * C₂ + C₂ ^ 2 := by
          have hm1 : |2 * a₁ * a₂| ≤ 2 * C₁ * C₂ := by
            rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
            calc 2 * (|a₁| * |a₂|) ≤ 2 * (C₁ * C₂) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul ha₁_bdd ha₂_bdd (abs_nonneg _) hC₁_nn) zero_le_two
              _ = 2 * C₁ * C₂ := by ring
          have hm2 : |s * a₂ ^ 2| ≤ C₂ ^ 2 := by
            rw [abs_mul, abs_of_pos hs_pos, abs_pow]
            calc s * |a₂| ^ 2 ≤ 1 * C₂ ^ 2 :=
                  mul_le_mul hs_le1 (pow_le_pow_left₀ (abs_nonneg _) ha₂_bdd 2) (sq_nonneg _) zero_le_one
              _ = C₂ ^ 2 := one_mul _
          linarith [abs_add_le (2 * a₁ * a₂) (s * a₂ ^ 2)]
        calc |-z / 2| * |2 * a₁ * a₂ + s * a₂ ^ 2| * gaussianPDFReal 0 1 z
            ≤ (K / 2) * (2 * C₁ * C₂ + C₂ ^ 2) * 1 :=
              mul_le_mul (mul_le_mul hz2 hmid (abs_nonneg _) (by positivity))
                hφ_le1 (gaussianPDFReal_nonneg 0 1 z) (by positivity)
          _ = (K / 2) * (2 * C₁ * C₂ + C₂ ^ 2) := mul_one _
      have hterm2 : |a₂ * (Q₁.eval z * gaussianPDFReal 0 1 z)| ≤ C₂ * B_Q₁ := by
        rw [abs_mul]
        exact mul_le_mul ha₂_bdd (hB_Q₁ z) (abs_nonneg _) hC₂_nn
      dsimp [C_alg]
      linarith [abs_add_le
        ((-z / 2) * (2 * a₁ * a₂ + s * a₂ ^ 2) * gaussianPDFReal 0 1 z)
        (a₂ * (Q₁.eval z * gaussianPDFReal 0 1 z))]
    -- Combine the 3 Taylor remainders + `halg_bdd`
    have hG_eq : G_hat n (q_star n α) - α =
        (cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) z -
          δ * gaussianPDFReal 0 1 z - (δ ^ 2 / 2) * (-z * gaussianPDFReal 0 1 z)) +
        (s * (p₁.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
          s * (p₁.eval z * gaussianPDFReal 0 1 z + δ * (Q₁.eval z * gaussianPDFReal 0 1 z))) +
        (s ^ 2 * (p₂.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
          s ^ 2 * (p₂.eval z * gaussianPDFReal 0 1 z)) +
        (cdf (gaussianReal 0 1) z + δ * gaussianPDFReal 0 1 z +
          (δ ^ 2 / 2) * (-z * gaussianPDFReal 0 1 z) +
          s * (p₁.eval z * gaussianPDFReal 0 1 z + δ * (Q₁.eval z * gaussianPDFReal 0 1 z)) +
          s ^ 2 * (p₂.eval z * gaussianPDFReal 0 1 z) - α) := by
      rw [hq_star_eq]
      dsimp [G_hat]
      rw [← hs_sq]
      ring
    rw [hG_eq, halg_cancel]
    set tA := cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) z -
      δ * gaussianPDFReal 0 1 z - (δ ^ 2 / 2) * (-z * gaussianPDFReal 0 1 z)
    set tB := s * (p₁.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
      s * (p₁.eval z * gaussianPDFReal 0 1 z + δ * (Q₁.eval z * gaussianPDFReal 0 1 z))
    set tC := s ^ 2 * (p₂.eval (z + δ) * gaussianPDFReal 0 1 (z + δ)) -
      s ^ 2 * (p₂.eval z * gaussianPDFReal 0 1 z)
    set tD := s ^ 3 * ((-z / 2) * (2 * a₁ * a₂ + s * a₂ ^ 2) * gaussianPDFReal 0 1 z +
      a₂ * (Q₁.eval z * gaussianPDFReal 0 1 z))
    have htri1 := abs_add_le (tA + tB + tC) tD
    have htri2 := abs_add_le (tA + tB) tC
    have htri3 := abs_add_le tA tB
    have hsum_C : M_Φ3 * C_δ ^ 3 * s ^ 3 + M_g1_2 * C_δ ^ 2 * s ^ 3 +
        L₂ * C_δ * s ^ 3 + C_alg * s ^ 3 = C_star * s ^ 3 := by dsimp [C_star]; ring
    linarith
  -- Step 3: MVT inversion on `[-K - 1, K + 1]` for sufficiently large `n`
  rw [Metric.tendsto_nhds]
  intro η_goal hη_goal
  -- Threshold `N₀` so for `n ≥ N₀`:
  -- (i) `(√n)⁻¹ * (B₁ + B₂) + (c₀ / 6) * n⁻¹ ≤ c₀ / 3` (ensuring `|q_n - q| ≤ 1`),
  -- (ii) `C_δ * (√n)⁻¹ ≤ 1` (ensuring `|q_star - q| ≤ 1`),
  -- (iii) `(√n)⁻¹ * (L₁ + L₂) ≤ c₀ / 2` (ensuring `G_hat_n' ≥ c₀ / 2` on `[-K - 1, K + 1]`),
  -- (iv) `(2 / c₀) * (L_G / n + C_star / √n) < η_goal / 2`.
  obtain ⟨B_Q₂, hB_Q₂_nn, hB_Q₂⟩ :=
    exists_bound_poly_mul_stdNormalPDF (Polynomial.derivative p₂ - Polynomial.X * p₂)
  set R_thresh : ℝ := max
    (max (((6 * (B₁ + B₂)) / c₀) ^ 2) ((C_δ) ^ 2))
    (max (((2 * (B_Q₁ + B_Q₂)) / c₀) ^ 2)
      (max (8 * L_G / (c₀ * η_goal)) (((8 * C_star) / (c₀ * η_goal)) ^ 2)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt R_thresh
  set η_edge : ℝ := min (c₀ / 6) (c₀ * η_goal / 8)
  have hη_edge_pos : 0 < η_edge := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (max N₀ 2), hEdge η_edge hη_edge_pos] with n hn_ge hn_edge
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn_ge
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_gt_R : R_thresh < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 2).trans hn_ge))
  set s : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hs_le1 : s ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have hn_inv_le_s : (n : ℝ)⁻¹ ≤ s := by
    dsimp [s]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    exact inv_anti₀ (Real.sqrt_pos.mpr hn_pos) (by nlinarith)
  -- Helper: if `A ≥ 0` and `A² < n`, then `A * s ≤ 1` (`s = (√n)⁻¹`)
  have sq_lt_imp : ∀ {A : ℝ}, 0 ≤ A → A ^ 2 < (n : ℝ) → A * s ≤ 1 := by
    intro A hA hlt
    dsimp [s]
    rw [← div_eq_mul_inv]
    refine (div_le_one (Real.sqrt_pos.mpr hn_pos)).mpr ?_
    rw [← Real.sqrt_sq hA]
    exact Real.sqrt_le_sqrt hlt.le
  -- Check (i): `|G n x - Φ(x)| ≤ c₀ / 3` for all `x : ℝ`
  have hG_Φ_close : ∀ x : ℝ, |G n x - cdf (gaussianReal 0 1) x| ≤ c₀ / 3 := by
    intro x
    have hr1 : ((6 * (B₁ + B₂)) / c₀) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn_gt_R
    have hsB : ((6 * (B₁ + B₂)) / c₀) * s ≤ 1 := sq_lt_imp (by positivity) hr1
    have hsB' : (B₁ + B₂) * s ≤ c₀ / 6 := by
      have h := mul_le_mul_of_nonneg_left hsB (by positivity : 0 ≤ c₀ / 6)
      have heq : (c₀ / 6) * (((6 * (B₁ + B₂)) / c₀) * s) = (B₁ + B₂) * s := by
        field_simp [hc₀_pos.ne']
      linarith
    have he := hn_edge x
    have he_le : η_edge * (n : ℝ)⁻¹ ≤ c₀ / 6 := by
      have h1 : η_edge ≤ c₀ / 6 := min_le_left _ _
      have h2 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
      calc η_edge * (n : ℝ)⁻¹ ≤ (c₀ / 6) * 1 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = c₀ / 6 := mul_one _
    have ht1 : |s * p₁.eval x * gaussianPDFReal 0 1 x| ≤ B₁ * s := by
      rw [mul_assoc, abs_mul, abs_of_pos hs_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₁ x) hs_pos.le
    have ht2 : |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| ≤ B₂ * s := by
      rw [mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |p₂.eval x * gaussianPDFReal 0 1 x|
          ≤ s * B₂ := mul_le_mul hn_inv_le_s (hB₂ x) (abs_nonneg _) hs_pos.le
        _ = B₂ * s := mul_comm _ _
    dsimp [s] at ht1
    set p1t := (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x
    set p2t := (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x
    have hdecomp : G n x - cdf (gaussianReal 0 1) x =
        (G n x - (cdf (gaussianReal 0 1) x + p1t + p2t)) + p1t + p2t := by ring
    rw [hdecomp]
    have htri1 := abs_add_le ((G n x - (cdf (gaussianReal 0 1) x + p1t + p2t)) + p1t) p2t
    have htri2 := abs_add_le (G n x - (cdf (gaussianReal 0 1) x + p1t + p2t)) p1t
    linarith
  -- Deduce `q_n n α ∈ [-K - 1, K + 1]` and `q_star n α ∈ [-K - 1, K + 1]` for all `α ∈ [ε, 1 - ε]`
  have hqn_in_Icc : ∀ α ∈ Set.Icc ε (1 - ε), q_n n α ∈ Set.Icc (-K - 1) (K + 1) := by
    intro α hα
    obtain ⟨hstep_lo, hstep_hi⟩ := hΦ_step (q α) (hq_bdd α hα)
    obtain ⟨hqn_lo_spec, hqn_hi_spec⟩ := hq_n n α hα
    have hlo_q : q α - 1 ≤ q_n n α := by
      by_contra hlt
      have hlt' : q_n n α < q α - 1 := not_le.mp hlt
      have hΦ_lt : cdf (gaussianReal 0 1) (q_n n α) < cdf (gaussianReal 0 1) (q α - 1) :=
        strictMono_stdNormalCDF_ch09 hlt'
      have hG_hi := (abs_le.mp (hG_Φ_close (q_n n α))).2
      have hcdf_eq := hq α hα
      linarith
    have hhi_q : q_n n α ≤ q α + 1 := by
      by_contra hgt
      have hgt' : q α + 1 < q_n n α := not_le.mp hgt
      have hG_le : G n (q α + 1) ≤ α := hqn_lo_spec (q α + 1) hgt'
      have hG_lo := (abs_le.mp (hG_Φ_close (q α + 1))).1
      have hcdf_eq := hq α hα
      linarith
    obtain ⟨hq_a, hq_b⟩ := abs_le.mp (hq_bdd α hα)
    exact ⟨by linarith, by linarith⟩
  have hqstar_in_Icc : ∀ α ∈ Set.Icc ε (1 - ε), q_star n α ∈ Set.Icc (-K - 1) (K + 1) := by
    intro α hα
    have hr2 : C_δ ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn_gt_R
    have hCδ_s : C_δ * s ≤ 1 := sq_lt_imp hC_δ_nn hr2
    set z := q α
    have hz_bdd := hq_bdd α hα
    have hs2_le_s : (n : ℝ)⁻¹ ≤ s := hn_inv_le_s
    have hdiff_le1 : |q_star n α - z| ≤ 1 := by
      have heq : q_star n α - z = s * p₁₁_poly.eval z + (n : ℝ)⁻¹ * p₂₁_poly.eval z := by
        dsimp [q_star, z, s, p₁₁_poly, p₂₁_poly]
        simp only [Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        ring
      rw [heq]
      calc |s * p₁₁_poly.eval z + (n : ℝ)⁻¹ * p₂₁_poly.eval z|
          ≤ |s * p₁₁_poly.eval z| + |(n : ℝ)⁻¹ * p₂₁_poly.eval z| := abs_add_le _ _
        _ = s * |p₁₁_poly.eval z| + (n : ℝ)⁻¹ * |p₂₁_poly.eval z| := by
            rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos (inv_pos.mpr hn_pos)]
        _ ≤ s * C₁ + s * C₂ := add_le_add
            (mul_le_mul_of_nonneg_left (hC₁ z hz_bdd) hs_pos.le)
            (mul_le_mul hs2_le_s (hC₂ z hz_bdd) (abs_nonneg _) hs_pos.le)
        _ = C_δ * s := by dsimp [C_δ]; ring
        _ ≤ 1 := hCδ_s
    obtain ⟨hz1, hz2⟩ := abs_le.mp hz_bdd
    obtain ⟨hd1, hd2⟩ := abs_le.mp hdiff_le1
    exact ⟨by linarith, by linarith⟩
  -- Lower bound `(c₀ / 2) * |u - v| ≤ |G_hat n u - G_hat n v|` on `[-K - 1, K + 1]`
  have hGhat_lower : ∀ u ∈ Set.Icc (-K - 1) (K + 1), ∀ v ∈ Set.Icc (-K - 1) (K + 1),
      (c₀ / 2) * |u - v| ≤ |G_hat n u - G_hat n v| := by
    have hr3 : ((2 * (B_Q₁ + B_Q₂)) / c₀) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_gt_R
    have hsL : ((2 * (B_Q₁ + B_Q₂)) / c₀) * s ≤ 1 := sq_lt_imp (by positivity) hr3
    have hsL' : (B_Q₁ + B_Q₂) * s ≤ c₀ / 2 := by
      have h := mul_le_mul_of_nonneg_left hsL (by positivity : 0 ≤ c₀ / 2)
      have heq : (c₀ / 2) * (((2 * (B_Q₁ + B_Q₂)) / c₀) * s) = (B_Q₁ + B_Q₂) * s := by
        field_simp [hc₀_pos.ne']
      linarith
    have hd_Gsub : ∀ z : ℝ, HasDerivAt (fun y : ℝ => G_hat n y - (c₀ / 2) * y)
        ((gaussianPDFReal 0 1 z +
          s * (Q₁.eval z * gaussianPDFReal 0 1 z) +
          (n : ℝ)⁻¹ * ((Polynomial.derivative p₂ - Polynomial.X * p₂).eval z *
            gaussianPDFReal 0 1 z)) - (c₀ / 2) * 1) z := by
      intro z
      have hd0 := hΦ_d1 z
      have hd1 := (hasDerivAt_poly_mul_stdNormalPDF p₁ z).const_mul s
      have hd2 := (hasDerivAt_poly_mul_stdNormalPDF p₂ z).const_mul (n : ℝ)⁻¹
      have hG := (hd0.fun_add hd1).fun_add hd2
      have hfn : (fun y : ℝ => (cdf (gaussianReal 0 1) y +
          s * (p₁.eval y * gaussianPDFReal 0 1 y)) +
          (n : ℝ)⁻¹ * (p₂.eval y * gaussianPDFReal 0 1 y)) = G_hat n := by
        ext y; dsimp [G_hat, s]; ring
      rw [hfn] at hG
      exact hG.fun_sub (show HasDerivAt (fun y : ℝ => (c₀ / 2) * y) ((c₀ / 2) * 1) z from
        (hasDerivAt_id z).const_mul (c₀ / 2))
    have hmono_G : MonotoneOn (fun z : ℝ => G_hat n z - (c₀ / 2) * z)
        (Set.Icc (-K - 1) (K + 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun z _ => (hd_Gsub z).continuousAt.continuousWithinAt)
        (fun z _ => (hd_Gsub z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hd_Gsub z).deriv]
      have hz_abs : |z| ≤ K + 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hφ_z := hφ_lb z hz_abs
      have hd1_le : |Q₁.eval z * gaussianPDFReal 0 1 z| ≤ B_Q₁ := hB_Q₁ z
      have hd2_le : |(Polynomial.derivative p₂ - Polynomial.X * p₂).eval z *
          gaussianPDFReal 0 1 z| ≤ B_Q₂ := hB_Q₂ z
      have ht1 : -(B_Q₁ * s) ≤ s * (Q₁.eval z * gaussianPDFReal 0 1 z) := by
        have hm := mul_le_mul_of_nonneg_left ((abs_le.mp hd1_le).1) hs_pos.le
        linarith
      have ht2 : -(B_Q₂ * s) ≤ (n : ℝ)⁻¹ * ((Polynomial.derivative p₂ - Polynomial.X * p₂).eval z *
          gaussianPDFReal 0 1 z) := by
        have hm1 : |(n : ℝ)⁻¹ * ((Polynomial.derivative p₂ - Polynomial.X * p₂).eval z *
            gaussianPDFReal 0 1 z)| ≤ s * B_Q₂ := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          exact mul_le_mul hn_inv_le_s hd2_le (abs_nonneg _) hs_pos.le
        linarith [(abs_le.mp hm1).1]
      linarith
    intro u hu v hv
    rcases le_total v u with hvu | huv
    · have hm := hmono_G hv hu hvu
      dsimp only at hm
      rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      have hge : (c₀ / 2) * (u - v) ≤ G_hat n u - G_hat n v := by linarith
      exact hge.trans (le_abs_self _)
    · have hm := hmono_G hu hv huv
      dsimp only at hm
      rw [abs_sub_comm u v, abs_sub_comm (G_hat n u) (G_hat n v),
        abs_of_nonneg (sub_nonneg.mpr huv)]
      have hge : (c₀ / 2) * (v - u) ≤ G_hat n v - G_hat n u := by linarith
      exact hge.trans (le_abs_self _)
  -- Bound `|G_hat n (q_n n α) - α| ≤ η_edge * n⁻¹ + L_G * n⁻²` for all `α ∈ [ε, 1 - ε]`
  have hqn_approx : ∀ α ∈ Set.Icc ε (1 - ε),
      |G_hat n (q_n n α) - α| ≤ η_edge * (n : ℝ)⁻¹ + L_G * ((n : ℝ) ^ 2)⁻¹ := by
    intro α hα
    obtain ⟨hqn_lo_spec, hqn_hi_spec⟩ := hq_n n α hα
    set δ_n : ℝ := ((n : ℝ) ^ 2)⁻¹
    have hδ_pos : 0 < δ_n := by positivity
    have hlo : -(η_edge * (n : ℝ)⁻¹ + L_G * δ_n) ≤ G_hat n (q_n n α) - α := by
      -- `α ≤ G n (q_n n α) ≤ G_hat n (q_n n α) + η_edge * n⁻¹`
      have he := (abs_le.mp (hn_edge (q_n n α))).2
      linarith [mul_nonneg hL_G_nn hδ_pos.le]
    have hhi : G_hat n (q_n n α) - α ≤ η_edge * (n : ℝ)⁻¹ + L_G * δ_n := by
      -- Pick `y = q_n n α - δ_n < q_n n α`, so `G n y ≤ α`
      set y := q_n n α - δ_n
      have hy_lt : y < q_n n α := by dsimp [y]; linarith
      have hGy : G n y ≤ α := hqn_lo_spec y hy_lt
      have he := (abs_le.mp (hn_edge y)).1
      have hlip := hGhat_lip hn1 (q_n n α) y
      have hdiff_eq : |q_n n α - y| = δ_n := by
        dsimp [y]; rw [sub_sub_cancel, abs_of_pos hδ_pos]
      rw [hdiff_eq] at hlip
      linarith [(abs_le.mp hlip).2]
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- Combine via `hGhat_lower` for all `α ∈ [ε, 1 - ε]`
  set B_err_n : ℝ := (2 / c₀) *
    (η_edge * (n : ℝ)⁻¹ + L_G * ((n : ℝ) ^ 2)⁻¹ + C_star * s ^ 3)
  have hpt_α : ∀ α : Set.Icc ε (1 - ε), |q_n n α.1 - q_star n α.1| ≤ B_err_n := by
    intro α
    have hlow := hGhat_lower (q_n n α.1) (hqn_in_Icc α.1 α.2)
      (q_star n α.1) (hqstar_in_Icc α.1 α.2)
    have h1 := hqn_approx α.1 α.2
    have h2 := hqstar_approx hn1 α.1 α.2
    have htri : |G_hat n (q_n n α.1) - G_hat n (q_star n α.1)| ≤
        |G_hat n (q_n n α.1) - α.1| + |G_hat n (q_star n α.1) - α.1| := by
      have ht := abs_sub_le (G_hat n (q_n n α.1)) α.1 (G_hat n (q_star n α.1))
      linarith [abs_sub_comm α.1 (G_hat n (q_star n α.1))]
    have hcomb : (c₀ / 2) * |q_n n α.1 - q_star n α.1| ≤
        η_edge * (n : ℝ)⁻¹ + L_G * ((n : ℝ) ^ 2)⁻¹ + C_star * s ^ 3 := by
      dsimp [s] at h2 ⊢
      linarith
    have hc2_pos : 0 < c₀ / 2 := half_pos hc₀_pos
    have hdiv := (le_div_iff₀' hc2_pos).mpr hcomb
    refine hdiv.trans_eq ?_
    dsimp [B_err_n]
    field_simp [hc₀_pos.ne']
  have hbdd_α : BddAbove (Set.range fun α : Set.Icc ε (1 - ε) => |q_n n α.1 - q_star n α.1|) := by
    refine ⟨B_err_n, ?_⟩
    rintro _ ⟨α, rfl⟩
    exact hpt_α α
  have : Nonempty (Set.Icc ε (1 - ε)) := ⟨⟨ε, hmem_lo⟩⟩
  have hsup_nn : 0 ≤ ⨆ α : Set.Icc ε (1 - ε), |q_n n α.1 - q_star n α.1| :=
    (abs_nonneg _).trans (le_ciSup hbdd_α ⟨ε, hmem_lo⟩)
  have hsup_le : (⨆ α : Set.Icc ε (1 - ε), |q_n n α.1 - q_star n α.1|) ≤ B_err_n :=
    ciSup_le hpt_α
  dsimp only [q_star] at hsup_nn hsup_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hn_pos.le hsup_nn)]
  have hmul := mul_le_mul_of_nonneg_left hsup_le hn_pos.le
  have hns3 : (n : ℝ) * s ^ 3 = s := by
    dsimp [s]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    exact (Real.sq_sqrt hn_pos.le).symm
  have hrhs : (n : ℝ) * B_err_n =
      (2 / c₀) * η_edge + ((2 * L_G) / c₀) * (n : ℝ)⁻¹ + ((2 * C_star) / c₀) * s := by
    dsimp [B_err_n]
    calc (n : ℝ) * ((2 / c₀) * (η_edge * (n : ℝ)⁻¹ + L_G * ((n : ℝ) ^ 2)⁻¹ + C_star * s ^ 3))
        = (2 / c₀) * ((n : ℝ) * (η_edge * (n : ℝ)⁻¹) + (n : ℝ) * (L_G * ((n : ℝ) ^ 2)⁻¹) +
            C_star * ((n : ℝ) * s ^ 3)) := by ring
      _ = (2 / c₀) * (η_edge + L_G * (n : ℝ)⁻¹ + C_star * s) := by
            rw [hns3]
            field_simp [hn_pos.ne']
      _ = (2 / c₀) * η_edge + ((2 * L_G) / c₀) * (n : ℝ)⁻¹ + ((2 * C_star) / c₀) * s := by ring
  -- Bound each of the 3 pieces strictly/weakly so their sum is `< η_goal`
  have hp1_le : (2 / c₀) * η_edge ≤ η_goal / 4 := by
    have h1 : η_edge ≤ c₀ * η_goal / 8 := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / c₀)
    have heq : (2 / c₀) * (c₀ * η_goal / 8) = η_goal / 4 := by field_simp [hc₀_pos.ne']; ring
    linarith
  have hp2_lt : ((2 * L_G) / c₀) * (n : ℝ)⁻¹ < η_goal / 4 := by
    have hr4 : 8 * L_G / (c₀ * η_goal) < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hn_gt_R
    have h1 : 8 * L_G < (n : ℝ) * (c₀ * η_goal) :=
      (div_lt_iff₀ (mul_pos hc₀_pos hη_goal)).mp hr4
    rw [← div_eq_mul_inv, div_lt_iff₀ hn_pos]
    have h2 : (2 * L_G) / c₀ < (η_goal / 4) * (n : ℝ) := by
      rw [div_lt_iff₀ hc₀_pos]
      linarith
    linarith
  have hp3_le : ((2 * C_star) / c₀) * s ≤ η_goal / 4 := by
    have hr5 : ((8 * C_star) / (c₀ * η_goal)) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hn_gt_R
    have hsC : ((8 * C_star) / (c₀ * η_goal)) * s ≤ 1 := sq_lt_imp (by positivity) hr5
    have h := mul_le_mul_of_nonneg_left hsC (by positivity : 0 ≤ η_goal / 4)
    have heq : (η_goal / 4) * (((8 * C_star) / (c₀ * η_goal)) * s) = ((2 * C_star) / c₀) * s := by
      field_simp [hc₀_pos.ne', hη_goal.ne']; ring
    linarith
  linarith

/-- PSE Theorem 9.14.
`⨆`-form specialization of Theorem 9.14 for bounded functions `G` (in particular CDFs
`G n x = (P n).real {ω | T n ω ≤ x} ∈ [0, 1]`) with `q = normalQuantile`. -/
theorem theorem_9_14_iSup
    {G : ℕ → ℝ → ℝ} {p₁ p₂ : Polynomial ℝ} {ε C : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hG_bdd : ∀ n x, |G n x| ≤ C)
    (hEdge : Tendsto (fun n : ℕ => (n : ℝ) * ⨆ x : ℝ,
      |G n x - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
        (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|) atTop (𝓝 0))
    {q_n : ℕ → ℝ → ℝ}
    (hq_n : ∀ n : ℕ, ∀ α ∈ Set.Icc ε (1 - ε),
      (∀ y : ℝ, y < q_n n α → G n y ≤ α) ∧ α ≤ G n (q_n n α)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ⨆ α : Set.Icc ε (1 - ε),
      |q_n n α.1 - (normalQuantile α.1 - (Real.sqrt (n : ℝ))⁻¹ * p₁.eval (normalQuantile α.1) +
        (n : ℝ)⁻¹ * (-p₂.eval (normalQuantile α.1) +
          p₁.eval (normalQuantile α.1) * p₁.derivative.eval (normalQuantile α.1) -
          (1 / 2 : ℝ) * normalQuantile α.1 * (p₁.eval (normalQuantile α.1)) ^ 2))|)
      atTop (𝓝 0) :=
  theorem_9_14 hε0 hε1
    ((hasEdgeworth_iff_tendsto_iSup_of_bdd hG_bdd p₁ p₂).mpr hEdge)
    (fun α hα => cdf_normalQuantile (lt_of_lt_of_le hε0 hα.1) (by linarith [hα.2]))
    hq_n

end Hansen_PSE.Ch09

