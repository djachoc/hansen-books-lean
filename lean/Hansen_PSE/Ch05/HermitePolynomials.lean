import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
PSE Chapter 5, Part 4: Hermite Polynomials (Section 5.10).

Formalizes Definition (5.10 Hermite polynomials) (Rodrigues ratio `hermiteReal_eq_rodrigues` and
explicit polynomial expansion `hermiteReal_eq_explicit_sum`) and PSE Theorem 5.25 (`theorem_5_25`:
`L²(N(0, 1))` squared norm `j!`, orthogonality, vanishing lower moments, and weighted derivative
identity).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Polynomial
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch05

/-- PSE Theorem 5.25.
Probabilists' `j`-th Hermite polynomial `He_j(x)` evaluated at `x : ℝ`. -/
def hermiteReal (j : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite j)

private lemma hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have heq : gaussianPDFReal 0 1 =
      fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    ext y
    simp [gaussianPDFReal_def, neg_div]
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h2 := (h1.div_const 2).neg
    convert h2 using 1
    ring
  convert (hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
  ring

private lemma deriv_iterate_stdNormalPDF (j : ℕ) (x : ℝ) :
    deriv^[j] (gaussianPDFReal 0 1) x =
      (-1 : ℝ) ^ j * hermiteReal j x * gaussianPDFReal 0 1 x := by
  have heq : gaussianPDFReal 0 1 =
      fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    ext y
    simp [gaussianPDFReal_def, neg_div]
  have hlin : ∀ n : ℕ, deriv^[n] (gaussianPDFReal 0 1) =
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ * deriv^[n] (fun z => Real.exp (-(z ^ 2 / 2))) y := by
    intro n
    induction n with
    | zero => exact heq
    | succ n ih =>
      ext y
      rw [Function.iterate_succ_apply', ih, deriv_const_mul_field, Function.iterate_succ_apply']
  rw [hlin j]
  dsimp only
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian j x, hermiteReal]
  have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    simp [gaussianPDFReal_def, neg_div]
  rw [hpdf]
  ring

/-- PSE Theorem 5.25.
Rodrigues formula (Definition 5.10): `He_j(x) = (-1)^j φ^{(j)}(x) / φ(x)`. -/
theorem hermiteReal_eq_rodrigues (j : ℕ) (x : ℝ) :
    hermiteReal j x =
      (-1 : ℝ) ^ j * iteratedDeriv j (gaussianPDFReal 0 1) x / gaussianPDFReal 0 1 x := by
  rw [iteratedDeriv_eq_iterate, deriv_iterate_stdNormalPDF]
  have hpos : gaussianPDFReal 0 1 x ≠ 0 := by
    rw [gaussianPDFReal_def]
    positivity
  field_simp [hpos]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination hermiteReal j x * hsign.symm

private lemma doubleFactorial_odd_mul_pow_mul_factorial :
    ∀ m : ℕ, ((2 * m - 1)‼ : ℝ) * (2 : ℝ) ^ m * (m ! : ℝ) = ((2 * m)! : ℝ)
  | 0 => by simp
  | m + 1 => by
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have htwo : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hsub, Nat.doubleFactorial_add_one, htwo, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
    push_cast
    linear_combination (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1)) *
      doubleFactorial_odd_mul_pow_mul_factorial m

/-- PSE Theorem 5.25.
Explicit polynomial expansion of `He_j(x)` (Definition 5.10):
`He_j(x) = j! * ∑ m ∈ range (j / 2 + 1), (-1)^m / (m! * (j - 2*m)!) * (x^(j - 2*m) / 2^m)`. -/
theorem hermiteReal_eq_explicit_sum (j : ℕ) (x : ℝ) :
    hermiteReal j x =
      (j ! : ℝ) * ∑ m ∈ Finset.range (j / 2 + 1),
        (-1 : ℝ) ^ m / ((m ! : ℝ) * ((j - 2 * m)! : ℝ)) * (x ^ (j - 2 * m) / (2 : ℝ) ^ m) := by
  let Hj : Polynomial ℝ := (Polynomial.hermite j).map (Int.castRingHom ℝ)
  have heval : hermiteReal j x = ∑ k ∈ Finset.range (j + 1), Hj.coeff k * x ^ k := by
    have hdeg : Hj.natDegree = j := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_hermite]
    have h1 : hermiteReal j x = Hj.eval x := by
      simp [hermiteReal, Hj, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [h1, Polynomial.eval_eq_sum_range, hdeg]
  rw [heval, Finset.mul_sum]
  have hfilter : ∑ k ∈ Finset.range (j + 1), Hj.coeff k * x ^ k =
      ∑ k ∈ (Finset.range (j + 1)).filter (fun k => Even (j - k)), Hj.coeff k * x ^ k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
    rw [Finset.mem_filter] at hnot
    have hk_lt : k < j + 1 := Finset.mem_range.mp hk
    have hnev : ¬ Even (j - k) := fun he => hnot ⟨hk, he⟩
    have hodd : Odd (j + k) := by
      rw [← Nat.not_even_iff_odd]
      intro hev
      apply hnev
      rw [Nat.even_sub (by omega), ← Nat.even_add]
      exact hev
    have hc0 : (Polynomial.hermite j).coeff k = 0 := Polynomial.coeff_hermite_of_odd_add hodd
    simp [Hj, hc0]
  rw [hfilter]
  symm
  refine Finset.sum_bij'
    (fun m _ => j - 2 * m)
    (fun k _ => (j - k) / 2)
    (fun m hm => by
      rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨m, by omega⟩⟩)
    (fun k hk => by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      omega)
    (fun m hm => by rw [Finset.mem_range] at hm; omega)
    (fun k hk => by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨m, hm⟩ := hk.2
      omega)
    ?_
  intro m hm
  rw [Finset.mem_range] at hm
  set k := j - 2 * m
  have hjk : j = 2 * m + k := by omega
  have hcoeff : Hj.coeff k =
      ((-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) * (Nat.choose j k : ℝ)) := by
    simp only [Hj, Polynomial.coeff_map]
    conv_lhs => rw [hjk]
    rw [Polynomial.coeff_hermite_explicit m k]
    conv_rhs => rw [hjk]
    simp
  rw [hcoeff]
  have hchoose : (Nat.choose j k : ℝ) * ((k ! : ℝ) * ((2 * m)! : ℝ)) = (j ! : ℝ) := by
    have hsub_jk : j - k = 2 * m := by omega
    have hle_kj : k ≤ j := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial hle_kj
    rw [hsub_jk] at hnat
    exact_mod_cast (by linarith [hnat] : Nat.choose j k * (k ! * (2 * m)!) = j !)
  have hm_ne : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hk_ne : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hkey := doubleFactorial_odd_mul_pow_mul_factorial m
  rw [← hchoose, ← hkey]
  field_simp [hm_ne, hk_ne, hpow_ne]

/-- PSE Theorem 5.25.
Part 4: `d/dx (He_j(x) φ(x)) = -He_{j+1}(x) φ(x)` (`HasDerivAt` form). -/
theorem hasDerivAt_hermiteReal_mul_stdNormalPDF (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => hermiteReal j y * gaussianPDFReal 0 1 y)
      (-hermiteReal (j + 1) x * gaussianPDFReal 0 1 x) x := by
  induction j generalizing x with
  | zero =>
    have h0 : (fun y => hermiteReal 0 y * gaussianPDFReal 0 1 y) = gaussianPDFReal 0 1 := by
      ext y; simp [hermiteReal]
    have h1 : hermiteReal 1 x = x := by
      rw [hermiteReal, Polynomial.hermite_one, aeval_X]
    rw [h0, h1]
    exact hasDerivAt_stdNormalPDF x
  | succ j _ =>
    have hpoly : HasDerivAt (hermiteReal (j + 1))
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite (j + 1)))) x := by
      let P : Polynomial ℝ := (Polynomial.hermite (j + 1)).map (Int.castRingHom ℝ)
      have heval : hermiteReal (j + 1) = fun y => P.eval y := by
        ext y
        simp [hermiteReal, P, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hd : Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite (j + 1))) =
          (Polynomial.derivative P).eval x := by
        simp [P, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map]
      rw [heval, hd]
      exact P.hasDerivAt x
    have hmul := hpoly.mul (hasDerivAt_stdNormalPDF x)
    convert hmul using 1
    simp only [hermiteReal, Polynomial.hermite_succ, map_sub, map_mul, aeval_X]
    ring

/-- PSE Theorem 5.25.
Part 4 (`deriv` form): `deriv (fun x => He_j(x) * φ(x)) x = -He_{j+1}(x) * φ(x)`. -/
theorem theorem_5_25_part4 (j : ℕ) (x : ℝ) :
    deriv (fun y => hermiteReal j y * gaussianPDFReal 0 1 y) x =
      -hermiteReal (j + 1) x * gaussianPDFReal 0 1 x :=
  (hasDerivAt_hermiteReal_mul_stdNormalPDF j x).deriv

private lemma integrable_pow_stdNormal (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) (k : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal k
    have hnorm := hmem.integrable_norm_pow hk.ne'
    refine Integrable.mono' hnorm (by fun_prop) (ae_of_all _ fun x => ?_)
    simp

private lemma integrable_eval_poly_mul_stdNormalPDF (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x * gaussianPDFReal 0 1 x) volume := by
  have hg : Integrable (fun x : ℝ => P.eval x) (gaussianReal 0 1) := by
    rw [show (fun x : ℝ => P.eval x) = fun x => ∑ i ∈ P.support, P.coeff i * x ^ i from by
      ext x; exact P.eval_eq_sum]
    exact integrable_finsetSum _ fun i _ => (integrable_pow_stdNormal i).const_mul (P.coeff i)
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp [toReal_gaussianPDF, smul_eq_mul, mul_comm]

private lemma integral_poly_mul_hermiteReal_stdNormalPDF (j : ℕ) (P : Polynomial ℝ) :
    ∫ x : ℝ, P.eval x * (hermiteReal j x * gaussianPDFReal 0 1 x) =
      ∫ x : ℝ, (Polynomial.derivative^[j] P).eval x * gaussianPDFReal 0 1 x := by
  induction j generalizing P with
  | zero =>
    simp [hermiteReal]
  | succ j ih =>
    let u : ℝ → ℝ := fun x => P.eval x
    let u' : ℝ → ℝ := fun x => (Polynomial.derivative P).eval x
    let v : ℝ → ℝ := fun x => hermiteReal j x * gaussianPDFReal 0 1 x
    let v' : ℝ → ℝ := fun x => -hermiteReal (j + 1) x * gaussianPDFReal 0 1 x
    let Hj : Polynomial ℝ := (Polynomial.hermite j).map (Int.castRingHom ℝ)
    let Hj1 : Polynomial ℝ := (Polynomial.hermite (j + 1)).map (Int.castRingHom ℝ)
    have hHj : ∀ x, hermiteReal j x = Hj.eval x := fun x => by
      simp [hermiteReal, Hj, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hHj1 : ∀ x, hermiteReal (j + 1) x = Hj1.eval x := fun x => by
      simp [hermiteReal, Hj1, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have huv' : Integrable (u * v') volume := by
      refine (integrable_eval_poly_mul_stdNormalPDF (-(P * Hj1))).congr (ae_of_all _ fun x => ?_)
      simp [u, v', hHj1]; ring
    have hu'v : Integrable (u' * v) volume := by
      refine (integrable_eval_poly_mul_stdNormalPDF (Polynomial.derivative P * Hj)).congr
        (ae_of_all _ fun x => ?_)
      simp [u', v, hHj]; ring
    have huv : Integrable (u * v) volume := by
      refine (integrable_eval_poly_mul_stdNormalPDF (P * Hj)).congr (ae_of_all _ fun x => ?_)
      simp [u, v, hHj]; ring
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := u) (u' := u') (v := v) (v' := v')
      (fun x _ => P.hasDerivAt x)
      (fun x _ => hasDerivAt_hermiteReal_mul_stdNormalPDF j x)
      huv' hu'v huv
    have hL : ∫ x : ℝ, u x * v' x =
        -∫ x : ℝ, P.eval x * (hermiteReal (j + 1) x * gaussianPDFReal 0 1 x) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [u, v']
    have hR : -∫ x : ℝ, u' x * v x =
        -∫ x : ℝ, (Polynomial.derivative P).eval x * (hermiteReal j x * gaussianPDFReal 0 1 x) :=
      rfl
    rw [hL, hR, neg_inj] at hibp
    rw [hibp, ih (Polynomial.derivative P), Function.iterate_succ_apply]

/-- PSE Theorem 5.25.
Part 1: `∫ (He_j x)^2 φ(x) dx = j!`. -/
theorem theorem_5_25_part1 (j : ℕ) :
    ∫ x : ℝ, (hermiteReal j x) ^ 2 * gaussianPDFReal 0 1 x = (j ! : ℝ) := by
  let Hj : Polynomial ℝ := (Polynomial.hermite j).map (Int.castRingHom ℝ)
  have hHj_eval : ∀ x, hermiteReal j x = Hj.eval x := fun x => by
    simp [hermiteReal, Hj, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hrew : (fun x : ℝ => (hermiteReal j x) ^ 2 * gaussianPDFReal 0 1 x) =
      fun x => Hj.eval x * (hermiteReal j x * gaussianPDFReal 0 1 x) := by
    ext x; rw [hHj_eval]; ring
  rw [hrew, integral_poly_mul_hermiteReal_stdNormalPDF j Hj]
  have hdeg : Hj.natDegree = j := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_hermite]
  have hmonic : Hj.Monic := (Polynomial.hermite_monic j).map (Int.castRingHom ℝ)
  have hderiv_j : Polynomial.derivative^[j] Hj = Polynomial.C (j ! : ℝ) := by
    ext k
    rw [Polynomial.coeff_iterate_derivative]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, Nat.descFactorial_self]
    · have hgt : Hj.natDegree < k + j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, smul_zero,
        Polynomial.coeff_C_of_ne_zero hk.ne']
  rw [hderiv_j]
  simp only [Polynomial.eval_C, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 (by norm_num : (1 : ℝ≥0) ≠ 0), mul_one]

/-- PSE Theorem 5.25.
Part 2: for `m < j`, `∫ He_m(x) He_j(x) φ(x) dx = 0`. -/
theorem theorem_5_25_part2 {m j : ℕ} (hmj : m < j) :
    ∫ x : ℝ, hermiteReal m x * hermiteReal j x * gaussianPDFReal 0 1 x = 0 := by
  let Hm : Polynomial ℝ := (Polynomial.hermite m).map (Int.castRingHom ℝ)
  have hHm_eval : ∀ x, hermiteReal m x = Hm.eval x := fun x => by
    simp [hermiteReal, Hm, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hrew : (fun x : ℝ => hermiteReal m x * hermiteReal j x * gaussianPDFReal 0 1 x) =
      fun x => Hm.eval x * (hermiteReal j x * gaussianPDFReal 0 1 x) := by
    ext x; rw [hHm_eval]; ring
  rw [hrew, integral_poly_mul_hermiteReal_stdNormalPDF j Hm]
  have hdeg : Hm.natDegree < j := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_hermite]
    exact hmj
  rw [Polynomial.iterate_derivative_eq_zero hdeg]
  simp

/-- PSE Theorem 5.25.
Part 3: for `m < j`, `∫ x^m He_j(x) φ(x) dx = 0`. -/
theorem theorem_5_25_part3 {m j : ℕ} (hmj : m < j) :
    ∫ x : ℝ, x ^ m * hermiteReal j x * gaussianPDFReal 0 1 x = 0 := by
  have hrew : (fun x : ℝ => x ^ m * hermiteReal j x * gaussianPDFReal 0 1 x) =
      fun x => (Polynomial.X ^ m : Polynomial ℝ).eval x *
        (hermiteReal j x * gaussianPDFReal 0 1 x) := by
    ext x; simp [mul_assoc]
  rw [hrew, integral_poly_mul_hermiteReal_stdNormalPDF j (Polynomial.X ^ m)]
  have hdeg : (Polynomial.X ^ m : Polynomial ℝ).natDegree < j := by
    rw [Polynomial.natDegree_X_pow]
    exact hmj
  rw [Polynomial.iterate_derivative_eq_zero hdeg]
  simp

/-- PSE Theorem 5.25.
Properties of the Hermite polynomials under `gaussianReal 0 1` (and Lebesgue density `φ`):
1. `∫ (He_j x)^2 ∂N(0, 1) = j!`,
2. `m < j → ∫ He_m(x) * He_j(x) ∂N(0, 1) = 0`,
3. `m < j → ∫ x^m * He_j(x) ∂N(0, 1) = 0`,
4. `deriv (fun x => He_j(x) * φ(x)) x = -He_{j+1}(x) * φ(x)`. -/
theorem theorem_5_25 :
    (∀ j : ℕ, ∫ x : ℝ, (hermiteReal j x) ^ 2 ∂(gaussianReal 0 1) = (j ! : ℝ)) ∧
    (∀ m j : ℕ, m < j → ∫ x : ℝ, hermiteReal m x * hermiteReal j x ∂(gaussianReal 0 1) = 0) ∧
    (∀ m j : ℕ, m < j → ∫ x : ℝ, x ^ m * hermiteReal j x ∂(gaussianReal 0 1) = 0) ∧
    (∀ (j : ℕ) (x : ℝ),
      deriv (fun y => hermiteReal j y * gaussianPDFReal 0 1 y) x =
        -hermiteReal (j + 1) x * gaussianPDFReal 0 1 x) := by
  have hconv : ∀ f : ℝ → ℝ, ∫ x, f x ∂(gaussianReal 0 1) = ∫ x, f x * gaussianPDFReal 0 1 x := by
    intro f
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [smul_eq_mul, mul_comm]
  refine ⟨fun j => ?_, fun m j hmj => ?_, fun m j hmj => ?_, theorem_5_25_part4⟩
  · rw [hconv]; exact theorem_5_25_part1 j
  · rw [hconv]; exact theorem_5_25_part2 hmj
  · rw [hconv]; exact theorem_5_25_part3 hmj

end Hansen_PSE.Ch05
