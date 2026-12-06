import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Ch05.HermitePolynomials
import StatLean.NonparametricStatistics.KernelDensity.LawTransfer
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
PSE Chapter 17, Part 3: Normal Derivative Roughness, Normal Reference Rule, and Reference Pilot
Bandwidths (Sections 17.9-17.10).

Formalizes:
(1) `densityDerivRoughness`, `derivRoughnessEst`, `pilotBandwidth`,
(2) `result_17_10_roughness_derivative_expectation`,
(3) `theorem_17_5` and `densityDerivRoughness_gaussianPDFReal`,
(4) `result_17_9_normal_reference_bandwidth`,
(5) `result_17_10_normal_reference_pilot_bandwidths`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Polynomial
open StatLean.NonparametricStatistics Hansen_PSE.Ch05
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch17

/-- PSE Result (17.10 roughness as a derivative expectation).
Integrated squared `m`-th derivative `S_m(f) = ∫ (f^{(m)}(x))^2 dx` of a density `f`. -/
def densityDerivRoughness (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ x, (iteratedDeriv m f x) ^ 2

/-- PSE Result (17.10 MSE-optimal pilot bandwidth).
Gaussian-kernel estimator `Ŝ_m(b) = ((-1)^m / (n^2 * b^(2m+1))) * ∑_i ∑_j φ^{(2m)}((X_i - X_j) / b)`
of `S_m(f)` from PSE Section 17.10. -/
def derivRoughnessEst {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (m : ℕ) (b : ℝ) (ω : Ω) : ℝ :=
  (-1 : ℝ) ^ m / ((n : ℝ) ^ 2 * b ^ (2 * m + 1)) *
    ∑ i : Fin n, ∑ j : Fin n, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b)

/-- PSE Result (17.10 MSE-optimal pilot bandwidth).
Jones-Sheather (1991) pilot bandwidth `b_m = (√(2/π) * (2m-1)!! / S_{m+1})^(1/(3+2m)) * n^(-1/(3+2m))`
(PSE equation (17.19)). -/
def pilotBandwidth (m n : ℕ) (S_next : ℝ) : ℝ :=
  (Real.sqrt (2 / Real.pi) * ((2 * m - 1)‼ : ℝ) / S_next) ^ (1 / (3 + 2 * (m : ℝ))) *
    (n : ℝ) ^ (-(1 / (3 + 2 * (m : ℝ))))

/-! ### Section 17.10 Part 1: Roughness as a Derivative Expectation -/

private lemma ibp_iteratedDeriv {f : ℝ → ℝ} {N a b : ℕ}
    (hf : ContDiff ℝ (N : ℕ) f) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N)
    (h_ab1 : Integrable (fun x => iteratedDeriv a f x * iteratedDeriv (b + 1) f x))
    (h_a1b : Integrable (fun x => iteratedDeriv (a + 1) f x * iteratedDeriv b f x))
    (h_ab : Integrable (fun x => iteratedDeriv a f x * iteratedDeriv b f x)) :
    ∫ x, iteratedDeriv a f x * iteratedDeriv (b + 1) f x =
      -∫ x, iteratedDeriv (a + 1) f x * iteratedDeriv b f x :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv a (by exact_mod_cast ha)) x).hasDerivAt)
    (fun x _ => by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv b (by exact_mod_cast hb)) x).hasDerivAt)
    h_ab1 h_a1b h_ab

/-- PSE Result (17.10 roughness as a derivative expectation).
Under `ContDiff ℝ (2m) f` and integrability of `f^{(j)} * f^{(k)}` for `j + k ∈ {2m - 1, 2m}`,
`S_m(f) = ∫ (f^{(m)})^2 = (-1)^m ∫ f^{(2m)} * f = (-1)^m 𝔼[f^{(2m)}(X)]`. -/
theorem result_17_10_roughness_derivative_expectation {f : ℝ → ℝ} (m : ℕ)
    (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hint : ∀ j k : ℕ, j + k = 2 * m - 1 ∨ j + k = 2 * m →
      Integrable (fun x => iteratedDeriv j f x * iteratedDeriv k f x)) :
    ∫ x, (iteratedDeriv m f x) ^ 2 = (-1 : ℝ) ^ m * ∫ x, iteratedDeriv (2 * m) f x * f x ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ),
        (∀ x, 0 ≤ f x) → HasLaw X (densityMeasure f) P →
          ∫ x, (iteratedDeriv m f x) ^ 2 =
            (-1 : ℝ) ^ m * ∫ ω, iteratedDeriv (2 * m) f (X ω) ∂P) := by
  have hpart1 : ∫ x, (iteratedDeriv m f x) ^ 2 =
      (-1 : ℝ) ^ m * ∫ x, iteratedDeriv (2 * m) f x * f x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [sq]
    · have hstep : ∀ k : ℕ, k ≤ m →
          ∫ x, (iteratedDeriv m f x) ^ 2 =
            (-1 : ℝ) ^ k * ∫ x, iteratedDeriv (m + k) f x * iteratedDeriv (m - k) f x := by
        intro k
        induction k with
        | zero =>
          intro _
          simp [sq]
        | succ k ih =>
          intro hk1
          rw [ih (Nat.le_of_succ_le hk1)]
          set a := m + k
          set b := m - 1 - k
          have hb1 : b + 1 = m - k := by omega
          have ha1 : a + 1 = m + (k + 1) := by omega
          have hb_eq : b = m - (k + 1) := by omega
          have hibp := ibp_iteratedDeriv hf (a := a) (b := b) (by omega) (by omega)
            (hb1 ▸ hint a (m - k) (Or.inr (by omega)))
            (hint (a + 1) b (Or.inr (by omega)))
            (hint a b (Or.inl (by omega)))
          rw [← hb1, hibp, ha1, hb_eq, pow_succ]
          ring
      have hm_eq := hstep m le_rfl
      have h2m : m + m = 2 * m := by omega
      rw [hm_eq, h2m, Nat.sub_self, iteratedDeriv_zero]
  refine ⟨hpart1, fun {Ω} _ P X hf0 hX => ?_⟩
  rw [hpart1]
  congr 1
  have hf_meas : Measurable f := hf.continuous.measurable
  have hf2m_meas : Measurable (iteratedDeriv (2 * m) f) :=
    (hf.continuous_iteratedDeriv (2 * m) (by exact_mod_cast le_rfl)).measurable
  exact (integral_comp_law_densityMeasure hX hf_meas hf0 hf2m_meas
    (hint (2 * m) 0 (Or.inr (by omega)))).symm

/-- PSE Result (17.10 roughness as a derivative expectation).
Case `m = 0` for an arbitrary measurable density `f ∈ L²(ℝ)` (no continuity needed, e.g. the
uniform density): `S_0(f) = ∫ f^2 = ∫ f * f = 𝔼[f(X)]`. -/
theorem result_17_10_roughness_derivative_expectation_zero {f : ℝ → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 volume) :
    ∫ x, (iteratedDeriv 0 f x) ^ 2 = (-1 : ℝ) ^ 0 * ∫ x, iteratedDeriv (2 * 0) f x * f x ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ),
        (∀ x, 0 ≤ f x) → HasLaw X (densityMeasure f) P →
          ∫ x, (iteratedDeriv 0 f x) ^ 2 =
            (-1 : ℝ) ^ 0 * ∫ ω, iteratedDeriv (2 * 0) f (X ω) ∂P) := by
  have hsq : Integrable (fun x => f x * f x) :=
    hf2.integrable_sq.congr (ae_of_all _ fun x => by simp [sq])
  refine ⟨by simp [sq], fun {Ω} _ P X hf0 hX => ?_⟩
  simp only [pow_zero, one_mul, mul_zero, iteratedDeriv_zero]
  rw [integral_comp_law_densityMeasure hX hf hf0 hf hsq]
  simp [sq]

/-! ### Section 17.9: Normal Derivative Roughness (Theorem 17.5) and Reference Bandwidth -/

/-- PSE Theorem 17.5.
Odd double-factorial identity `(2m - 1)!! * 2^m * m! = (2m)!`. -/
theorem doubleFactorial_odd_mul_pow_mul_factorial :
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

/-- PSE Theorem 17.5.
Smoothness `ContDiff ℝ ⊤` of the standard normal density `gaussianPDFReal 0 1`. -/
theorem contDiff_stdNormalPDF : ContDiff ℝ ⊤ (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    ext x; simp [gaussianPDFReal_def, neg_div]
  rw [heq]
  fun_prop

/-- PSE Theorem 17.5.
Integrability of `x ↦ x^k * gaussianPDFReal 0 1 x` on `ℝ` for every `k : ℕ`. -/
theorem integrable_pow_mul_stdNormalPDF (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * gaussianPDFReal 0 1 x) volume := by
  have hg : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hmem : MemLp (id : ℝ → ℝ) (k : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal k
      have hnorm := hmem.integrable_norm_pow hk.ne'
      refine Integrable.mono' hnorm (by fun_prop) (ae_of_all _ fun x => ?_)
      simp
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp [toReal_gaussianPDF, smul_eq_mul, mul_comm]

/-- PSE Theorem 17.5.
Integrability of `x ↦ P.eval x * gaussianPDFReal 0 1 x` for any polynomial `P : Polynomial ℝ`. -/
theorem integrable_poly_mul_stdNormalPDF (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x * gaussianPDFReal 0 1 x) volume := by
  rw [show (fun x : ℝ => P.eval x * gaussianPDFReal 0 1 x) =
      fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (x ^ i * gaussianPDFReal 0 1 x) from by
    ext x
    rw [P.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_mul_stdNormalPDF i).const_mul (P.coeff i)

private lemma integrable_poly_mul_stdNormalPDF_scale (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => P.eval x * gaussianPDFReal 0 1 (c * x)) volume := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C c⁻¹ * Polynomial.X)
  have hQ_int := (integrable_comp_mul_left_iff
    (fun u => Q.eval u * gaussianPDFReal 0 1 u) hc.ne').mpr (integrable_poly_mul_stdNormalPDF Q)
  refine hQ_int.congr (ae_of_all _ fun x => ?_)
  dsimp [Q]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    inv_mul_cancel_left₀ hc.ne']

private lemma stdNormalPDF_sq (x : ℝ) :
    (gaussianPDFReal 0 1 x) ^ 2 =
      (Real.sqrt (2 * Real.pi))⁻¹ * gaussianPDFReal 0 1 (Real.sqrt 2 * x) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_pow, ← Real.exp_nat_mul]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hexp : ((2 : ℕ) : ℝ) * (-x ^ 2 / 2) = -(Real.sqrt 2 * x) ^ 2 / 2 := by
    rw [mul_pow, hs2]; norm_num; ring
  rw [hexp]
  ring

/-- PSE Theorem 17.5.
Rodrigues formula rearranged for derivatives of `gaussianPDFReal 0 1`:
`φ^{(j)}(x) = (-1)^j * He_j(x) * φ(x)`. -/
theorem iteratedDeriv_stdNormalPDF_eq_hermite (j : ℕ) (x : ℝ) :
    iteratedDeriv j (gaussianPDFReal 0 1) x =
      (-1 : ℝ) ^ j * hermiteReal j x * gaussianPDFReal 0 1 x := by
  have hrod := hermiteReal_eq_rodrigues j x
  have hpos : gaussianPDFReal 0 1 x ≠ 0 := by rw [gaussianPDFReal_def]; positivity
  have hmul : hermiteReal j x * gaussianPDFReal 0 1 x =
      (-1 : ℝ) ^ j * iteratedDeriv j (gaussianPDFReal 0 1) x := by
    rw [hrod, div_mul_cancel₀ _ hpos]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-1 : ℝ) ^ j * hmul.symm +
    iteratedDeriv j (gaussianPDFReal 0 1) x * hsign.symm

/-- PSE Theorem 17.5.
For every integer `m ≥ 0`, the integrated squared `m`-th derivative of `φ = gaussianPDFReal 0 1`
equals `(2m - 1)!! / (2^(m + 1) * √π)` (PSE equation (17.18)). -/
theorem theorem_17_5 (m : ℕ) :
    ∫ x : ℝ, (iteratedDeriv m (gaussianPDFReal 0 1) x) ^ 2 =
      ((2 * m - 1)‼ : ℝ) / ((2 : ℝ) ^ (m + 1) * Real.sqrt Real.pi) := by
  let phi0 := gaussianPDFReal 0 1
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hint_jk : ∀ j k : ℕ, j + k = 2 * m - 1 ∨ j + k = 2 * m →
      Integrable (fun x => iteratedDeriv j phi0 x * iteratedDeriv k phi0 x) := by
    intro j k _
    let Hj : Polynomial ℝ := (Polynomial.hermite j).map (Int.castRingHom ℝ)
    let Hk : Polynomial ℝ := (Polynomial.hermite k).map (Int.castRingHom ℝ)
    have hbase := (integrable_poly_mul_stdNormalPDF_scale (Hj * Hk) hs2_pos).const_mul
      ((-1 : ℝ) ^ (j + k) * (Real.sqrt (2 * Real.pi))⁻¹)
    refine hbase.congr (ae_of_all _ fun x => ?_)
    dsimp [phi0]
    rw [iteratedDeriv_stdNormalPDF_eq_hermite j x, iteratedDeriv_stdNormalPDF_eq_hermite k x]
    have hHj : hermiteReal j x = Hj.eval x := by
      simp [hermiteReal, Hj, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hHk : hermiteReal k x = Hk.eval x := by
      simp [hermiteReal, Hk, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [hHj, hHk, Polynomial.eval_mul, pow_add]
    have hsq := stdNormalPDF_sq x
    linear_combination (-1 : ℝ) ^ j * (-1 : ℝ) ^ k * Hj.eval x * Hk.eval x * hsq.symm
  have hibp := (result_17_10_roughness_derivative_expectation.{0} m
    (contDiff_stdNormalPDF.of_le le_top) hint_jk).1
  rw [hibp]
  have hstep1 : ∫ x, iteratedDeriv (2 * m) phi0 x * phi0 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, hermiteReal (2 * m) x * phi0 (Real.sqrt 2 * x) := by
    have hcongr : (fun x => iteratedDeriv (2 * m) phi0 x * phi0 x) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (hermiteReal (2 * m) x * phi0 (Real.sqrt 2 * x)) := by
      ext x
      dsimp [phi0]
      rw [iteratedDeriv_stdNormalPDF_eq_hermite (2 * m) x]
      have hsign : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [hsign, one_mul]
      linear_combination hermiteReal (2 * m) x * stdNormalPDF_sq x
    rw [hcongr, integral_const_mul]
  have hstep2 : ∫ x, hermiteReal (2 * m) x * phi0 (Real.sqrt 2 * x) =
      (Real.sqrt 2)⁻¹ * ∫ u, hermiteReal (2 * m) (u / Real.sqrt 2) * phi0 u := by
    have hcomp := Measure.integral_comp_mul_left
      (fun u => hermiteReal (2 * m) (u / Real.sqrt 2) * phi0 u) (Real.sqrt 2)
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs2_pos)] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [mul_div_cancel_left₀ x hs2_pos.ne']
  rw [hstep1, hstep2]
  have heven_moment : ∀ k : ℕ, ∫ u, u ^ (2 * k) * phi0 u = ((2 * k - 1)‼ : ℝ) := by
    intro k
    have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
    have hm := Hansen_PSE.Ch05.theorem_5_6 k
    rw [integral_gaussianReal_eq_integral_smul hv1] at hm
    rw [← hm]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp [phi0]; ring
  have hexpand : (fun u => hermiteReal (2 * m) (u / Real.sqrt 2) * phi0 u) =
      fun u => ∑ j ∈ Finset.range (m + 1),
        (((2 * m)! : ℝ) * (-1 : ℝ) ^ j / ((j ! : ℝ) * ((2 * (m - j))! : ℝ) * (2 : ℝ) ^ m)) *
          (u ^ (2 * (m - j)) * phi0 u) := by
    ext u
    have hdiv2 : 2 * m / 2 = m := by omega
    rw [hermiteReal_eq_explicit_sum (2 * m) (u / Real.sqrt 2), hdiv2, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
    rw [hsub, div_pow]
    have hs2_pow : (Real.sqrt 2) ^ (2 * (m - j)) = (2 : ℝ) ^ (m - j) := by
      rw [pow_mul, Real.sq_sqrt zero_le_two]
    have hp_combine : (2 : ℝ) ^ (m - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    rw [hs2_pow, div_div, hp_combine]
    ring
  rw [hexpand, integral_finsetSum _ fun j _ =>
    (integrable_pow_mul_stdNormalPDF (2 * (m - j))).const_mul _]
  have hsum_int : ∑ x ∈ Finset.range (m + 1),
      ∫ u, (((2 * m)! : ℝ) * (-1 : ℝ) ^ x / ((x ! : ℝ) * ((2 * (m - x))! : ℝ) * (2 : ℝ) ^ m)) *
        (u ^ (2 * (m - x)) * phi0 u) =
      ∑ j ∈ Finset.range (m + 1),
        (((2 * m)! : ℝ) * (-1 : ℝ) ^ j / ((j ! : ℝ) * ((2 * (m - j))! : ℝ) * (2 : ℝ) ^ m)) *
          ((2 * (m - j) - 1)‼ : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, heven_moment]
  rw [hsum_int]
  have hsum_eval : ∑ j ∈ Finset.range (m + 1),
      (((2 * m)! : ℝ) * (-1 : ℝ) ^ j / ((j ! : ℝ) * ((2 * (m - j))! : ℝ) * (2 : ℝ) ^ m)) *
        ((2 * (m - j) - 1)‼ : ℝ) =
      (((2 * m - 1)‼ : ℝ) / (2 : ℝ) ^ m) * (-1 : ℝ) ^ m := by
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (((2 * m)! : ℝ) * (-1 : ℝ) ^ j / ((j ! : ℝ) * ((2 * (m - j))! : ℝ) * (2 : ℝ) ^ m)) *
          ((2 * (m - j) - 1)‼ : ℝ) =
        (((2 * m - 1)‼ : ℝ) / (2 : ℝ) ^ m) *
          ((-2 : ℝ) ^ j * (1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) := by
      intro j hj
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set k := m - j
      have hmk : m = j + k := (Nat.add_sub_of_le hj_le).symm
      have hdf_m := doubleFactorial_odd_mul_pow_mul_factorial m
      have hdf_k := doubleFactorial_odd_mul_pow_mul_factorial k
      have hchoose : (Nat.choose m j : ℝ) * ((j ! : ℝ) * (k ! : ℝ)) = (m ! : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hj_le
        exact_mod_cast (by linarith [hnat] : Nat.choose m j * (j ! * k !) = m !)
      have hj_ne : (j ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hk_ne : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hk2_ne : ((2 * k)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
      have hp2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hp2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hpow2 : (2 : ℝ) ^ m = (2 : ℝ) ^ j * (2 : ℝ) ^ k := by rw [hmk, pow_add]
      have hm2j : (-2 : ℝ) ^ j = (-1 : ℝ) ^ j * (2 : ℝ) ^ j := by
        rw [← mul_pow]; congr 1; ring
      rw [one_pow, hm2j, ← hdf_m, ← hdf_k]
      field_simp [hj_ne, hk_ne, hp2m_ne, hp2k_ne]
      rw [hpow2, ← hchoose]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (-2 : ℝ) 1 m]
    norm_num
  rw [hsum_eval, Real.sqrt_mul zero_le_two Real.pi, mul_inv, pow_succ]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hs2_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  calc (-1 : ℝ) ^ m * (((Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
        ((Real.sqrt 2)⁻¹ * (((2 * m - 1)‼ : ℝ) / (2 : ℝ) ^ m * (-1 : ℝ) ^ m)))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
          (Real.sqrt Real.pi)⁻¹ * (((2 * m - 1)‼ : ℝ) / (2 : ℝ) ^ m) := by ring
    _ = ((2 * m - 1)‼ : ℝ) / ((2 : ℝ) ^ m * 2 * Real.sqrt Real.pi) := by
        rw [hsign, hs2_inv]
        ring

/-- PSE Theorem 17.5.
Location-scale identity for normal derivative roughness: for `f = gaussianPDFReal μ (σ^2).toNNReal`
with `0 < σ` and any `k : ℕ`, `S_k(f) = σ^(-(2k+1)) * ((2k-1)!! / (2^(k+1) * √π))`. -/
theorem densityDerivRoughness_gaussianPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    densityDerivRoughness (gaussianPDFReal μ (σ ^ 2).toNNReal) k =
      (σ ^ (2 * k + 1))⁻¹ * (((2 * k - 1)‼ : ℝ) / ((2 : ℝ) ^ (k + 1) * Real.sqrt Real.pi)) := by
  let phi0 := gaussianPDFReal 0 1
  have hpdf_eq : gaussianPDFReal μ (σ ^ 2).toNNReal =
      fun x => σ⁻¹ * phi0 ((x - μ) / σ) := by
    ext x
    dsimp only [phi0]
    rw [gaussianPDFReal_def, gaussianPDFReal_def, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (by positivity) (σ ^ 2), Real.sqrt_sq hσ.le]
    have hexp : -(x - μ) ^ 2 / (2 * σ ^ 2) = -((x - μ) / σ) ^ 2 / 2 := by
      field_simp [hσ.ne']
    rw [hsqrt, hexp, mul_inv]
    ring
  have hiter_aff : ∀ j : ℕ,
      iteratedDeriv j (fun x => phi0 ((x - μ) / σ)) =
        fun x => (σ⁻¹) ^ j * iteratedDeriv j phi0 ((x - μ) / σ) := by
    intro j
    induction j with
    | zero => ext x; simp
    | succ j ih =>
      ext x
      rw [iteratedDeriv_succ, ih]
      have hd_inner : HasDerivAt (fun y => (y - μ) / σ) σ⁻¹ x := by
        have hd_sub : HasDerivAt (fun y => y - μ) 1 x := by
          simpa using (hasDerivAt_id x).sub_const μ
        simpa [one_div] using hd_sub.div_const σ
      have hd_outer : HasDerivAt (iteratedDeriv j phi0)
          (iteratedDeriv (j + 1) phi0 ((x - μ) / σ)) ((x - μ) / σ) := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_stdNormalPDF.differentiable_iteratedDeriv j
          (by simp)) _).hasDerivAt
      have hd_comp : HasDerivAt
          (fun y => (σ⁻¹) ^ j * iteratedDeriv j phi0 ((y - μ) / σ))
          ((σ⁻¹) ^ j * (iteratedDeriv (j + 1) phi0 ((x - μ) / σ) * σ⁻¹)) x :=
        (hd_outer.comp x hd_inner).const_mul ((σ⁻¹) ^ j)
      rw [hd_comp.deriv]
      ring
  have hiter_f : iteratedDeriv k (gaussianPDFReal μ (σ ^ 2).toNNReal) =
      fun x => (σ⁻¹) ^ (k + 1) * iteratedDeriv k phi0 ((x - μ) / σ) := by
    have hlin : ∀ j : ℕ, iteratedDeriv j (fun x => σ⁻¹ * phi0 ((x - μ) / σ)) =
        fun x => σ⁻¹ * iteratedDeriv j (fun y => phi0 ((y - μ) / σ)) x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        ext x
        rw [iteratedDeriv_succ, ih, deriv_const_mul_field, ← iteratedDeriv_succ]
    rw [hpdf_eq, hlin k, hiter_aff k]
    ext x; ring
  unfold densityDerivRoughness
  rw [hiter_f]
  have hsq_rew : (fun x => ((σ⁻¹) ^ (k + 1) * iteratedDeriv k phi0 ((x - μ) / σ)) ^ 2) =
      fun x => (σ⁻¹) ^ (2 * k + 2) * (iteratedDeriv k phi0 ((x - μ) / σ)) ^ 2 := by
    ext x; ring
  have hshift : ∫ x, (iteratedDeriv k phi0 ((x - μ) / σ)) ^ 2 =
      σ * ∫ z, (iteratedDeriv k phi0 z) ^ 2 := by
    have htr := integral_sub_right_eq_self (μ := volume)
      (fun y => (iteratedDeriv k phi0 (y / σ)) ^ 2) μ
    rw [htr, Measure.integral_comp_div (fun z => (iteratedDeriv k phi0 z) ^ 2) σ,
      smul_eq_mul, abs_of_pos hσ]
  rw [hsq_rew, integral_const_mul, hshift, theorem_17_5 k]
  have hpow_σ : (σ⁻¹) ^ (2 * k + 2) * σ = (σ ^ (2 * k + 1))⁻¹ := by
    rw [inv_pow, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    field_simp [hσ.ne']
  calc (σ⁻¹) ^ (2 * k + 2) * (σ * (((2 * k - 1)‼ : ℝ) / ((2 : ℝ) ^ (k + 1) * Real.sqrt Real.pi)))
      = ((σ⁻¹) ^ (2 * k + 2) * σ) *
          (((2 * k - 1)‼ : ℝ) / ((2 : ℝ) ^ (k + 1) * Real.sqrt Real.pi)) := by ring
    _ = (σ ^ (2 * k + 1))⁻¹ *
          (((2 * k - 1)‼ : ℝ) / ((2 : ℝ) ^ (k + 1) * Real.sqrt Real.pi)) := by rw [hpow_σ]

/-- PSE Result (17.9 normal reference bandwidth).
For `f = gaussianPDFReal μ (σ^2).toNNReal` (`σ > 0`), `R(f'') = (3 / (8√π)) * σ^(-5)`, the
AIMSE-optimal normal-reference bandwidth is `h₀ = σ * (8√π R_K / 3)^(1/5) * n^(-1/5)`, and for the
Gaussian kernel `K = φ` its constant is `C_φ = (4 / 3)^(1/5)`. -/
theorem result_17_9_normal_reference_bandwidth (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {R_K : ℝ} (hRK : 0 ≤ R_K) (n : ℕ) :
    let Rf2 := densityDerivRoughness (gaussianPDFReal μ (σ ^ 2).toNNReal) 2
    Rf2 = (3 / (8 * Real.sqrt Real.pi)) * (σ ^ 5)⁻¹ ∧
      (R_K / Rf2) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) =
        σ * (8 * Real.sqrt Real.pi * R_K / 3) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) ∧
      (8 * Real.sqrt Real.pi * (∫ u, (gaussianPDFReal 0 1 u) ^ 2) / 3) ^ (1 / 5 : ℝ) =
        (4 / 3 : ℝ) ^ (1 / 5 : ℝ) := by
  dsimp only
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hRf2 : densityDerivRoughness (gaussianPDFReal μ (σ ^ 2).toNNReal) 2 =
      (3 / (8 * Real.sqrt Real.pi)) * (σ ^ 5)⁻¹ := by
    rw [densityDerivRoughness_gaussianPDFReal μ hσ 2]
    have hdf3 : ((2 * 2 - 1)‼ : ℕ) = 3 := by decide
    rw [hdf3]
    norm_num
    ring
  refine ⟨hRf2, ?_, ?_⟩
  · rw [hRf2]
    have hquot : R_K / ((3 / (8 * Real.sqrt Real.pi)) * (σ ^ 5)⁻¹) =
        σ ^ 5 * (8 * Real.sqrt Real.pi * R_K / 3) := by
      field_simp [hσ.ne', hspi_pos.ne']
    rw [hquot, Real.mul_rpow (pow_nonneg hσ.le 5) (by positivity),
      ← Real.rpow_natCast σ 5, ← Real.rpow_mul hσ.le]
    norm_num
  · have hRphi : ∫ u, (gaussianPDFReal 0 1 u) ^ 2 = 1 / (2 * Real.sqrt Real.pi) := by
      simpa using theorem_17_5 0
    rw [hRphi]
    congr 1
    field_simp [hspi_pos.ne']
    ring

/-- PSE Result (17.10 normal-reference pilot bandwidths).
Under normal reference `f = gaussianPDFReal μ (σ^2).toNNReal` (`σ > 0`), the pilot bandwidth
`pilotBandwidth m n (S_{m+1}(f))` equals `σ * (2^(m + 5/2) / (2m + 1))^(1/(3+2m)) * n^(-1/(3+2m))`,
with multiplicative constants `(16√2 / 5)^(1/7)` at `m = 2` and `(32√2 / 7)^(1/9)` at `m = 3`. -/
theorem result_17_10_normal_reference_pilot_bandwidths (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (m n : ℕ) :
    let S_next := densityDerivRoughness (gaussianPDFReal μ (σ ^ 2).toNNReal) (m + 1)
    pilotBandwidth m n S_next =
      σ * ((2 : ℝ) ^ ((m : ℝ) + 5 / 2) / (2 * (m : ℝ) + 1)) ^ (1 / (3 + 2 * (m : ℝ))) *
        (n : ℝ) ^ (-(1 / (3 + 2 * (m : ℝ)))) ∧
    ((2 : ℝ) ^ ((2 : ℝ) + 5 / 2) / (2 * (2 : ℝ) + 1)) ^ (1 / (3 + 2 * (2 : ℝ))) =
      (16 * Real.sqrt 2 / 5) ^ (1 / 7 : ℝ) ∧
    ((2 : ℝ) ^ ((3 : ℝ) + 5 / 2) / (2 * (3 : ℝ) + 1)) ^ (1 / (3 + 2 * (3 : ℝ))) =
      (32 * Real.sqrt 2 / 7) ^ (1 / 9 : ℝ) := by
  dsimp only
  have hS : densityDerivRoughness (gaussianPDFReal μ (σ ^ 2).toNNReal) (m + 1) =
      (σ ^ (2 * m + 3))⁻¹ *
        (((2 * m + 1)‼ : ℝ) / ((2 : ℝ) ^ (m + 2) * Real.sqrt Real.pi)) := by
    have h1 := densityDerivRoughness_gaussianPDFReal μ hσ (m + 1)
    have hk1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hk2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hk3 : (m + 1) + 1 = m + 2 := by omega
    rwa [hk1, hk2, hk3] at h1
  have hdf_rec : ((2 * m + 1)‼ : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m - 1)‼ : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hsub : 2 * m + 1 = (2 * m - 1) + 2 := by omega
      rw [hsub, Nat.doubleFactorial_add_two]
      have h1 : (2 * m - 1) + 2 = 2 * m + 1 := by omega
      rw [h1]
      push_cast; ring
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hdf_pos : (0 : ℝ) < ((2 * m - 1)‼ : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * m - 1)
  have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hexp_pos : 0 < 3 + 2 * (m : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold pilotBandwidth
    rw [hS, hdf_rec]
    have hpow2_eq : Real.sqrt 2 * (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ ((m : ℝ) + 5 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast 2 (m + 2), ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hquot : Real.sqrt (2 / Real.pi) * ((2 * m - 1)‼ : ℝ) /
        ((σ ^ (2 * m + 3))⁻¹ *
          ((2 * (m : ℝ) + 1) * ((2 * m - 1)‼ : ℝ) / ((2 : ℝ) ^ (m + 2) * Real.sqrt Real.pi))) =
        σ ^ (2 * m + 3) * ((2 : ℝ) ^ ((m : ℝ) + 5 / 2) / (2 * (m : ℝ) + 1)) := by
      rw [Real.sqrt_div zero_le_two, ← hpow2_eq]
      field_simp [hσ.ne', hspi_pos.ne', hdf_pos.ne', hm1_pos.ne']
    rw [hquot, Real.mul_rpow (pow_nonneg hσ.le _) (by positivity),
      ← Real.rpow_natCast σ (2 * m + 3),
      show ((2 * m + 3 : ℕ) : ℝ) = 3 + 2 * (m : ℝ) by push_cast; ring,
      ← Real.rpow_mul hσ.le, mul_one_div_cancel hexp_pos.ne', Real.rpow_one]
  · have h2_eq : (2 : ℝ) ^ ((2 : ℝ) + 5 / 2) = 16 * Real.sqrt 2 := by
      rw [show (2 : ℝ) + 5 / 2 = (4 : ℝ) + 1 / 2 by norm_num,
        Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
      norm_num
    rw [h2_eq]
    norm_num
  · have h3_eq : (2 : ℝ) ^ ((3 : ℝ) + 5 / 2) = 32 * Real.sqrt 2 := by
      rw [show (3 : ℝ) + 5 / 2 = (5 : ℝ) + 1 / 2 by norm_num,
        Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
      norm_num
    rw [h3_eq]
    norm_num

end Hansen_PSE.Ch17
