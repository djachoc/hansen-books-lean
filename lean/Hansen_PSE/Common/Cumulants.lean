import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
Shared Piece: Cumulants of Real Random Variables.

Defines `Hansen_PSE.Common.cumulant X μ r := iteratedDeriv r (cgf X μ) 0` along with shift
invariance (`r ≥ 2`), scaling (`c ^ r`), additivity under independence, the Leibniz
moment-cumulant recursion at `0`, and the explicit formulas for `κ_1` through `κ_6` in terms of
expectation, variance, and central moments. Reused by Chapters 2, 5, and 6.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Common

/-- PSE Result (2.24 cumulants and central moments).
The `r`-th cumulant `κ_r = K^{(r)}(0)` of a real random variable `X` under `μ`, defined as the
`r`-th iterated derivative at `0` of the cumulant generating function `cgf X μ`. -/
def cumulant {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) (r : ℕ) : ℝ :=
  iteratedDeriv r (cgf X μ) 0

/-- PSE Result (2.24 cumulants and central moments).
Sanity lemma: the zeroth cumulant `κ_0 = K(0)` vanishes on a probability (or zero) space. -/
@[simp]
theorem cumulant_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] :
    cumulant X μ 0 = 0 := by
  simp [cumulant]

/-- PSE Result (2.24 cumulants and central moments).
The domain of exponential integrability is invariant under additive constant shifts `X + c`. -/
theorem integrableExpSet_add_const {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (c : ℝ) :
    integrableExpSet (fun ω => X ω + c) μ = integrableExpSet X μ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, mul_add, Real.exp_add]
  exact ⟨fun h => by
      have hmul := h.mul_const (Real.exp (-(t * c)))
      refine hmul.congr (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one],
    fun h => h.mul_const (Real.exp (t * c))⟩

/-- PSE Result (2.24 cumulants and central moments).
Shifting a random variable by a constant `c` adds `t * c` to its CGF on `integrableExpSet X μ`. -/
theorem cgf_add_const_eq {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ) {t : ℝ} (ht : t ∈ integrableExpSet X μ) :
    cgf (fun ω => X ω + c) μ t = cgf X μ t + t * c := by
  rw [cgf, mgf_add_const, Real.log_mul (mgf_pos ht).ne' (Real.exp_pos _).ne', Real.log_exp, cgf]

/-- PSE Result (2.24 cumulants and central moments).
Shift invariance of cumulants of order `r ≥ 2`: `cumulant (X + c) μ r = cumulant X μ r`. -/
theorem cumulant_add_const_of_two_le {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) (c : ℝ) {r : ℕ}
    (hr : 2 ≤ r) :
    cumulant (fun ω => X ω + c) μ r = cumulant X μ r := by
  have hev : cgf (fun ω => X ω + c) μ =ᶠ[𝓝 0] fun t => cgf X μ t + t * c := by
    filter_upwards [isOpen_interior.eventually_mem h] with t ht
    exact cgf_add_const_eq c (interior_subset (s := integrableExpSet X μ) ht)
  rw [cumulant, hev.iteratedDeriv_eq r]
  have hcont_cgf : ContDiffAt ℝ r (cgf X μ) 0 := (analyticAt_cgf h).contDiffAt
  have hcont_lin : ContDiffAt ℝ r (fun t : ℝ => t * c) 0 := by fun_prop
  have hr1 : r ≠ 1 := by omega
  rw [iteratedDeriv_fun_add hcont_cgf hcont_lin,
    iteratedDeriv_mul_const_field (fun t : ℝ => t) c, iteratedDeriv_fun_id_zero]
  simp [hr1, cumulant]

/-- PSE Result (2.24 cumulants and central moments).
Additivity of cumulants under independence when both MGFs are finite near `0`. -/
theorem cumulant_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}
    (hind : X ⟂ᵢ[μ] Y) (hX : 0 ∈ interior (integrableExpSet X μ))
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r : ℕ) :
    cumulant (X + Y) μ r = cumulant X μ r + cumulant Y μ r := by
  have hev : cgf (X + Y) μ =ᶠ[𝓝 0] fun t => cgf X μ t + cgf Y μ t := by
    filter_upwards [isOpen_interior.eventually_mem hX, isOpen_interior.eventually_mem hY]
      with t htX htY
    exact hind.cgf_add (interior_subset (s := integrableExpSet X μ) htX)
      (interior_subset (s := integrableExpSet Y μ) htY)
  rw [cumulant, hev.iteratedDeriv_eq r,
    iteratedDeriv_fun_add (analyticAt_cgf hX).contDiffAt (analyticAt_cgf hY).contDiffAt]
  rfl

/-- PSE Result (2.24 cumulants and central moments).
Scaling property of cumulants: `cumulant (c * X) μ r = c ^ r * cumulant X μ r`. -/
theorem cumulant_const_mul {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) (c : ℝ) (r : ℕ) :
    cumulant (fun ω => c * X ω) μ r = c ^ r * cumulant X μ r := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hfun : cgf (fun ω => c * X ω) μ = fun t => cgf X μ (c * t) := by
    ext t
    simp [cgf, mgf_const_mul]
  have hcx : c * (0 : ℝ) ∈ interior (integrableExpSet X μ) := by simp [h]
  have hind : ∀ (n : ℕ) (t : ℝ), c * t ∈ interior (integrableExpSet X μ) →
      iteratedDeriv n (fun u => cgf X μ (c * u)) t =
        c ^ n * iteratedDeriv n (cgf X μ) (c * t) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hopen : IsOpen ((fun u : ℝ => c * u) ⁻¹' interior (integrableExpSet X μ)) :=
        isOpen_interior.preimage (continuous_const.mul continuous_id)
      have hev : iteratedDeriv n (fun u => cgf X μ (c * u)) =ᶠ[𝓝 t]
          fun u => c ^ n * iteratedDeriv n (cgf X μ) (c * u) := by
        filter_upwards [hopen.eventually_mem ht] with u hu using ih u hu
      rw [hev.deriv_eq]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv n (cgf X μ)) (c * t) := by
        rw [iteratedDeriv_eq_iterate]
        exact ((analyticOnNhd_cgf.iterated_deriv n) (c * t) ht).differentiableAt
      have hd : HasDerivAt (fun u => c ^ n * iteratedDeriv n (cgf X μ) (c * u))
          (c ^ n * (deriv (iteratedDeriv n (cgf X μ)) (c * t) * c)) t := by
        have hcomp := HasDerivAt.comp t hdiff.hasDerivAt ((hasDerivAt_id t).const_mul c)
        simpa [mul_one] using hcomp.const_mul (c ^ n)
      rw [hd.deriv, ← iteratedDeriv_succ]
      ring
  rw [cumulant, hfun, hind r 0 hcx, mul_zero]
  rfl

/-- PSE Result (2.24 cumulants and central moments).
First cumulant equals the expectation: `κ_1 = μ[X]`. -/
theorem cumulant_one {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X μ 1 = μ[X] := by
  simp [cumulant, deriv_cgf_zero h]

/-- PSE Result (2.24 cumulants and central moments).
Fundamental Leibniz moment-cumulant recursion at `0`: for `0 ∈ interior (integrableExpSet Y μ)`
on a probability space,
`∫ ω, Y ω ^ (n + 1) ∂μ = ∑ i ∈ range (n + 1), n.choose i * cumulant Y μ (i + 1) * ∫ ω, Y ω ^ (n - i) ∂μ`. -/
theorem moment_eq_sum_cumulant_mul_moment {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hY : 0 ∈ interior (integrableExpSet Y μ))
    (n : ℕ) :
    (∫ ω, Y ω ^ (n + 1) ∂μ) =
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * cumulant Y μ (i + 1) * ∫ ω, Y ω ^ (n - i) ∂μ := by
  have hev : deriv (mgf Y μ) =ᶠ[𝓝 0] fun u => deriv (cgf Y μ) u * mgf Y μ u := by
    filter_upwards [isOpen_interior.eventually_mem hY] with u hu
    have hpos : (mgf Y μ u) ≠ 0 :=
      (mgf_pos (interior_subset (s := integrableExpSet Y μ) hu)).ne'
    rw [deriv_cgf hu, deriv_mgf hu, div_mul_cancel₀ _ hpos]
  have hiter := hev.iteratedDeriv_eq n
  rw [← iteratedDeriv_succ', iteratedDeriv_mgf_zero hY (n + 1)] at hiter
  have hcont_dcgf : ContDiffAt ℝ n (deriv (cgf Y μ)) 0 :=
    ((analyticOnNhd_cgf.deriv) 0 hY).contDiffAt
  have hcont_mgf : ContDiffAt ℝ n (mgf Y μ) 0 := (analyticAt_mgf hY).contDiffAt
  change (∫ ω, (Y ^ (n + 1)) ω ∂μ) = _
  rw [hiter, iteratedDeriv_fun_mul hcont_dcgf hcont_mgf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← iteratedDeriv_succ', iteratedDeriv_mgf_zero hY (n - i)]
  rfl

private lemma centered_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ ω, X ω - μ[X] ∂μ) = 0 := by
  have h := centralMoment_one (X := X) (μ := μ)
  simpa [centralMoment] using h

private lemma centered_pow_integral_eq_centralMoment {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) (k : ℕ) :
    (∫ ω, (X ω - μ[X]) ^ k ∂μ) = centralMoment X k μ :=
  rfl

/-- PSE Result (2.24 cumulants and central moments).
Second cumulant equals the variance: `κ_2 = variance X μ`. -/
theorem cumulant_two {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X μ 2 = variance X μ := by
  have hX_aem : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet h
  let Y : Ω → ℝ := fun ω => X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa [Y, sub_eq_add_neg, integrableExpSet_add_const] using h
  have hshift : cumulant X μ 2 = cumulant Y μ 2 := by
    simpa [Y, sub_eq_add_neg] using (cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 2)).symm
  have hY1 : cumulant Y μ 1 = 0 := by
    rw [cumulant_one hY]
    exact centered_integral_eq_zero X μ
  have hrec := moment_eq_sum_cumulant_mul_moment hY 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose] at hrec
  norm_num [integral_const, probReal_univ] at hrec
  have hm1 : ∫ ω, Y ω ∂μ = 0 := centered_integral_eq_zero X μ
  have hm2 : ∫ ω, Y ω ^ 2 ∂μ = variance X μ := by
    rw [centered_pow_integral_eq_centralMoment, centralMoment_two_eq_variance hX_aem]
  rw [hm2, hm1, hY1] at hrec
  rw [hshift]
  linarith

/-- PSE Result (2.24 cumulants and central moments).
Third cumulant equals the third central moment: `κ_3 = centralMoment X 3 μ`. -/
theorem cumulant_three {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X μ 3 = centralMoment X 3 μ := by
  let Y : Ω → ℝ := fun ω => X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa [Y, sub_eq_add_neg, integrableExpSet_add_const] using h
  have hshift : cumulant X μ 3 = cumulant Y μ 3 := by
    simpa [Y, sub_eq_add_neg] using (cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 3)).symm
  have hY1 : cumulant Y μ 1 = 0 := by
    rw [cumulant_one hY]
    exact centered_integral_eq_zero X μ
  have hrec := moment_eq_sum_cumulant_mul_moment hY 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose] at hrec
  norm_num [integral_const, probReal_univ] at hrec
  have hm1 : ∫ ω, Y ω ∂μ = 0 := centered_integral_eq_zero X μ
  have hm3 : ∫ ω, Y ω ^ 3 ∂μ = centralMoment X 3 μ := rfl
  rw [hm3, hm1, hY1] at hrec
  rw [hshift]
  linarith

/-- PSE Result (2.24 cumulants and central moments).
Fourth cumulant in terms of central moments: `κ_4 = μ_4 - 3 * Var[X] ^ 2`. -/
theorem cumulant_four {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X μ 4 = centralMoment X 4 μ - 3 * variance X μ ^ 2 := by
  have hX_aem : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet h
  let Y : Ω → ℝ := fun ω => X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa [Y, sub_eq_add_neg, integrableExpSet_add_const] using h
  have hshift4 : cumulant X μ 4 = cumulant Y μ 4 := by
    simpa [Y, sub_eq_add_neg] using (cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 4)).symm
  have hshift2 : cumulant Y μ 2 = variance X μ := by
    rw [← cumulant_two h]
    simpa [Y, sub_eq_add_neg] using cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 2)
  have hY1 : cumulant Y μ 1 = 0 := by
    rw [cumulant_one hY]
    exact centered_integral_eq_zero X μ
  have hrec := moment_eq_sum_cumulant_mul_moment hY 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose] at hrec
  norm_num [integral_const, probReal_univ] at hrec
  have hm1 : ∫ ω, Y ω ∂μ = 0 := centered_integral_eq_zero X μ
  have hm2 : ∫ ω, Y ω ^ 2 ∂μ = variance X μ := by
    rw [centered_pow_integral_eq_centralMoment, centralMoment_two_eq_variance hX_aem]
  have hm4 : ∫ ω, Y ω ^ 4 ∂μ = centralMoment X 4 μ := rfl
  rw [hm4, hm2, hm1, hY1, hshift2] at hrec
  rw [hshift4]
  linarith

/-- PSE Result (2.24 cumulants and central moments).
Fifth cumulant in terms of central moments: `κ_5 = μ_5 - 10 * μ_3 * Var[X]`. -/
theorem cumulant_five {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X μ 5 = centralMoment X 5 μ - 10 * centralMoment X 3 μ * variance X μ := by
  have hX_aem : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet h
  let Y : Ω → ℝ := fun ω => X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa [Y, sub_eq_add_neg, integrableExpSet_add_const] using h
  have hshift5 : cumulant X μ 5 = cumulant Y μ 5 := by
    simpa [Y, sub_eq_add_neg] using (cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 5)).symm
  have hshift2 : cumulant Y μ 2 = variance X μ := by
    rw [← cumulant_two h]
    simpa [Y, sub_eq_add_neg] using cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 2)
  have hshift3 : cumulant Y μ 3 = centralMoment X 3 μ := by
    rw [← cumulant_three h]
    simpa [Y, sub_eq_add_neg] using cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 3)
  have hY1 : cumulant Y μ 1 = 0 := by
    rw [cumulant_one hY]
    exact centered_integral_eq_zero X μ
  have hrec := moment_eq_sum_cumulant_mul_moment hY 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose] at hrec
  norm_num [integral_const, probReal_univ] at hrec
  have hm1 : ∫ ω, Y ω ∂μ = 0 := centered_integral_eq_zero X μ
  have hm2 : ∫ ω, Y ω ^ 2 ∂μ = variance X μ := by
    rw [centered_pow_integral_eq_centralMoment, centralMoment_two_eq_variance hX_aem]
  have hm3 : ∫ ω, Y ω ^ 3 ∂μ = centralMoment X 3 μ := rfl
  have hm5 : ∫ ω, Y ω ^ 5 ∂μ = centralMoment X 5 μ := rfl
  rw [hm5, hm3, hm2, hm1, hY1, hshift2, hshift3] at hrec
  rw [hshift5]
  linarith

/-- PSE Result (2.24 cumulants and central moments).
Sixth cumulant in terms of central moments:
`κ_6 = μ_6 - 15 * μ_4 * Var[X] - 10 * μ_3 ^ 2 + 30 * Var[X] ^ 3`. -/
theorem cumulant_six {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X μ 6 =
      centralMoment X 6 μ - 15 * centralMoment X 4 μ * variance X μ -
        10 * centralMoment X 3 μ ^ 2 + 30 * variance X μ ^ 3 := by
  have hX_aem : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet h
  let Y : Ω → ℝ := fun ω => X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa [Y, sub_eq_add_neg, integrableExpSet_add_const] using h
  have hshift6 : cumulant X μ 6 = cumulant Y μ 6 := by
    simpa [Y, sub_eq_add_neg] using (cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 6)).symm
  have hshift2 : cumulant Y μ 2 = variance X μ := by
    rw [← cumulant_two h]
    simpa [Y, sub_eq_add_neg] using cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 2)
  have hshift3 : cumulant Y μ 3 = centralMoment X 3 μ := by
    rw [← cumulant_three h]
    simpa [Y, sub_eq_add_neg] using cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 3)
  have hshift4 : cumulant Y μ 4 = centralMoment X 4 μ - 3 * variance X μ ^ 2 := by
    rw [← cumulant_four h]
    simpa [Y, sub_eq_add_neg] using cumulant_add_const_of_two_le h (-μ[X]) (by decide : 2 ≤ 4)
  have hY1 : cumulant Y μ 1 = 0 := by
    rw [cumulant_one hY]
    exact centered_integral_eq_zero X μ
  have hrec := moment_eq_sum_cumulant_mul_moment hY 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose] at hrec
  norm_num [integral_const, probReal_univ] at hrec
  have hm1 : ∫ ω, Y ω ∂μ = 0 := centered_integral_eq_zero X μ
  have hm2 : ∫ ω, Y ω ^ 2 ∂μ = variance X μ := by
    rw [centered_pow_integral_eq_centralMoment, centralMoment_two_eq_variance hX_aem]
  have hm3 : ∫ ω, Y ω ^ 3 ∂μ = centralMoment X 3 μ := rfl
  have hm4 : ∫ ω, Y ω ^ 4 ∂μ = centralMoment X 4 μ := rfl
  have hm6 : ∫ ω, Y ω ^ 6 ∂μ = centralMoment X 6 μ := rfl
  rw [hm6, hm4, hm3, hm2, hm1, hY1, hshift2, hshift3, hshift4] at hrec
  rw [hshift6]
  linarith

end Hansen_PSE.Common
