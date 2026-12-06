import Mathlib.Probability.Distributions.TwoValued
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import StatLean.MultipleTesting.ForMathlib.GammaMoments

/-!
PSE Chapter 3, Part 1: Discrete Parametric Distributions
(Sections 3.2-3.7: Bernoulli, Rademacher, Binomial, Multinomial Trial, Poisson, Negative Binomial).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology Nat ProbabilityTheory unitInterval

namespace Hansen_PSE.Ch03

/-! ### Section 3.2: Bernoulli Distribution -/

/-- PSE Result (3.2 Bernoulli moments).
If `X` is a.s. `{0, 1}`-valued on a probability space with `P(X = 1) = p`, then
`𝔼[X] = p` and `Var[X] = p * (1 - p)`. -/
theorem result_3_2_bernoulli_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P)
    (h01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1)
    (hp : P.real {ω | X ω = 1} = p) :
    P[X] = p ∧ Var[X; P] = p * (1 - p) := by
  have hmean : P[X] = p := (MeasureTheory.integral_of_ae_eq_zero_or_one hX h01).trans hp
  have hp0 : P.real {ω | X ω = 0} = 1 - p := by
    have h1 := MeasureTheory.integral_one_sub_of_ae_eq_zero_or_one hX h01
    have hintX : Integrable X P := by
      refine Integrable.of_bound hX.aestronglyMeasurable 1 ?_
      filter_upwards [h01] with ω hω
      rcases hω with h | h <;> simp [h]
    rw [← h1, integral_sub (integrable_const 1) hintX, integral_const, probReal_univ, smul_eq_mul,
      mul_one, hmean]
  refine ⟨hmean, ?_⟩
  rw [ProbabilityTheory.variance_of_ae_eq_zero_or_one hX h01, hp0, hp, mul_comm]

/-- PSE Result (3.2 Bernoulli moments).
`HasLaw` companion for `bernoulliMeasure (1 : ℝ) 0 p`: `𝔼[X] = p` and `Var[X] = p * (1 - p)`. -/
theorem result_3_2_bernoulli_moments_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : I} (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P) :
    P[X] = (p : ℝ) ∧ Var[X; P] = (p : ℝ) * (1 - (p : ℝ)) := by
  have hmean : ∫ z, z ∂bernoulliMeasure (1 : ℝ) 0 p = (p : ℝ) := by
    rw [integral_bernoulliMeasure]; simp
  refine ⟨hX.integral_eq.trans hmean, ?_⟩
  rw [hX.variance_eq, variance_eq_integral aemeasurable_id]
  simp only [id_eq, hmean]
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-! ### Section 3.3: Rademacher Distribution -/

/-- PSE Result (3.3 Rademacher moments).
The Rademacher distribution on `ℝ` placing probability `1 / 2` on `1` and `-1`. -/
def rademacherMeasure : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩

/-- PSE Result (3.3 Rademacher moments).
If `X` has the Rademacher law `bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, _⟩`, then
`𝔼[X] = 0` and `Var[X] = 1`. -/
theorem result_3_3_rademacher_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1}
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, h12⟩) P) :
    P[X] = 0 ∧ Var[X; P] = 1 := by
  have hmean : ∫ z, z ∂bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, h12⟩ = 0 := by
    rw [integral_bernoulliMeasure]; norm_num
  refine ⟨hX.integral_eq.trans hmean, ?_⟩
  rw [hX.variance_eq, variance_eq_integral aemeasurable_id]
  simp only [id_eq, hmean]
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  norm_num

/-! ### Section 3.4: Binomial Distribution -/

private lemma integral_descFactorial_two_binomial (n : ℕ) (p : I) :
    ∫ x : ℝ, x * (x - 1) ∂Bin(ℝ, n, p) = (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
  rw [integral_map_cast_binomial]
  simp only [smul_eq_mul]
  cases n with
  | zero =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_one]
    simp
  | succ m =>
    cases m with
    | zero =>
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    | succ k =>
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ', Finset.sum_range_succ']
      have h01 :
          ((k + 2).choose 1 : ℝ) * (p : ℝ) ^ 1 * (1 - (p : ℝ)) ^ (k + 2 - 1) *
            (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1)) +
          ((k + 2).choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (k + 2 - 0) *
            (((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1)) = 0 := by norm_num
      have hadd0 : ∀ S : ℝ, S + (((k + 2).choose 1 : ℝ) * (p : ℝ) ^ 1 * (1 - (p : ℝ)) ^ (k + 2 - 1) *
            (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1))) +
          (((k + 2).choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (k + 2 - 0) *
            (((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1))) = S := fun S => by linarith [h01]
      rw [hadd0]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ((k + 2).choose (j + 2) : ℝ) * (p : ℝ) ^ (j + 2) *
              (1 - (p : ℝ)) ^ (k + 2 - (j + 2)) * (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
            ((k + 2 : ℝ) * (k + 1 : ℝ) * (p : ℝ) ^ 2) *
              ((k.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (k - j)) := by
        intro j _
        have hc1 := Nat.add_one_mul_choose_eq (k + 1) (j + 1)
        have hc2 := Nat.add_one_mul_choose_eq k j
        have hnat : (k + 2).choose (j + 2) * ((j + 2) * (j + 1)) =
            (k + 2) * (k + 1) * k.choose j := by
          have hc1' : (k + 2) * (k + 1).choose (j + 1) = (k + 2).choose (j + 2) * (j + 2) := hc1
          have hc2' : (k + 1) * k.choose j = (k + 1).choose (j + 1) * (j + 1) := hc2
          calc
            (k + 2).choose (j + 2) * ((j + 2) * (j + 1))
              = ((k + 2).choose (j + 2) * (j + 2)) * (j + 1) := by ring
            _ = ((k + 2) * (k + 1).choose (j + 1)) * (j + 1) := by rw [← hc1']
            _ = (k + 2) * ((k + 1).choose (j + 1) * (j + 1)) := by ring
            _ = (k + 2) * ((k + 1) * k.choose j) := by rw [← hc2']
            _ = (k + 2) * (k + 1) * k.choose j := by ring
        have hcast : ((k + 2).choose (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
            (k + 2 : ℝ) * (k + 1 : ℝ) * (k.choose j : ℝ) := by
          have hj1 : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hj1]
          exact_mod_cast hnat
        have hsub : k + 2 - (j + 2) = k - j := by omega
        rw [hsub]
        calc
          ((k + 2).choose (j + 2) : ℝ) * (p : ℝ) ^ (j + 2) *
              (1 - (p : ℝ)) ^ (k - j) * (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1))
            = (((k + 2).choose (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1))) *
                ((p : ℝ) ^ 2 * (p : ℝ) ^ j) * (1 - (p : ℝ)) ^ (k - j) := by
                rw [pow_add (p : ℝ) j 2]; ring
          _ = ((k + 2 : ℝ) * (k + 1 : ℝ) * (p : ℝ) ^ 2) *
                ((k.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (k - j)) := by
                rw [hcast]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbinom : ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (k - j) = 1 := by
        have h := (add_pow (p : ℝ) (1 - (p : ℝ)) k).symm
        rw [add_sub_cancel, one_pow] at h
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h
        ring
      rw [hbinom, mul_one]
      push_cast
      ring

/-- PSE Result (3.4 binomial moments).
If `X` has the binomial law `Bin(ℝ, n, p)`, then `𝔼[X] = n * p` and `Var[X] = n * p * (1 - p)`. -/
theorem result_3_4_binomial_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {n : ℕ} {p : I} (hX : HasLaw X Bin(ℝ, n, p) P) :
    P[X] = (n : ℝ) * (p : ℝ) ∧ Var[X; P] = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hmean : P[X] = (n : ℝ) * (p : ℝ) := by
    rw [integral_of_hasLaw_binomial hX, mul_comm]
  refine ⟨hmean, ?_⟩
  have hmean_id : ∫ x : ℝ, x ∂Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) := by
    have hid : HasLaw (id : ℝ → ℝ) Bin(ℝ, n, p) Bin(ℝ, n, p) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have h := integral_of_hasLaw_binomial hid
    simpa [mul_comm] using h
  have hint_sq : Integrable (fun x : ℝ => x ^ 2) Bin(ℝ, n, p) :=
    integrable_map_cast_binomial (fun x : ℝ => x ^ 2)
  have hint_id : Integrable (fun x : ℝ => x) Bin(ℝ, n, p) :=
    integrable_map_cast_binomial id
  have hint_df : Integrable (fun x : ℝ => x * (x - 1)) Bin(ℝ, n, p) :=
    integrable_map_cast_binomial (fun x : ℝ => x * (x - 1))
  have hmem2 : MemLp (id : ℝ → ℝ) 2 Bin(ℝ, n, p) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint_sq
  have hsq : ∫ x : ℝ, x ^ 2 ∂Bin(ℝ, n, p) = (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 +
      (n : ℝ) * (p : ℝ) := by
    have hsplit : (fun x : ℝ => x ^ 2) = fun x : ℝ => x * (x - 1) + x := by ext x; ring
    rw [hsplit, integral_add hint_df hint_id, integral_descFactorial_two_binomial, hmean_id]
  rw [hX.variance_eq, variance_eq_sub hmem2]
  change (∫ x : ℝ, x ^ 2 ∂Bin(ℝ, n, p)) - (∫ x : ℝ, x ∂Bin(ℝ, n, p)) ^ 2 = _
  rw [hsq, hmean_id]
  ring

/-! ### Section 3.5: Multinomial Trial -/

/-- PSE Result (3.5 multinomial trial moments).
For a `K`-point categorical PMF `q : PMF (Fin K)`, support values `x : Fin K → ℝ`, and
`J ~ q.toMeasure`, `𝔼[x ∘ J] = ∑ j, q_j x_j` and
`Var[x ∘ J] = ∑ j, q_j x_j² - (∑ j, q_j x_j)²`. -/
theorem result_3_5_multinomial_trial_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (q : PMF (Fin K)) (x : Fin K → ℝ) {J : Ω → Fin K}
    (hJ : HasLaw J q.toMeasure P) :
    P[x ∘ J] = ∑ j : Fin K, (q j).toReal * x j ∧
      Var[x ∘ J; P] = ∑ j : Fin K, (q j).toReal * (x j) ^ 2 -
        (∑ j : Fin K, (q j).toReal * x j) ^ 2 := by
  have : IsProbabilityMeasure q.toMeasure := PMF.toMeasure.isProbabilityMeasure q
  have : IsProbabilityMeasure (P.map J) := by rw [hJ.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hJ.aemeasurable
  have hx_meas : Measurable x := Measurable.of_discrete
  have hmean : P[x ∘ J] = ∑ j : Fin K, (q j).toReal * x j := by
    rw [hJ.integral_comp hx_meas.aestronglyMeasurable, PMF.integral_eq_sum]
    simp [smul_eq_mul]
  have hsq : ∫ ω, (x (J ω)) ^ 2 ∂P = ∑ j : Fin K, (q j).toReal * (x j) ^ 2 := by
    change P[(fun j => (x j) ^ 2) ∘ J] = _
    rw [hJ.integral_comp (Measurable.of_discrete.aestronglyMeasurable), PMF.integral_eq_sum]
    simp [smul_eq_mul]
  have hmem2 : MemLp (x ∘ J) 2 P := by
    refine MemLp.of_bound (hx_meas.comp_aemeasurable hJ.aemeasurable).aestronglyMeasurable
      (∑ j : Fin K, |x j|) (ae_of_all _ fun ω => ?_)
    rw [Function.comp_apply, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ (J ω))
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ ω, (x (J ω)) ^ 2 ∂P) - (P[x ∘ J]) ^ 2 = _
  rw [hsq, hmean]

/-! ### Section 3.6: Poisson Distribution -/

/-- PSE Result (3.6 Poisson moments).
First moment series for `poissonMeasure l`: `HasSum (fun n => pmf n * n) l`. -/
theorem hasSum_cast_poissonMeasure (l : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(l : ℝ)) * (l : ℝ) ^ n / (n ! : ℝ) * (n : ℝ)) (l : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have h1 := (hasSum_one_poissonMeasure l).mul_right (l : ℝ)
  rw [one_mul] at h1
  refine h1.congr_fun fun k => ?_
  have hfac : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, pow_succ]
  field_simp [hk1, (Nat.factorial_ne_zero k)]

/-- PSE Result (3.6 Poisson moments).
Second descending-factorial moment series for `poissonMeasure l`:
`HasSum (fun n => pmf n * (n * (n - 1))) (l ^ 2)`. -/
theorem hasSum_descFactorial_two_poissonMeasure (l : ℝ≥0) :
    HasSum (fun n : ℕ =>
      Real.exp (-(l : ℝ)) * (l : ℝ) ^ n / (n ! : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)))
      ((l : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
    zero_mul, mul_zero, Nat.cast_one, sub_self, add_zero, sub_zero]
  have h1 := (hasSum_one_poissonMeasure l).mul_right ((l : ℝ) ^ 2)
  rw [one_mul] at h1
  refine h1.congr_fun fun k => ?_
  have hfac : ((k + 2)! : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hfac, hsub, pow_add]
  field_simp [hk2, hk1, (Nat.factorial_ne_zero k)]

/-- PSE Result (3.6 Poisson moments).
Integrability of `(n : ℝ)` under `poissonMeasure l`. -/
theorem integrable_cast_poissonMeasure (l : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure l) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_cast_poissonMeasure l).summable.congr fun n => ?_
  simp

/-- PSE Result (3.6 Poisson moments).
Square-integrability (`MemLp` of order `2`) of `(n : ℝ)` under `poissonMeasure l`. -/
theorem memLp_two_cast_poissonMeasure (l : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure l) := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable,
    integrable_poissonMeasure_iff]
  have hsum := (hasSum_descFactorial_two_poissonMeasure l).add (hasSum_cast_poissonMeasure l)
  refine hsum.summable.congr fun n => ?_
  have hsq : ‖(n : ℝ) ^ 2‖ = (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    ring
  rw [hsq]
  ring

/-- PSE Result (3.6 Poisson moments).
Expectation of `poissonMeasure l`: `∫ n, (n : ℝ) ∂Po(l) = l`. -/
theorem integral_cast_poissonMeasure (l : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂(poissonMeasure l) = (l : ℝ) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (hasSum_cast_poissonMeasure l).tsum_eq

/-- PSE Result (3.6 Poisson moments).
Second raw moment of `poissonMeasure l`: `∫ n, (n : ℝ) ^ 2 ∂Po(l) = l ^ 2 + l`. -/
theorem integral_cast_sq_poissonMeasure (l : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂(poissonMeasure l) = (l : ℝ) ^ 2 + (l : ℝ) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hsum := (hasSum_descFactorial_two_poissonMeasure l).add (hasSum_cast_poissonMeasure l)
  refine (hsum.congr_fun fun n => ?_).tsum_eq
  ring

/-- PSE Result (3.6 Poisson moments).
If `N` has the Poisson law `poissonMeasure l` (`l : ℝ≥0`), then
`𝔼[N] = l` and `Var[N] = l`. -/
theorem result_3_6_poisson_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (l : ℝ≥0) {N : Ω → ℕ} (hN : HasLaw N (poissonMeasure l) P) :
    P[fun ω => (N ω : ℝ)] = (l : ℝ) ∧ Var[fun ω => (N ω : ℝ); P] = (l : ℝ) := by
  have : IsProbabilityMeasure (P.map N) := by rw [hN.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hN.aemeasurable
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hmean : P[fun ω => (N ω : ℝ)] = (l : ℝ) := by
    change P[(Nat.cast : ℕ → ℝ) ∘ N] = _
    rw [hN.integral_comp hcast_meas.aestronglyMeasurable, integral_cast_poissonMeasure]
  have hsq : ∫ ω, ((N ω : ℝ)) ^ 2 ∂P = (l : ℝ) ^ 2 + (l : ℝ) := by
    change P[(fun n : ℕ => (n : ℝ) ^ 2) ∘ N] = _
    rw [hN.integral_comp (Measurable.of_discrete.aestronglyMeasurable),
      integral_cast_sq_poissonMeasure]
  have hmem2 : MemLp (fun ω => (N ω : ℝ)) 2 P :=
    hN.memLp_comp (memLp_two_cast_poissonMeasure l)
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ ω, ((N ω : ℝ)) ^ 2 ∂P) - (P[fun ω => (N ω : ℝ)]) ^ 2 = _
  rw [hsq, hmean]
  ring

/-! ### Section 3.7: Negative Binomial Distribution -/

/-- PSE Result (3.7 negative binomial moments).
Probability mass function of the Negative Binomial distribution on `ℕ` with shape `r > 0` and
parameter `0 < p < 1`: `(Γ(k + r) / (k! * Γ(r))) * p ^ k * (1 - p) ^ r`. -/
def negBinomialPMFReal (r p : ℝ) (k : ℕ) : ℝ :=
  (Real.Gamma ((k : ℝ) + r) / ((k ! : ℝ) * Real.Gamma r)) * p ^ k * (1 - p) ^ r

/-- PSE Result (3.7 negative binomial moments).
Negative Binomial measure on `ℕ` with parameters `(r, p)`. -/
def negBinomialNat (r p : ℝ) : Measure ℕ :=
  Measure.sum (fun k : ℕ => ENNReal.ofReal (negBinomialPMFReal r p k) • Measure.dirac k)

/-- PSE Result (3.7 negative binomial moments).
Negative Binomial measure on `ℝ` (pushforward of `negBinomialNat r p` along `Nat.cast`). -/
def negBinomial (r p : ℝ) : Measure ℝ :=
  (negBinomialNat r p).map (Nat.cast : ℕ → ℝ)

/-- PSE Result (3.7 negative binomial moments).
Nonnegativity of `negBinomialPMFReal r p k` for `0 < r` and `0 < p < 1`. -/
theorem negBinomialPMFReal_nonneg {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    0 ≤ negBinomialPMFReal r p k := by
  unfold negBinomialPMFReal
  have hkr : 0 < (k : ℝ) + r := by positivity
  have h1p : 0 < 1 - p := by linarith
  positivity

private lemma negBinomialPMFReal_eq_poisson_gamma_lintegral {r p : ℝ} (hr : 0 < r)
    (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ENNReal.ofReal (negBinomialPMFReal r p k) =
      ∫⁻ l in Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.exp (-l) * l ^ k / (k ! : ℝ)) *
          gammaPDFReal r ((1 - p) / p) l) := by
  set β : ℝ := (1 - p) / p
  have h1p : 0 < 1 - p := by linarith
  have hβ : 0 < β := div_pos h1p hp0
  have h1β : 1 + β = p⁻¹ := by
    simp only [β]
    field_simp [hp0.ne']
    ring
  have h1β_pos : 0 < 1 + β := by positivity
  have hkr : 0 < (k : ℝ) + r := by positivity
  set C : ℝ := β ^ r / ((k ! : ℝ) * Real.Gamma r) with hC
  have hpt : ∀ l : ℝ, 0 < l →
      (Real.exp (-l) * l ^ k / (k ! : ℝ)) * gammaPDFReal r β l =
        C * (l ^ ((k : ℝ) + r - 1) * Real.exp (-((1 + β) * l))) := by
    intro l hl
    rw [gammaPDFReal, ite_eq_left hl.le, ← Real.rpow_natCast l k]
    have hpow : l ^ (k : ℝ) * l ^ (r - 1) = l ^ ((k : ℝ) + r - 1) := by
      rw [← Real.rpow_add hl]; congr 1; ring
    have hexp : Real.exp (-l) * Real.exp (-(β * l)) = Real.exp (-((1 + β) * l)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hC]
    calc
      Real.exp (-l) * l ^ (k : ℝ) / (k ! : ℝ) *
          (β ^ r / Real.Gamma r * l ^ (r - 1) * Real.exp (-(β * l)))
        = β ^ r / ((k ! : ℝ) * Real.Gamma r) *
            ((l ^ (k : ℝ) * l ^ (r - 1)) * (Real.exp (-l) * Real.exp (-(β * l)))) := by
          field_simp [(Nat.factorial_ne_zero k), (Real.Gamma_pos_of_pos hr).ne']
      _ = C * (l ^ ((k : ℝ) + r - 1) * Real.exp (-((1 + β) * l))) := by
          rw [← hC, hpow, hexp]
  have hcongr :
      (∫⁻ l in Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.exp (-l) * l ^ k / (k ! : ℝ)) * gammaPDFReal r β l)) =
      ∫⁻ l in Ioi (0 : ℝ),
        ENNReal.ofReal (C * (l ^ ((k : ℝ) + r - 1) * Real.exp (-((1 + β) * l)))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun l hl => by rw [hpt l hl]
  rw [hcongr]
  have hint : IntegrableOn
      (fun l : ℝ => C * (l ^ ((k : ℝ) + r - 1) * Real.exp (-((1 + β) * l)))) (Ioi 0) volume := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ) + r - 1)
      (b := 1 + β) (by linarith) (by norm_num) h1β_pos
    refine IntegrableOn.congr_fun (hbase.const_mul C) (fun l _ => ?_) measurableSet_Ioi
    change C * (l ^ ((k : ℝ) + r - 1) * Real.exp (-(1 + β) * l ^ (1 : ℝ))) = _
    rw [Real.rpow_one, neg_mul]
  have hnn : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ C * (l ^ ((k : ℝ) + r - 1) * Real.exp (-((1 + β) * l))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    rw [Set.mem_Ioi] at hl
    have hC_pos : 0 < C := by rw [hC]; positivity
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hkr h1β_pos]
  congr 1
  have hp_eq : 1 / (1 + β) = p := by rw [h1β, one_div, inv_inv]
  rw [hp_eq, Real.rpow_add hp0 (k : ℝ) r, Real.rpow_natCast p k, hC, negBinomialPMFReal]
  have hβp : β ^ r * p ^ r = (1 - p) ^ r := by
    rw [← Real.mul_rpow hβ.le hp0.le]
    congr 1
    simp only [β]
    exact div_mul_cancel₀ (1 - p) hp0.ne'
  calc
    (Real.Gamma ((k : ℝ) + r) / ((k ! : ℝ) * Real.Gamma r)) * p ^ k * (1 - p) ^ r
      = (β ^ r * p ^ r) / ((k ! : ℝ) * Real.Gamma r) * p ^ k * Real.Gamma ((k : ℝ) + r) := by
          rw [hβp]; ring
    _ = β ^ r / ((k ! : ℝ) * Real.Gamma r) * (p ^ k * p ^ r * Real.Gamma ((k : ℝ) + r)) := by
          ring

/-- PSE Result (3.7 negative binomial moments).
PMF normalization of the Negative Binomial distribution (Newton's generalized binomial series):
`HasSum (negBinomialPMFReal r p) 1` for `0 < r` and `0 < p < 1`. -/
theorem hasSum_negBinomialPMFReal {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (negBinomialPMFReal r p) 1 := by
  set β : ℝ := (1 - p) / p
  have hβ : 0 < β := div_pos (by linarith) hp0
  have htsum_enn :
      (∑' k : ℕ, ENNReal.ofReal (negBinomialPMFReal r p k)) = 1 := by
    simp_rw [negBinomialPMFReal_eq_poisson_gamma_lintegral hr hp0 hp1]
    rw [← lintegral_tsum (fun k => by fun_prop)]
    have hinner : ∀ l ∈ Ioi (0 : ℝ),
        (∑' k : ℕ, ENNReal.ofReal ((Real.exp (-l) * l ^ k / (k ! : ℝ)) *
          gammaPDFReal r β l)) = gammaPDF r β l := by
      intro l hl
      rw [Set.mem_Ioi] at hl
      let lnn : ℝ≥0 := ⟨l, hl.le⟩
      have hpo := (hasSum_one_poissonMeasure lnn).mul_right (gammaPDFReal r β l)
      rw [one_mul] at hpo
      have hnn : ∀ k : ℕ, 0 ≤ (Real.exp (-l) * l ^ k / (k ! : ℝ)) * gammaPDFReal r β l :=
        fun k => mul_nonneg (by positivity) (gammaPDFReal_nonneg hr hβ l)
      have hpo' : HasSum (fun k : ℕ => (Real.exp (-l) * l ^ k / (k ! : ℝ)) * gammaPDFReal r β l)
          (gammaPDFReal r β l) :=
        hpo.congr_fun fun _ => rfl
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hpo'.summable, hpo'.tsum_eq, gammaPDF]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hcomp : ∫⁻ l in Iic (0 : ℝ), gammaPDF r β l = 0 := by
      rw [setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
      exact lintegral_gammaPDF_of_nonpos le_rfl
    have hall := lintegral_add_compl (μ := volume) (gammaPDF r β) (measurableSet_Iic (a := (0 : ℝ)))
    rw [compl_Iic, hcomp, zero_add] at hall
    exact hall.trans (lintegral_gammaPDF_eq_one hr hβ)
  have hne_top : (∑' k : ℕ, ENNReal.ofReal (negBinomialPMFReal r p k)) ≠ ⊤ := by
    rw [htsum_enn]; exact ENNReal.one_ne_top
  have hhs := ENNReal.hasSum_toReal hne_top
  have hval : (∑' k : ℕ, (ENNReal.ofReal (negBinomialPMFReal r p k)).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.ofReal_ne_top), htsum_enn, ENNReal.toReal_one]
  rw [hval] at hhs
  refine hhs.congr_fun fun k => ?_
  exact (ENNReal.toReal_ofReal (negBinomialPMFReal_nonneg hr hp0 hp1 k)).symm

/-- PSE Result (3.7 negative binomial moments).
`negBinomialNat r p` is a probability measure for `0 < r` and `0 < p < 1`. -/
theorem isProbabilityMeasure_negBinomialNat {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (negBinomialNat r p) :=
  (hasSum_negBinomialPMFReal hr hp0 hp1).isProbabilityMeasure_sum_dirac
    (negBinomialPMFReal_nonneg hr hp0 hp1)

/-- PSE Result (3.7 negative binomial moments).
`negBinomial r p` is a probability measure on `ℝ` for `0 < r` and `0 < p < 1`. -/
theorem isProbabilityMeasure_negBinomial {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (negBinomial r p) := by
  have := isProbabilityMeasure_negBinomialNat hr hp0 hp1
  exact ⟨by rw [negBinomial, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private lemma negBinomialPMFReal_succ_mul {r p : ℝ} (hr : 0 < r) (_hp0 : 0 < p) (hp1 : p < 1)
    (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * negBinomialPMFReal r p (j + 1) =
      (p * r / (1 - p)) * negBinomialPMFReal (r + 1) p j := by
  have h1p : 0 < 1 - p := by linarith
  unfold negBinomialPMFReal
  have hG1 : Real.Gamma (((j + 1 : ℕ) : ℝ) + r) = Real.Gamma ((j : ℝ) + (r + 1)) := by
    push_cast; ring_nf
  have hGr1 : Real.Gamma (r + 1) = r * Real.Gamma r := Real.Gamma_add_one hr.ne'
  have hfac : ((j + 1)! : ℝ) = ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hpow1p : (1 - p) ^ (r + 1) = (1 - p) ^ r * (1 - p) := by
    rw [Real.rpow_add h1p, Real.rpow_one]
  rw [hG1, hGr1, hfac, hpow1p, pow_succ]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hj1, (Nat.factorial_ne_zero j), (Real.Gamma_pos_of_pos hr).ne', hr.ne', h1p.ne']

private lemma hasSum_cast_negBinomialPMFReal {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun k : ℕ => negBinomialPMFReal r p k * (k : ℝ)) (p * r / (1 - p)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have hbase := (hasSum_negBinomialPMFReal (by linarith : 0 < r + 1) hp0 hp1).mul_left
    (p * r / (1 - p))
  rw [mul_one] at hbase
  refine hbase.congr_fun fun j => ?_
  rw [mul_comm (negBinomialPMFReal r p (j + 1)), negBinomialPMFReal_succ_mul hr hp0 hp1 j]

private lemma hasSum_descFactorial_two_negBinomialPMFReal {r p : ℝ} (hr : 0 < r)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun k : ℕ => negBinomialPMFReal r p k * ((k : ℝ) * ((k : ℝ) - 1)))
      (p ^ 2 * r * (r + 1) / (1 - p) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
    zero_mul, mul_zero, Nat.cast_one, sub_self, add_zero, sub_zero]
  have hbase := (hasSum_negBinomialPMFReal (by linarith : 0 < r + 2) hp0 hp1).mul_left
    (p ^ 2 * r * (r + 1) / (1 - p) ^ 2)
  rw [mul_one] at hbase
  refine hbase.congr_fun fun j => ?_
  have hsub : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  have hstep1 := negBinomialPMFReal_succ_mul hr hp0 hp1 (j + 1)
  have hstep2 := negBinomialPMFReal_succ_mul (by linarith : 0 < r + 1) hp0 hp1 j
  have hr2 : r + 1 + 1 = r + 2 := by ring
  rw [hr2] at hstep2
  have h1p : 1 - p ≠ 0 := by linarith
  exact (calc
    (p ^ 2 * r * (r + 1) / (1 - p) ^ 2) * negBinomialPMFReal (r + 2) p j
      = (p * r / (1 - p)) * ((p * (r + 1) / (1 - p)) * negBinomialPMFReal (r + 2) p j) := by
          field_simp [h1p]
    _ = (p * r / (1 - p)) * (((j + 1 : ℕ) : ℝ) * negBinomialPMFReal (r + 1) p (j + 1)) := by
          rw [← hstep2]
    _ = ((j + 1 : ℕ) : ℝ) * ((p * r / (1 - p)) * negBinomialPMFReal (r + 1) p (j + 1)) := by ring
    _ = ((j + 1 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) * negBinomialPMFReal r p (j + 2)) := by
          rw [← hstep1]
    _ = negBinomialPMFReal r p (j + 2) * (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) := by
          rw [hsub]; ring).symm

/-- PSE Result (3.7 negative binomial moments).
For `0 < p < 1` and `0 < r`, the Negative Binomial distribution `negBinomial r p` has
mean `p * r / (1 - p)` and variance `p * r / (1 - p) ^ 2` (with `MemLp id 2`). -/
theorem result_3_7_negative_binomial_moments {r p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) :
    MemLp (id : ℝ → ℝ) 2 (negBinomial r p) ∧
      ∫ x, x ∂(negBinomial r p) = p * r / (1 - p) ∧
      Var[id; negBinomial r p] = p * r / (1 - p) ^ 2 := by
  have : IsProbabilityMeasure (negBinomialNat r p) := isProbabilityMeasure_negBinomialNat hr hp0 hp1
  have : IsProbabilityMeasure (negBinomial r p) := isProbabilityMeasure_negBinomial hr hp0 hp1
  have h1p : 1 - p ≠ 0 := by linarith
  have hpmf_nn := negBinomialPMFReal_nonneg hr hp0 hp1
  have hsum1 := hasSum_cast_negBinomialPMFReal hr hp0 hp1
  have hsum_df := hasSum_descFactorial_two_negBinomialPMFReal hr hp0 hp1
  have hsum_sq := hsum_df.add hsum1
  have hint_sq_nat : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (negBinomialNat r p) := by
    rw [negBinomialNat, integrable_sum_dirac_iff (by simp)]
    refine hsum_sq.summable.congr fun k => ?_
    rw [ENNReal.toReal_ofReal (hpmf_nn k), Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (negBinomial r p) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, negBinomial,
      integrable_map_measure (by fun_prop) Measurable.of_discrete.aemeasurable]
    exact hint_sq_nat
  have hmean : ∫ x, x ∂(negBinomial r p) = p * r / (1 - p) := by
    rw [negBinomial, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      negBinomialNat, integral_sum_dirac (by simp)]
    simp only [smul_eq_mul]
    refine (hsum1.congr_fun fun k => ?_).tsum_eq
    rw [ENNReal.toReal_ofReal (hpmf_nn k)]
  have hsq : ∫ x, x ^ 2 ∂(negBinomial r p) =
      p ^ 2 * r * (r + 1) / (1 - p) ^ 2 + p * r / (1 - p) := by
    rw [negBinomial, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      negBinomialNat, integral_sum_dirac (by simp)]
    simp only [smul_eq_mul]
    refine (hsum_sq.congr_fun fun k => ?_).tsum_eq
    rw [ENNReal.toReal_ofReal (hpmf_nn k)]
    ring
  refine ⟨hmem2, hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂negBinomial r p) - (∫ x, x ∂negBinomial r p) ^ 2 = _
  rw [hsq, hmean]
  field_simp [h1p]
  ring

/-- PSE Result (3.7 negative binomial moments).
`HasLaw` companion for `negBinomial r p`: if `HasLaw X (negBinomial r p) P`, then
`𝔼[X] = p * r / (1 - p)` and `Var[X] = p * r / (1 - p) ^ 2`. -/
theorem result_3_7_negative_binomial_moments_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (hX : HasLaw X (negBinomial r p) P) :
    P[X] = p * r / (1 - p) ∧ Var[X; P] = p * r / (1 - p) ^ 2 := by
  obtain ⟨_, hmean, hvar⟩ := result_3_7_negative_binomial_moments hp0 hp1 hr
  exact ⟨hX.integral_eq.trans hmean, hX.variance_eq.trans hvar⟩

end Hansen_PSE.Ch03
