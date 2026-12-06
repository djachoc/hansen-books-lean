import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Hansen_PSE.Ch09.Edgeworth.Truncation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

open Set Filter MeasureTheory Complex
open scoped ENNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11.
The norm of each differentiated characteristic function is bounded
uniformly by the corresponding norm moment. -/
theorem edgeworth_norm_iteratedFDeriv_charFun_le_moment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] {j : ℕ} (hj : MemLp id j μ) (t : E) :
    ‖iteratedFDeriv ℝ j (charFun μ) t‖ ≤ ∫ x, ‖x‖^j ∂μ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _)
  intro v
  rw [iteratedFDeriv_charFun hj, norm_mul, norm_pow, norm_I, one_pow, one_mul, ← integral_mul_const]
  have hi : Integrable (fun x : E => ‖x‖^j) μ := hj.integrable_norm_pow'
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  apply Eventually.of_forall
  intro x
  have hexp : ‖exp (((⟪x,t⟫ : ℝ) : ℂ) * I)‖ = 1 := by simp [norm_exp, mul_re]
  rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ i : Fin j, ‖x‖ * ‖v i‖ :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_real_inner_le_norm _ _)
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- PSE Theorem 9.11.
For each derivative order above four, the characteristic function of
(X/sqrt n) clipped at (|X| leq sqrt n) has uniform derivative
bound (o(n^{-2})) under only a fourth moment. -/
theorem edgeworth_truncated_scaled_charFun_high_derivative_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (h4 : MemLp id 4 μ) {j : ℕ} (hj : j ≠ 0) :
    let Z := fun (n : ℕ) (x : E) =>
      if ‖x‖ ≤ Real.sqrt (n : ℝ) then (Real.sqrt (n : ℝ))⁻¹ • x else 0
    ∃ A : ℕ → ℝ, Tendsto (fun n : ℕ => (n : ℝ)^2 * A n) atTop (𝓝 0) ∧
      ∀ (n : ℕ) (t : E), ‖iteratedFDeriv ℝ (4+j) (charFun (μ.map (Z n))) t‖ ≤ A n := by
  intro Z
  let T (n : ℕ) := {x : E | ‖x‖ ≤ Real.sqrt (n : ℝ)}
  let s (n : ℕ) := (Real.sqrt (n : ℝ))⁻¹
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_le measurable_norm measurable_const
  have hZ (n : ℕ) : Measurable (Z n) :=
    Measurable.ite (hT n) (measurable_id.const_smul (s n)) measurable_const
  have hZn (n : ℕ) (x : E) : ‖Z n x‖ ≤ 1 := by
    by_cases hx : x ∈ T n
    · change ‖x‖ ≤ Real.sqrt (n : ℝ) at hx
      simp only [Z, hx, ite_eq_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ hx (Real.sqrt_nonneg _)
    · change ¬ ‖x‖ ≤ Real.sqrt (n : ℝ) at hx
      simp [Z, hx]
  have hLp (n : ℕ) : MemLp id (4+j : ℕ) (μ.map (Z n)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hZ n).aemeasurable).mpr
      (MemLp.of_bound (hZ n).aestronglyMeasurable 1 (Eventually.of_forall (hZn n)))
  let A (n : ℕ) := ∫ x, ‖x‖^(4+j) ∂μ.map (Z n)
  refine ⟨A, ?_, fun n t => edgeworth_norm_iteratedFDeriv_charFun_le_moment (hLp n) t⟩
  have hTend := edgeworth_scaled_truncated_higher_moments (P := μ)
    measurable_norm (fun _ => norm_nonneg _) h4.integrable_norm_pow' hj
  refine hTend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hsc : (n : ℝ)^2 * (s n)^4 = 1 := by
    change (n : ℝ)^2 * ((Real.sqrt (n : ℝ))⁻¹)^4 = 1
    rw [inv_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn.ne'))
  have hA : A n = (s n) ^ (4+j) * ∫ x in T n, ‖x‖ ^ (4+j) ∂μ := by
    change (∫ x, ‖x‖^(4+j) ∂μ.map (Z n)) = _
    rw [integral_map (hZ n).aemeasurable (by fun_prop), ← integral_const_mul, ← integral_indicator (hT n)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ T n
    · rw [indicator_of_mem hx]
      change ‖x‖ ≤ Real.sqrt (n : ℝ) at hx
      simp only [Z, hx, ite_eq_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, s]
    · rw [indicator_of_notMem hx]
      change ¬ ‖x‖ ≤ Real.sqrt (n : ℝ) at hx
      simp [Z, hx]
  change (s n)^j * (∫ x in T n, ‖x‖ ^ (4+j) ∂μ) = (n : ℝ)^2 * A n
  rw [hA, pow_add, ← mul_assoc ((n : ℝ)^2) ((s n)^4 * (s n)^j) _, ← mul_assoc (a := (n : ℝ)^2),
    hsc, one_mul]

/-- PSE Theorem 9.11.
Differentiating the (n)-th characteristic-function power loses only
a polynomial in (n) when the characteristic function itself has a
strict Cramér bound and its derivatives are bounded. -/
theorem edgeworth_norm_iteratedFDeriv_power_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} {m : ℕ} (hf : ContDiff ℝ m f)
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hB : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ ρ * R^j)
    (n j : ℕ) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun z => f z ^ n) x‖ ≤ ρ^n * ((n : ℝ) * R)^j := by
  induction n generalizing j with
  | zero =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · simp [iteratedFDeriv_const_of_ne hjpos.ne', zero_pow hjpos.ne']
  | succ n ih =>
    simp only [pow_succ (f _)]
    refine (norm_iteratedFDeriv_mul_le (hf.pow n) hf x (by exact_mod_cast hj)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
          (ρ^n * ((n : ℝ) * R)^i) * (ρ * R^(j-i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
        gcongr
        · exact ih i him
        · exact hB (j-i) ((Nat.sub_le _ _).trans hj)
      _ = ρ^(n+1) * (((n : ℝ) * R) + R)^j := by
        rw [add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [pow_succ ρ]; ring
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- PSE Theorem 9.11.
On the Cramér band, the derivatives of a normalized clipped characteristic
function raised to the sample size are exponentially small, up to a
specified polynomial factor. -/
theorem edgeworth_characteristic_power_derivative_cramer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {t : E} (ht : ‖charFun μ t‖ ≤ ρ) (n j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun x => (charFun μ x)^n) t‖ ≤ ρ^n * ((n : ℝ) * ρ⁻¹)^j := by
  have hM (k : ℕ) : MemLp id k μ :=
    MemLp.of_bound aestronglyMeasurable_id 1 hs
  have hB₁ (k : ℕ) : ‖iteratedFDeriv ℝ k (charFun μ) t‖ ≤ 1 := by
    apply (edgeworth_norm_iteratedFDeriv_charFun_le_moment (hM k) t).trans
    have hi : Integrable (fun x : E => ‖x‖^k) μ := (hM k).integrable_norm_pow'
    have h : (∫ x : E, ‖x‖^k ∂μ) ≤ ∫ _ : E, (1 : ℝ) ∂μ := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [hs] with x hx
      exact pow_le_one₀ (norm_nonneg _) hx
    simpa using h
  apply edgeworth_norm_iteratedFDeriv_power_le (contDiff_charFun (hM j))
    hρ.le (inv_nonneg.mpr hρ.le) _ n j le_rfl
  intro k _
  rcases k with _ | k
  · simpa [iteratedFDeriv_zero_apply] using ht
  · apply (hB₁ (k+1)).trans
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    exact one_le_pow₀ ((one_le_inv₀ hρ).2 hρ₁)

/-- PSE Theorem 9.11.
A polynomial frequency-volume factor does not affect convergence of
the Cramér-band derivative bound to zero. -/
theorem edgeworth_characteristic_power_derivative_cramer_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (p j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^p * (ρ^n * ((n : ℝ) * ρ⁻¹)^j)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one (p+j) (r := ρ)
    (by simpa only [abs_of_pos hρ] using hρ₁)
  refine (show Tendsto (fun n : ℕ => ρ⁻¹^j * ((n : ℝ)^(p+j) * ρ^n)) atTop (𝓝 0) from
    by simpa only [mul_zero] using h.const_mul (ρ⁻¹^j)).congr fun n => ?_
  simp only [mul_pow, pow_add]
  ring


end Hansen_PSE.Ch09.SmoothEdgeworth
