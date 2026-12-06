import Hansen_PSE.Ch09.LindebergAndMultivariate
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.TendstoInMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.LiminfLimsup

/-!
PSE Chapter 9, Part 2: Uniform Integrability and Convergence of Moments.

Formalizes the uniform integrability, maximum-order, lower semicontinuity, moment-convergence,
and expectation-equality results of Chapter 9 of Bruce E. Hansen's *Probability and Statistics
for Economists* (2022):

(1) `result_9_11_expectation_equality`: Result (9.11 expectation equality).
(2) `result_9_5_weak_law_uniform_integrability`: Result (9.5 weak law under uniform integrability).
(3) `theorem_9_6`: Theorem 9.6 (bounded `r`-th moments imply uniform integrability).
(4) `result_9_5_uniform_square_integrability`: Result (9.5 uniform square integrability and the
  Lindeberg condition).
(5) `theorem_9_7`: Theorem 9.7 (`n^{-1/r} max_{i < n} |X_i| →_p 0` under uniform integrability).
(6) `theorem_9_8`: Theorem 9.8 (lower semicontinuity of `∫⁻ ‖Z‖ₑ` under weak convergence).
(7) `theorem_9_9`: Theorem 9.9 (uniform integrability + weak convergence implies mean convergence).
(8) `theorem_9_10`: Theorem 9.10 (convergence of `s`-th moments for normalized triangular-array
  sums via Rademacher symmetrization and Marcinkiewicz-Zygmund).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Finset BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch09

open Hansen_PSE.Common

private lemma aestronglyMeasurable_tail_indicator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (M_nn : ℝ≥0) :
    AEStronglyMeasurable ({ω : Ω | M_nn ≤ ‖f ω‖₊}.indicator f) P := by
  have heq : {ω : Ω | M_nn ≤ ‖f ω‖₊}.indicator f =
      (fun x : ℝ => if (M_nn : ℝ) ≤ |x| then x else 0) ∘ f := by
    ext ω
    simp only [Function.comp_apply]
    by_cases h : ω ∈ {ω' : Ω | M_nn ≤ ‖f ω'‖₊}
    · have hr : (M_nn : ℝ) ≤ |f ω| := by exact_mod_cast h
      rw [Set.indicator_of_mem h]
      simp [hr]
    · have hr : ¬ (M_nn : ℝ) ≤ |f ω| := by exact_mod_cast h
      rw [Set.indicator_of_notMem h]
      simp [hr]
  rw [heq]
  exact ((Measurable.ite (measurableSet_le measurable_const measurable_id.abs)
    measurable_id measurable_const).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

/-! ### Section 9.11: Expectation Equality (Layer-Cake Formula) -/

/-- PSE Result (9.11 expectation equality).
Extended (`lintegral`) expectation equality for a.e.-nonnegative random variables:
`0 ≤ᵐ[P] X` implies `∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ∫⁻ u in Ioi 0, P {ω | u < X ω}`. -/
theorem result_9_11_expectation_equality_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hnn : 0 ≤ᵐ[P] X) (hm : AEMeasurable X P) :
    (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = ∫⁻ u in Ioi (0 : ℝ), P {ω | u < X ω} :=
  MeasureTheory.lintegral_eq_lintegral_meas_lt P hnn hm

/-- PSE Result (9.11 expectation equality).
Expectation equality `(9.16)`: if `0 ≤ᵐ[P] X` and `Integrable X P`, then both
`∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ∫⁻ u in Ioi 0, P {ω | u < X ω}` and
`∫ ω, X ω ∂P = ∫ u in Ioi 0, (P {ω | u < X ω}).toReal`. -/
theorem result_9_11_expectation_equality
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hnn : 0 ≤ᵐ[P] X) (hint : Integrable X P) :
    ((∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = ∫⁻ u in Ioi (0 : ℝ), P {ω | u < X ω}) ∧
      ((∫ ω, X ω ∂P) = ∫ u in Ioi (0 : ℝ), (P {ω | u < X ω}).toReal) := by
  refine ⟨MeasureTheory.lintegral_eq_lintegral_meas_lt P hnn hint.aemeasurable, ?_⟩
  simpa only [measureReal_def] using hint.integral_eq_integral_meas_lt hnn

/-- PSE Result (9.11 expectation equality).
Weak-inequality and `p`-th moment forms: for `0 ≤ᵐ[P] X` with `X`
a.e.-measurable, `∫⁻ ofReal X = ∫⁻_{Ioi 0} P{u ≤ X}`, and for every `p > 0`,
`∫⁻ ofReal (X ^ p) = ∫⁻_{Ioi 0} P{u < X} * ofReal (p * u ^ (p - 1))`, all in `[0, ∞]` without
assuming finiteness. -/
theorem result_9_11_expectation_equality_le_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hnn : 0 ≤ᵐ[P] X) (hm : AEMeasurable X P) :
    ((∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = ∫⁻ u in Ioi (0 : ℝ), P {ω | u ≤ X ω}) ∧
      ∀ p : ℝ, 0 < p →
        (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂P) =
          ∫⁻ u in Ioi (0 : ℝ), P {ω | u < X ω} * ENNReal.ofReal (p * u ^ (p - 1)) := by
  refine ⟨MeasureTheory.lintegral_eq_lintegral_meas_le P hnn hm, fun p hp => ?_⟩
  have hg_int : ∀ t > (0 : ℝ), IntervalIntegrable (fun u : ℝ => p * u ^ (p - 1)) volume 0 t :=
    fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
  have hg_nn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ p * t ^ (p - 1) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    exact mul_nonneg hp.le (Real.rpow_nonneg (le_of_lt ht) _)
  have key := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul P hnn hm hg_int hg_nn
  rw [← key]
  refine lintegral_congr_ae ?_
  filter_upwards [hnn] with ω hω
  congr 1
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have hp1 : p - 1 + 1 = p := by ring
  rw [hp1, Real.zero_rpow hp.ne', sub_zero]
  field_simp

/-! ### Section 9.5: Uniform Integrability and Weak Law -/

/-- PSE Result (9.5 weak law under uniform integrability).
Part (a): an identically distributed sequence `X : ℕ → Ω → ℝ` with `Integrable (X 0) P` is
uniformly integrable (`UniformIntegrable X 1 P`). -/
theorem result_9_5_weak_law_uniform_integrability_part1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    UniformIntegrable X 1 P :=
  ProbabilityTheory.MemLp.uniformIntegrable_of_identDistrib
    le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hint) hident

/-- PSE Result (9.5 weak law under uniform integrability).
Part (b): if `X : ℕ → Ω → ℝ` is mutually independent (`iIndepFun X P`) and uniformly integrable
(`UniformIntegrable X 1 P`), then the centered sample mean converges in probability to `0`:
`X̄_n - E[X̄_n] →_p 0` (`TendstoInMeasure`). -/
theorem result_9_5_weak_law_uniform_integrability_part2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hUI : UniformIntegrable X 1 P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) -
          ∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P)
      atTop (fun _ => (0 : ℝ)) := by
  let D : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) -
      ∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P
  have hX_int : ∀ i, Integrable (X i) P :=
    fun i => memLp_one_iff_integrable.mp (hUI.memLp i)
  -- First prove `L¹` convergence `∫ |D n| → 0`
  have hL1 : Tendsto (fun n => ∫ ω, |D n ω| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨M_nn, hM_spec⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top hε4
    set M : ℝ := (M_nn : ℝ)
    have hM_nonneg : 0 ≤ M := M_nn.coe_nonneg
    let truncBelow : ℝ → ℝ := fun x => if |x| < M then x else 0
    let truncAbove : ℝ → ℝ := fun x => if M ≤ |x| then x else 0
    have hmeas_below : Measurable truncBelow :=
      Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
        measurable_id measurable_const
    have hmeas_above : Measurable truncAbove :=
      Measurable.ite (measurableSet_le measurable_const measurable_id.abs)
        measurable_id measurable_const
    have hsplit_x : ∀ x : ℝ, x = truncBelow x + truncAbove x := by
      intro x
      dsimp [truncBelow, truncAbove]
      split_ifs with h1 h2
      · exfalso; linarith
      · ring
      · ring
      · exfalso; linarith
    let Y : ℕ → Ω → ℝ := fun i ω => truncBelow (X i ω)
    let W : ℕ → Ω → ℝ := fun i ω => truncAbove (X i ω)
    have hY_aem : ∀ i, AEStronglyMeasurable (Y i) P :=
      fun i => (hmeas_below.comp_aemeasurable (hUI.aestronglyMeasurable i).aemeasurable).aestronglyMeasurable
    have hW_aem : ∀ i, AEStronglyMeasurable (W i) P :=
      fun i => (hmeas_above.comp_aemeasurable (hUI.aestronglyMeasurable i).aemeasurable).aestronglyMeasurable
    have hY_bdd : ∀ i ω, |Y i ω| ≤ M := by
      intro i ω
      dsimp [Y, truncBelow]
      split_ifs with h
      · exact h.le
      · simp [hM_nonneg]
    have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i =>
      memLp_of_bounded (a := -M) (b := M)
        (ae_of_all P fun ω => abs_le.mp (hY_bdd i ω)) (hY_aem i) 2
    have hY_int : ∀ i, Integrable (Y i) P := fun i => (hY_L2 i).integrable one_le_two
    have hW_int : ∀ i, Integrable (W i) P := by
      intro i
      refine (hX_int i).abs.mono' (hW_aem i) (ae_of_all P fun ω => ?_)
      dsimp [W, truncAbove]
      split_ifs <;> simp
    have hW_tail : ∀ i, (∫ ω, |W i ω| ∂P) ≤ ε / 4 := by
      intro i
      have hind_eq : W i = {ω | M_nn ≤ ‖X i ω‖₊}.indicator (X i) := by
        ext ω
        dsimp [W, truncAbove]
        by_cases h : ω ∈ {ω' : Ω | M_nn ≤ ‖X i ω'‖₊}
        · have hr : M ≤ |X i ω| := by exact_mod_cast h
          rw [Set.indicator_of_mem h]
          simp [hr]
        · have hr : ¬ M ≤ |X i ω| := by exact_mod_cast h
          rw [Set.indicator_of_notMem h]
          simp [hr]
      have hlint : ENNReal.ofReal (∫ ω, |W i ω| ∂P) =
          eLpNorm ({ω | M_nn ≤ ‖X i ω‖₊}.indicator (X i)) 1 P := by
        rw [← hind_eq, eLpNorm_one_eq_lintegral_enorm (hW_aem i),
          ← ofReal_integral_norm_eq_lintegral_enorm (hW_int i)]
        simp [Real.norm_eq_abs]
      have hle := hM_spec i
      rw [← hlint] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hY_indep : iIndepFun Y P :=
      hindep.comp (fun _ => truncBelow) (fun _ => hmeas_below)
    have hY_var_le : ∀ i, Var[Y i; P] ≤ M ^ 2 := by
      intro i
      calc Var[Y i; P] ≤ ∫ ω, (Y i ω) ^ 2 ∂P :=
            variance_le_expectation_sq (hY_aem i)
        _ ≤ ∫ _ω, M ^ 2 ∂P := by
            refine integral_mono (hY_L2 i).integrable_sq (integrable_const _) fun ω => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd i ω) 2
        _ = M ^ 2 := by simp
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * M / ε) ^ 2)
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_gt : (2 * M / ε) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
    let DY : Ω → ℝ := fun ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - ∫ ω', Y i ω' ∂P)
    let DW : Ω → ℝ := fun ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (W i ω - ∫ ω', W i ω' ∂P)
    have hD_decomp : ∀ ω, D n ω = DY ω + DW ω := by
      intro ω
      have hmean_X : (∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((∫ ω', Y i ω' ∂P) + ∫ ω', W i ω' ∂P) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hX_int i]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hXYW : X i = fun ω' => Y i ω' + W i ω' := funext fun ω' => hsplit_x (X i ω')
        rw [hXYW, integral_add (hY_int i) (hW_int i)]
      dsimp [D, DY, DW]
      rw [hmean_X, ← mul_sub, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hsplit_x (X i ω)
      dsimp [Y, W]
      linarith
    have hDY_int : Integrable DY P :=
      (integrable_finsetSum _ fun i _ => (hY_int i).sub (integrable_const _)).const_mul _
    have hDW_int : Integrable DW P :=
      (integrable_finsetSum _ fun i _ => (hW_int i).sub (integrable_const _)).const_mul _
    have hDW_bound : (∫ ω, |DW ω| ∂P) ≤ ε / 2 := by
      have hpoint : ∀ ω, |DW ω| ≤
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|W i ω| + ∫ ω', |W i ω'| ∂P) := by
        intro ω
        dsimp [DW]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h1 : |W i ω - ∫ ω', W i ω' ∂P| ≤ |W i ω| + |∫ ω', W i ω' ∂P| := abs_sub _ _
        have h2 : |∫ ω', W i ω' ∂P| ≤ ∫ ω', |W i ω'| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (W i)
        linarith
      have hInt_term : ∀ i, Integrable (fun a => |W i a| + ∫ ω', |W i ω'| ∂P) P :=
        fun i => (hW_int i).abs.add (integrable_const _)
      have hInt_rhs : Integrable
          (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|W i ω| + ∫ ω', |W i ω'| ∂P)) P :=
        (integrable_finsetSum _ fun i _ => hInt_term i).const_mul _
      calc (∫ ω, |DW ω| ∂P)
          ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|W i ω| + ∫ ω', |W i ω'| ∂P) ∂P :=
            integral_mono hDW_int.abs hInt_rhs hpoint
        _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (2 * ∫ ω, |W i ω| ∂P) := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => hInt_term i]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_add (hW_int i).abs (integrable_const _), integral_const,
              probReal_univ, smul_eq_mul, one_mul]
            ring
        _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, (ε / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
              (inv_nonneg.mpr hn_pos.le)
            linarith [hW_tail i]
        _ = ε / 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
    have hDY_bound : (∫ ω, |DY ω| ∂P) < ε / 2 := by
      have hDY_L2 : MemLp DY 2 P :=
        (memLp_finsetSum _ fun i _ => (hY_L2 i).sub (memLp_const _)).const_mul _
      have hconv_sq : ConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ => u ^ 2) :=
        convexOn_pow 2
      have hjensen : (∫ ω, |DY ω| ∂P) ^ 2 ≤ ∫ ω, (DY ω) ^ 2 ∂P := by
        have h := ConvexOn.map_integral_le hconv_sq (continuous_pow 2).continuousOn isClosed_Ici
          (ae_of_all P fun ω => abs_nonneg (DY ω)) hDY_int.abs
          (by convert hDY_L2.integrable_sq using 1; ext x; exact sq_abs (DY x))
        simpa [sq_abs] using h
      have hDY_mean0 : (∫ ω, DY ω ∂P) = 0 := by
        have hInt_Ysub : ∀ i, Integrable (fun a => Y i a - ∫ ω', Y i ω' ∂P) P :=
          fun i => (hY_int i).sub (integrable_const _)
        dsimp [DY]
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hInt_Ysub i]
        have hz : ∀ i ∈ Finset.range n, (∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) ∂P) = 0 := by
          intro i _
          rw [integral_sub (hY_int i) (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul, sub_self]
        rw [Finset.sum_eq_zero hz, mul_zero]
      have hDY_var : (∫ ω, (DY ω) ^ 2 ∂P) = Var[DY; P] := by
        rw [variance_eq_integral hDY_L2.aemeasurable, hDY_mean0]
        simp
      have hDY_eq_Y : Var[DY; P] = (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, Var[Y i; P] := by
        let S_Y : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, Y i ω
        have hS_aem : AEStronglyMeasurable (fun ω => (n : ℝ)⁻¹ * S_Y ω) P := by
          have h1 : AEStronglyMeasurable (∑ i ∈ Finset.range n, Y i) P :=
            Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hY_aem i
          have h2 : (∑ i ∈ Finset.range n, Y i) = S_Y := by ext ω; simp [S_Y]
          rw [h2] at h1
          exact h1.const_mul _
        have hshift : DY = fun ω => ((n : ℝ)⁻¹ * S_Y ω) +
            (-(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω', Y i ω' ∂P) := by
          ext ω; dsimp [DY, S_Y]; rw [Finset.sum_sub_distrib]; ring
        have hsum_fn : S_Y = ∑ i ∈ Finset.range n, Y i := by
          ext ω; simp [S_Y]
        rw [hshift, variance_add_const hS_aem, variance_const_mul, hsum_fn,
          IndepFun.variance_sum (fun i _ => hY_L2 i)
            (fun i _ j _ hij => hY_indep.indepFun hij)]
      have hsq_lt : (∫ ω, |DY ω| ∂P) ^ 2 < (ε / 2) ^ 2 := by
        calc (∫ ω, |DY ω| ∂P) ^ 2
            ≤ Var[DY; P] := hjensen.trans_eq hDY_var
          _ = (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, Var[Y i; P] := hDY_eq_Y
          _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * M ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              calc (∑ i ∈ Finset.range n, Var[Y i; P])
                  ≤ ∑ _i ∈ Finset.range n, M ^ 2 := Finset.sum_le_sum fun i _ => hY_var_le i
                _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = M ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
          _ < (ε / 2) ^ 2 := by
              rw [div_lt_iff₀ hn_pos]
              have h1 := mul_lt_mul_of_pos_left hn_gt (sq_pos_of_pos (half_pos hε))
              have h2 : (ε / 2) ^ 2 * (2 * M / ε) ^ 2 = M ^ 2 := by
                field_simp [hε.ne']
              linarith
      have habs_lt : |∫ ω, |DY ω| ∂P| < |ε / 2| :=
        sq_lt_sq.mp hsq_lt
      rwa [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
        abs_of_pos (half_pos hε)] at habs_lt
    have hD_int : Integrable (D n) P := by
      refine (hDY_int.add hDW_int).congr (ae_of_all P fun ω => (hD_decomp ω).symm)
    have htri : (∫ ω, |D n ω| ∂P) ≤ (∫ ω, |DY ω| ∂P) + ∫ ω, |DW ω| ∂P := by
      rw [← integral_add hDY_int.abs hDW_int.abs]
      refine integral_mono hD_int.abs (hDY_int.abs.add hDW_int.abs) fun ω => ?_
      dsimp only
      rw [hD_decomp ω]
      exact abs_add_le _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    linarith
  -- Deduce `TendstoInMeasure` from `L¹` convergence via Markov's inequality
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hD_int : ∀ n, Integrable (D n) P := fun n =>
    ((integrable_finsetSum _ fun i _ => hX_int i).const_mul _).sub (integrable_const _)
  have hlim_r : Tendsto (fun n => ENNReal.ofReal ((∫ ω, |D n ω| ∂P) / ε)) atTop (𝓝 0) := by
    have h1 := hL1.div_const ε
    rw [zero_div] at h1
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_r
    (fun _ => zero_le) fun n => ?_
  simp only [sub_zero, Real.norm_eq_abs]
  have hmarkov := mul_meas_ge_le_lintegral₀
    (hD_int n).aestronglyMeasurable.enorm (ENNReal.ofReal ε)
  have hset_eq : {ω : Ω | ENNReal.ofReal ε ≤ ‖D n ω‖ₑ} = {ω : Ω | ε ≤ |D n ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  have hlint_eq : (∫⁻ ω, ‖D n ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, |D n ω| ∂P) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hD_int n)]
    simp [Real.norm_eq_abs]
  rw [hset_eq, hlint_eq] at hmarkov
  have hdiv : P {ω : Ω | ε ≤ |D n ω|} ≤
      ENNReal.ofReal (∫ ω, |D n ω| ∂P) / ENNReal.ofReal ε :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  exact hdiv.trans_eq (ENNReal.ofReal_div_of_pos hε).symm

/-- PSE Result (9.5 weak law under uniform integrability).
Combined statement: (a) i.i.d. integrable sequences are uniformly integrable, and (b) mutually
independent uniformly integrable sequences satisfy the heterogeneous WLLN `X̄_n - E[X̄_n] →_p 0`. -/
theorem result_9_5_weak_law_uniform_integrability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    (∀ X : ℕ → Ω → ℝ, Integrable (X 0) P → (∀ i, IdentDistrib (X i) (X 0) P P) →
      UniformIntegrable X 1 P) ∧
    (∀ X : ℕ → Ω → ℝ, iIndepFun X P → UniformIntegrable X 1 P →
      TendstoInMeasure P
        (fun (n : ℕ) ω =>
          (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) -
            ∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P)
        atTop (fun _ => (0 : ℝ))) :=
  ⟨fun _ => result_9_5_weak_law_uniform_integrability_part1,
    fun _ => result_9_5_weak_law_uniform_integrability_part2⟩

/-- PSE Result (9.5 weak law under uniform integrability).
Pairwise-independent version with `L¹` convergence: if
`X : ℕ → Ω → ℝ` is pairwise independent and uniformly integrable (`UniformIntegrable X 1 P`), then
`E|X̄_n - E[X̄_n]| → 0` and hence `X̄_n - E[X̄_n] →_p 0` (`TendstoInMeasure`). -/
theorem result_9_5_weak_law_uniform_integrability_part2_pairwise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hUI : UniformIntegrable X 1 P) :
    Tendsto (fun (n : ℕ) => ∫ ω, |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) -
        ∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P| ∂P) atTop (𝓝 0) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) -
          ∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P)
      atTop (fun _ => (0 : ℝ)) := by
  let D : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) -
      ∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P
  have hX_int : ∀ i, Integrable (X i) P :=
    fun i => memLp_one_iff_integrable.mp (hUI.memLp i)
  have hL1 : Tendsto (fun n => ∫ ω, |D n ω| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨M_nn, hM_spec⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top hε4
    set M : ℝ := (M_nn : ℝ)
    have hM_nonneg : 0 ≤ M := M_nn.coe_nonneg
    let truncBelow : ℝ → ℝ := fun x => if |x| < M then x else 0
    let truncAbove : ℝ → ℝ := fun x => if M ≤ |x| then x else 0
    have hmeas_below : Measurable truncBelow :=
      Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
        measurable_id measurable_const
    have hmeas_above : Measurable truncAbove :=
      Measurable.ite (measurableSet_le measurable_const measurable_id.abs)
        measurable_id measurable_const
    have hsplit_x : ∀ x : ℝ, x = truncBelow x + truncAbove x := by
      intro x
      dsimp [truncBelow, truncAbove]
      split_ifs with h1 h2
      · exfalso; linarith
      · ring
      · ring
      · exfalso; linarith
    let Y : ℕ → Ω → ℝ := fun i ω => truncBelow (X i ω)
    let W : ℕ → Ω → ℝ := fun i ω => truncAbove (X i ω)
    have hY_aem : ∀ i, AEStronglyMeasurable (Y i) P :=
      fun i => (hmeas_below.comp_aemeasurable (hUI.aestronglyMeasurable i).aemeasurable).aestronglyMeasurable
    have hW_aem : ∀ i, AEStronglyMeasurable (W i) P :=
      fun i => (hmeas_above.comp_aemeasurable (hUI.aestronglyMeasurable i).aemeasurable).aestronglyMeasurable
    have hY_bdd : ∀ i ω, |Y i ω| ≤ M := by
      intro i ω
      dsimp [Y, truncBelow]
      split_ifs with h
      · exact h.le
      · simp [hM_nonneg]
    have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i =>
      memLp_of_bounded (a := -M) (b := M)
        (ae_of_all P fun ω => abs_le.mp (hY_bdd i ω)) (hY_aem i) 2
    have hY_int : ∀ i, Integrable (Y i) P := fun i => (hY_L2 i).integrable one_le_two
    have hW_int : ∀ i, Integrable (W i) P := by
      intro i
      refine (hX_int i).abs.mono' (hW_aem i) (ae_of_all P fun ω => ?_)
      dsimp [W, truncAbove]
      split_ifs <;> simp
    have hW_tail : ∀ i, (∫ ω, |W i ω| ∂P) ≤ ε / 4 := by
      intro i
      have hind_eq : W i = {ω | M_nn ≤ ‖X i ω‖₊}.indicator (X i) := by
        ext ω
        dsimp [W, truncAbove]
        by_cases h : ω ∈ {ω' : Ω | M_nn ≤ ‖X i ω'‖₊}
        · have hr : M ≤ |X i ω| := by exact_mod_cast h
          rw [Set.indicator_of_mem h]
          simp [hr]
        · have hr : ¬ M ≤ |X i ω| := by exact_mod_cast h
          rw [Set.indicator_of_notMem h]
          simp [hr]
      have hlint : ENNReal.ofReal (∫ ω, |W i ω| ∂P) =
          eLpNorm ({ω | M_nn ≤ ‖X i ω‖₊}.indicator (X i)) 1 P := by
        rw [← hind_eq, eLpNorm_one_eq_lintegral_enorm (hW_aem i),
          ← ofReal_integral_norm_eq_lintegral_enorm (hW_int i)]
        simp [Real.norm_eq_abs]
      have hle := hM_spec i
      rw [← hlint] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hY_var_le : ∀ i, Var[Y i; P] ≤ M ^ 2 := by
      intro i
      calc Var[Y i; P] ≤ ∫ ω, (Y i ω) ^ 2 ∂P :=
            variance_le_expectation_sq (hY_aem i)
        _ ≤ ∫ _ω, M ^ 2 ∂P := by
            refine integral_mono (hY_L2 i).integrable_sq (integrable_const _) fun ω => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd i ω) 2
        _ = M ^ 2 := by simp
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * M / ε) ^ 2)
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_gt : (2 * M / ε) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
    let DY : Ω → ℝ := fun ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - ∫ ω', Y i ω' ∂P)
    let DW : Ω → ℝ := fun ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (W i ω - ∫ ω', W i ω' ∂P)
    have hD_decomp : ∀ ω, D n ω = DY ω + DW ω := by
      intro ω
      have hmean_X : (∫ ω', ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω') ∂P) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((∫ ω', Y i ω' ∂P) + ∫ ω', W i ω' ∂P) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hX_int i]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hXYW : X i = fun ω' => Y i ω' + W i ω' := funext fun ω' => hsplit_x (X i ω')
        rw [hXYW, integral_add (hY_int i) (hW_int i)]
      dsimp [D, DY, DW]
      rw [hmean_X, ← mul_sub, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hsplit_x (X i ω)
      dsimp [Y, W]
      linarith
    have hDY_int : Integrable DY P :=
      (integrable_finsetSum _ fun i _ => (hY_int i).sub (integrable_const _)).const_mul _
    have hDW_int : Integrable DW P :=
      (integrable_finsetSum _ fun i _ => (hW_int i).sub (integrable_const _)).const_mul _
    have hDW_bound : (∫ ω, |DW ω| ∂P) ≤ ε / 2 := by
      have hpoint : ∀ ω, |DW ω| ≤
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|W i ω| + ∫ ω', |W i ω'| ∂P) := by
        intro ω
        dsimp [DW]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h1 : |W i ω - ∫ ω', W i ω' ∂P| ≤ |W i ω| + |∫ ω', W i ω' ∂P| := abs_sub _ _
        have h2 : |∫ ω', W i ω' ∂P| ≤ ∫ ω', |W i ω'| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (W i)
        linarith
      have hInt_term : ∀ i, Integrable (fun a => |W i a| + ∫ ω', |W i ω'| ∂P) P :=
        fun i => (hW_int i).abs.add (integrable_const _)
      have hInt_rhs : Integrable
          (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|W i ω| + ∫ ω', |W i ω'| ∂P)) P :=
        (integrable_finsetSum _ fun i _ => hInt_term i).const_mul _
      calc (∫ ω, |DW ω| ∂P)
          ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|W i ω| + ∫ ω', |W i ω'| ∂P) ∂P :=
            integral_mono hDW_int.abs hInt_rhs hpoint
        _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (2 * ∫ ω, |W i ω| ∂P) := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => hInt_term i]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_add (hW_int i).abs (integrable_const _), integral_const,
              probReal_univ, smul_eq_mul, one_mul]
            ring
        _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, (ε / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
              (inv_nonneg.mpr hn_pos.le)
            linarith [hW_tail i]
        _ = ε / 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
    have hDY_bound : (∫ ω, |DY ω| ∂P) < ε / 2 := by
      have hDY_L2 : MemLp DY 2 P :=
        (memLp_finsetSum _ fun i _ => (hY_L2 i).sub (memLp_const _)).const_mul _
      have hconv_sq : ConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ => u ^ 2) :=
        convexOn_pow 2
      have hjensen : (∫ ω, |DY ω| ∂P) ^ 2 ≤ ∫ ω, (DY ω) ^ 2 ∂P := by
        have h := ConvexOn.map_integral_le hconv_sq (continuous_pow 2).continuousOn isClosed_Ici
          (ae_of_all P fun ω => abs_nonneg (DY ω)) hDY_int.abs
          (by convert hDY_L2.integrable_sq using 1; ext x; exact sq_abs (DY x))
        simpa [sq_abs] using h
      have hDY_mean0 : (∫ ω, DY ω ∂P) = 0 := by
        have hInt_Ysub : ∀ i, Integrable (fun a => Y i a - ∫ ω', Y i ω' ∂P) P :=
          fun i => (hY_int i).sub (integrable_const _)
        dsimp [DY]
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hInt_Ysub i]
        have hz : ∀ i ∈ Finset.range n, (∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) ∂P) = 0 := by
          intro i _
          rw [integral_sub (hY_int i) (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul, sub_self]
        rw [Finset.sum_eq_zero hz, mul_zero]
      have hDY_var : (∫ ω, (DY ω) ^ 2 ∂P) = Var[DY; P] := by
        rw [variance_eq_integral hDY_L2.aemeasurable, hDY_mean0]
        simp
      have hDY_eq_Y : Var[DY; P] = (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, Var[Y i; P] := by
        let S_Y : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, Y i ω
        have hS_aem : AEStronglyMeasurable (fun ω => (n : ℝ)⁻¹ * S_Y ω) P := by
          have h1 : AEStronglyMeasurable (∑ i ∈ Finset.range n, Y i) P :=
            Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hY_aem i
          have h2 : (∑ i ∈ Finset.range n, Y i) = S_Y := by ext ω; simp [S_Y]
          rw [h2] at h1
          exact h1.const_mul _
        have hshift : DY = fun ω => ((n : ℝ)⁻¹ * S_Y ω) +
            (-(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω', Y i ω' ∂P) := by
          ext ω; dsimp [DY, S_Y]; rw [Finset.sum_sub_distrib]; ring
        have hsum_fn : S_Y = ∑ i ∈ Finset.range n, Y i := by
          ext ω; simp [S_Y]
        rw [hshift, variance_add_const hS_aem, variance_const_mul, hsum_fn,
          IndepFun.variance_sum (fun i _ => hY_L2 i)
            (fun i _ j _ hij => (hindep hij).comp hmeas_below hmeas_below)]
      have hsq_lt : (∫ ω, |DY ω| ∂P) ^ 2 < (ε / 2) ^ 2 := by
        calc (∫ ω, |DY ω| ∂P) ^ 2
            ≤ Var[DY; P] := hjensen.trans_eq hDY_var
          _ = (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, Var[Y i; P] := hDY_eq_Y
          _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * M ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              calc (∑ i ∈ Finset.range n, Var[Y i; P])
                  ≤ ∑ _i ∈ Finset.range n, M ^ 2 := Finset.sum_le_sum fun i _ => hY_var_le i
                _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = M ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
          _ < (ε / 2) ^ 2 := by
              rw [div_lt_iff₀ hn_pos]
              have h1 := mul_lt_mul_of_pos_left hn_gt (sq_pos_of_pos (half_pos hε))
              have h2 : (ε / 2) ^ 2 * (2 * M / ε) ^ 2 = M ^ 2 := by
                field_simp [hε.ne']
              linarith
      have habs_lt : |∫ ω, |DY ω| ∂P| < |ε / 2| :=
        sq_lt_sq.mp hsq_lt
      rwa [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
        abs_of_pos (half_pos hε)] at habs_lt
    have hD_int : Integrable (D n) P := by
      refine (hDY_int.add hDW_int).congr (ae_of_all P fun ω => (hD_decomp ω).symm)
    have htri : (∫ ω, |D n ω| ∂P) ≤ (∫ ω, |DY ω| ∂P) + ∫ ω, |DW ω| ∂P := by
      rw [← integral_add hDY_int.abs hDW_int.abs]
      refine integral_mono hD_int.abs (hDY_int.abs.add hDW_int.abs) fun ω => ?_
      dsimp only
      rw [hD_decomp ω]
      exact abs_add_le _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    linarith
  refine ⟨hL1, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hD_int : ∀ n, Integrable (D n) P := fun n =>
    ((integrable_finsetSum _ fun i _ => hX_int i).const_mul _).sub (integrable_const _)
  have hlim_r : Tendsto (fun n => ENNReal.ofReal ((∫ ω, |D n ω| ∂P) / ε)) atTop (𝓝 0) := by
    have h1 := hL1.div_const ε
    rw [zero_div] at h1
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_r
    (fun _ => zero_le) fun n => ?_
  simp only [sub_zero, Real.norm_eq_abs]
  have hmarkov := mul_meas_ge_le_lintegral₀
    (hD_int n).aestronglyMeasurable.enorm (ENNReal.ofReal ε)
  have hset_eq : {ω : Ω | ENNReal.ofReal ε ≤ ‖D n ω‖ₑ} = {ω : Ω | ε ≤ |D n ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  have hlint_eq : (∫⁻ ω, ‖D n ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, |D n ω| ∂P) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hD_int n)]
    simp [Real.norm_eq_abs]
  rw [hset_eq, hlint_eq] at hmarkov
  have hdiv : P {ω : Ω | ε ≤ |D n ω|} ≤
      ENNReal.ofReal (∫ ω, |D n ω| ∂P) / ENNReal.ofReal ε :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  exact hdiv.trans_eq (ENNReal.ofReal_div_of_pos hε).symm

/-- PSE Theorem 9.6.
Bounded `r`-th absolute moments (`r > 1`) imply uniform integrability: if `∀ n, MemLp (Z n) r P`
and `∀ n, ∫ |Z n|^r ∂P ≤ C`, then `UniformIntegrable Z 1 P`. -/
theorem theorem_9_6
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {r C : ℝ}
    (hr : 1 < r)
    (hLp : ∀ n, MemLp (Z n) (ENNReal.ofReal r) P)
    (hC : ∀ n, (∫ ω, |Z n ω| ^ r ∂P) ≤ C) :
    UniformIntegrable Z 1 P := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hInt_r : ∀ n, Integrable (fun ω => |Z n ω| ^ r) P := by
    intro n
    have h := (hLp n).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr_pos.le] at h
    simpa only [Real.norm_eq_abs] using h
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hLp n).aestronglyMeasurable) ?_
  intro ε hε
  set ε_r : ℝ := (min ε 1).toReal
  have hε_r_pos : 0 < ε_r :=
    ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
  set C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  set M_val : ℝ := max 1 ((C' / ε_r) ^ ((r - 1)⁻¹))
  have hM_ge1 : 1 ≤ M_val := le_max_left _ _
  have hM_pos : 0 < M_val := lt_of_lt_of_le zero_lt_one hM_ge1
  let M_nn : ℝ≥0 := ⟨M_val, hM_pos.le⟩
  refine ⟨M_nn, fun n => ?_⟩
  have hdom : Integrable (fun ω => M_val ^ (1 - r) * |Z n ω| ^ r) P :=
    (hInt_r n).const_mul _
  have hind_le : ∀ ω, ‖({ω' : Ω | M_nn ≤ ‖Z n ω'‖₊}.indicator (Z n) ω)‖ₑ ≤
      ENNReal.ofReal (M_val ^ (1 - r) * |Z n ω| ^ r) := by
    intro ω
    by_cases hω : ω ∈ {ω' : Ω | M_nn ≤ ‖Z n ω'‖₊}
    · rw [Set.indicator_of_mem hω, ← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge : M_val ≤ |Z n ω| := by exact_mod_cast hω
      have hz_pos : 0 < |Z n ω| := lt_of_lt_of_le hM_pos hge
      have hdiv : 1 ≤ |Z n ω| / M_val := (one_le_div hM_pos).mpr hge
      have hrpow : 1 ≤ (|Z n ω| / M_val) ^ (r - 1) := Real.one_le_rpow hdiv (by linarith)
      calc |Z n ω| = |Z n ω| * 1 := (mul_one _).symm
        _ ≤ |Z n ω| * (|Z n ω| / M_val) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left hrpow hz_pos.le
        _ = M_val ^ (1 - r) * |Z n ω| ^ r := by
            rw [div_eq_mul_inv, Real.mul_rpow hz_pos.le (inv_nonneg.mpr hM_pos.le),
              Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le,
              show -(r - 1) = 1 - r from by ring, ← mul_assoc]
            have hz1 : |Z n ω| * |Z n ω| ^ (r - 1) = |Z n ω| ^ r := by
              nth_rw 1 [← Real.rpow_one |Z n ω|]
              rw [← Real.rpow_add hz_pos]
              congr 1; ring
            rw [hz1, mul_comm]
    · rw [Set.indicator_of_notMem hω, enorm_zero]
      exact zero_le
  calc eLpNorm ({ω' : Ω | M_nn ≤ ‖Z n ω'‖₊}.indicator (Z n)) 1 P
      = ∫⁻ ω, ‖({ω' : Ω | M_nn ≤ ‖Z n ω'‖₊}.indicator (Z n) ω)‖ₑ ∂P :=
        eLpNorm_one_eq_lintegral_enorm
          (aestronglyMeasurable_tail_indicator (hLp n).aestronglyMeasurable M_nn)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (M_val ^ (1 - r) * |Z n ω| ^ r) ∂P :=
        lintegral_mono hind_le
    _ = ENNReal.ofReal (∫ ω, M_val ^ (1 - r) * |Z n ω| ^ r ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hdom (ae_of_all P fun _ => by positivity)).symm
    _ ≤ ENNReal.ofReal ε_r := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        have h1 : M_val ^ (1 - r) * (∫ ω, |Z n ω| ^ r ∂P) ≤ M_val ^ (1 - r) * C' :=
          mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (by positivity)
        rcases eq_or_lt_of_le hC'_nn with hC0 | hC_pos
        · rw [← hC0, mul_zero] at h1
          exact h1.trans hε_r_pos.le
        · have hM_lo : (C' / ε_r) ^ ((r - 1)⁻¹) ≤ M_val := le_max_right _ _
          have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
          have hpow := Real.rpow_le_rpow (by positivity) hM_lo hr1_pos.le
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr1_pos.ne', Real.rpow_one,
            div_le_iff₀ hε_r_pos] at hpow
          have hinv : M_val ^ (1 - r) * C' ≤ ε_r := by
            rw [show 1 - r = -(r - 1) from by ring, Real.rpow_neg hM_pos.le]
            exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)).mpr (by linarith)
          exact h1.trans hinv
    _ = min ε 1 := ENNReal.ofReal_toReal (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
    _ ≤ ε := min_le_left ε 1

/-- PSE Result (9.5 uniform square integrability and the Lindeberg condition).
Extended-real (`ℝ≥0∞`) `limsup` formulation (which requires no separate bounded-above guard because
`ℝ≥0∞` is a `CompleteLinearOrder`): if `X n : Fin n → Ω n → ℝ` are mean-zero `L²` array rows with
`lim_{M → ∞} limsup_{n → ∞} ⨆_{i < n} ENNReal.ofReal E[X_{n,i}² 1{X_{n,i}² > M}] = 0` and
`(n : ℝ)⁻¹ * ∑_{i < n} Var[X_{n,i}] ≥ δ > 0` (eventually), then Lindeberg's condition `(9.1)` holds. -/
theorem result_9_5_uniform_square_integrability_ennreal
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n : ℕ, Fin n → Ω n → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (husi : Tendsto (fun M : ℝ => Filter.limsup (fun n : ℕ =>
      ⨆ i : Fin n, ENNReal.ofReal (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n))) atTop)
      atTop (𝓝 0))
    (hvar_lb : ∀ᶠ n : ℕ in atTop, δ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Var[X n i; P n]) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (∑ j : Fin n, Var[X n j; P n])⁻¹ *
        ∑ i : Fin n, ∫ ω in {ω | ε * (∑ j : Fin n, Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  have hηδ : 0 < η * δ / 2 := by positivity
  have hηδ_enn : (0 : ℝ≥0∞) < ENNReal.ofReal (η * δ / 2) := ENNReal.ofReal_pos.mpr hηδ
  have hev_M := husi.eventually (Iio_mem_nhds hηδ_enn)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_M
  set M : ℝ := max M₀ 1
  have hls_lt : Filter.limsup (fun n : ℕ =>
      ⨆ i : Fin n, ENNReal.ofReal (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)))
        atTop < ENNReal.ofReal (η * δ / 2) :=
    hM₀ M (le_max_left M₀ 1)
  have hev_n1 := eventually_lt_of_limsup_lt hls_lt
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M / (ε * δ))
  filter_upwards [eventually_ge_atTop (max N₁ 1), hvar_lb, hev_n1] with n hn_ge hvar_n hmax_n
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_N1 : M / (ε * δ) < (n : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left N₁ 1).trans hn_ge))
  set σ2 := ∑ j : Fin n, Var[X n j; P n]
  have hσ2_ge : (n : ℝ) * δ ≤ σ2 := by
    have hmul := mul_le_mul_of_nonneg_left hvar_n hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    linarith
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (mul_pos hn_pos hδ) hσ2_ge
  have hM_lt : M < ε * σ2 := by
    have h1 : M < (n : ℝ) * (ε * δ) := (div_lt_iff₀ (mul_pos hε hδ)).mp hn_N1
    nlinarith
  have hnn_lhs : 0 ≤ σ2⁻¹ * ∑ i : Fin n,
      ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n) :=
    mul_nonneg (inv_nonneg.mpr hσ2_pos.le)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_lhs]
  have hterm_le : ∀ i : Fin n,
      (∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) ≤ η * δ / 2 := by
    intro i
    have hsub : {ω : Ω n | ε * σ2 ≤ (X n i ω) ^ 2} ⊆ {ω : Ω n | M < (X n i ω) ^ 2} :=
      fun ω hω => lt_of_lt_of_le hM_lt hω
    have hmono := setIntegral_mono_set (hL2 n i).integrable_sq.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)
    have hi_enn : ENNReal.ofReal (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) <
        ENNReal.ofReal (η * δ / 2) :=
      (le_iSup (fun k : Fin n => ENNReal.ofReal
        (∫ ω in {ω | M < (X n k ω) ^ 2}, (X n k ω) ^ 2 ∂(P n))) i).trans_lt hmax_n
    exact hmono.trans ((ENNReal.ofReal_lt_ofReal_iff hηδ).mp hi_enn).le
  have hsum_le : σ2⁻¹ * (∑ i : Fin n,
      ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) ≤
      σ2⁻¹ * ((n : ℝ) * (η * δ / 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hσ2_pos.le)
    calc (∑ i : Fin n, ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n))
        ≤ ∑ _i : Fin n, (η * δ / 2) := Finset.sum_le_sum fun i _ => hterm_le i
      _ = (n : ℝ) * (η * δ / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hfinal : σ2⁻¹ * ((n : ℝ) * (η * δ / 2)) ≤ η / 2 := by
    have h1 : σ2⁻¹ ≤ ((n : ℝ) * δ)⁻¹ := inv_anti₀ (mul_pos hn_pos hδ) hσ2_ge
    calc σ2⁻¹ * ((n : ℝ) * (η * δ / 2))
        ≤ ((n : ℝ) * δ)⁻¹ * ((n : ℝ) * (η * δ / 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = η / 2 := by field_simp [hn_pos.ne', hδ.ne']
  have _ := hmean
  linarith

/-- PSE Result (9.5 uniform square integrability and the Lindeberg condition).
Real-valued `limsup` formulation: if `X n : Fin n → Ω n → ℝ` are mean-zero `L²` array rows satisfying
`lim_{M → ∞} limsup_{n → ∞} ⨆_{i < n} E[X_{n,i}² 1{X_{n,i}² > M}] = 0` (together with the standard
Mathlib finiteness guard `IsBoundedUnder (· ≤ ·) atTop` at some threshold `M_bdd` excluding the `ℝ`
`sInf ∅ = 0` junk value) and `(n : ℝ)⁻¹ * ∑_{i < n} Var[X_{n,i}] ≥ δ > 0` (eventually), then
Lindeberg's condition `(9.1)` holds. -/
theorem result_9_5_uniform_square_integrability
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n : ℕ, Fin n → Ω n → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hbdd : ∃ M_bdd : ℝ, IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      ⨆ i : Fin n, ∫ ω in {ω | M_bdd < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)))
    (husi : Tendsto (fun M : ℝ => Filter.limsup (fun n : ℕ =>
      ⨆ i : Fin n, ∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) atTop)
      atTop (𝓝 0))
    (hvar_lb : ∀ᶠ n : ℕ in atTop, δ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Var[X n i; P n]) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (∑ j : Fin n, Var[X n j; P n])⁻¹ *
        ∑ i : Fin n, ∫ ω in {ω | ε * (∑ j : Fin n, Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
  obtain ⟨M_bdd, B_bdd, hB_ev⟩ := hbdd
  refine result_9_5_uniform_square_integrability_ennreal hδ hL2 hmean ?_ hvar_lb
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set ε_r : ℝ := (min ε 1).toReal
  have hε_pos : 0 < ε_r :=
    ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (husi.eventually (Iio_mem_nhds hε_pos))
  filter_upwards [eventually_ge_atTop (max M₁ M_bdd)] with M hM
  have hM_ge1 : M₁ ≤ M := (le_max_left M₁ M_bdd).trans hM
  have hM_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      ⨆ i : Fin n, ∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) := by
    refine ⟨max B_bdd 0, eventually_map.mpr ?_⟩
    filter_upwards [eventually_map.mp hB_ev] with n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
      refine (ciSup_mono (Finite.bddAbove_range _) fun i => ?_).trans (hn.trans (le_max_left _ _))
      have hsub : {ω : Ω n | M < (X n i ω) ^ 2} ⊆ {ω : Ω n | M_bdd < (X n i ω) ^ 2} :=
        fun ω hω => lt_of_le_of_lt ((le_max_right M₁ M_bdd).trans hM) hω
      exact setIntegral_mono_set (hL2 n i).integrable_sq.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)
  have hev_lt := eventually_lt_of_limsup_lt (hM₁ M hM_ge1) hM_bdd
  have hls_le : Filter.limsup (fun n : ℕ =>
      ⨆ i : Fin n, ENNReal.ofReal (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)))
        atTop ≤ ENNReal.ofReal ε_r := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hev_lt] with n hn
    refine iSup_le fun i => ENNReal.ofReal_le_ofReal ?_
    have hi_le : (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) ≤
        ⨆ k : Fin n, ∫ ω in {ω | M < (X n k ω) ^ 2}, (X n k ω) ^ 2 ∂(P n) :=
      le_ciSup (f := fun k : Fin n => ∫ ω in {ω | M < (X n k ω) ^ 2}, (X n k ω) ^ 2 ∂(P n))
        (Finite.bddAbove_range _) i
    exact hi_le.trans hn.le
  exact hls_le.trans ((ENNReal.ofReal_toReal
    (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne).le.trans (min_le_left ε 1))

/-! ### Section 9.6: Maximum of Uniformly Integrable Variables -/

/-- PSE Theorem 9.7.
If `r > 0` and `fun i ω => |X i ω| ^ r` is uniformly integrable (`UniformIntegrable ... 1 P`,
with no independence assumption), then `n^{-1/r} max_{i < n} |X_i| →_p 0` (`TendstoInMeasure`). -/
theorem theorem_9_7
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hUI : UniformIntegrable (fun i ω => |X i ω| ^ r) 1 P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
  let Y : ℕ → Ω → ℝ := fun i ω => |X i ω| ^ r
  have _hY_int : ∀ i, Integrable (Y i) P :=
    fun i => memLp_one_iff_integrable.mp (hUI.memLp i)
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  set ε_r : ℝ := (min ε 1).toReal
  have hε_r_pos : 0 < ε_r :=
    ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
  have hδr_pos : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
  obtain ⟨M_nn, hM_spec⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top
    (ENNReal.ofReal_pos.mpr (mul_pos hε_r_pos hδr_pos))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M_nn : ℝ) / δ ^ r)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_M : (M_nn : ℝ) < (n : ℝ) * δ ^ r := by
    have hgt : (M_nn : ℝ) / δ ^ r < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
    rwa [div_lt_iff₀ hδr_pos] at hgt
  -- Inclusion of maximum event into finite union over `i ∈ range n`
  have hsub_union : {ω : Ω | δ ≤ ‖(n : ℝ) ^ (-(1 / r)) *
      ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ) - 0‖} ⊆
      ⋃ i ∈ Finset.range n, {ω : Ω | (n : ℝ) * δ ^ r ≤ Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_of_nonneg (NNReal.coe_nonneg _)] at hω
    have hsup_ge : δ * (n : ℝ) ^ (1 / r) ≤
        ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hω (Real.rpow_nonneg hn_pos.le (1 / r))
      rw [mul_comm ((n : ℝ) ^ (-(1 / r))) _, mul_assoc, ← Real.rpow_add hn_pos,
        neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul
    -- Choose `i ∈ range n` achieving the `Finset.sup` on the nonempty finset `range n`
    have hne_range : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup (Finset.range n) hne_range
      (fun j => ‖X j ω‖₊)
    rw [hi_eq] at hsup_ge
    change δ * (n : ℝ) ^ (1 / r) ≤ |X i ω| at hsup_ge
    have hrpow := Real.rpow_le_rpow (by positivity) hsup_ge hr.le
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one, mul_comm] at hrpow
    exact Set.mem_biUnion hi_mem hrpow
  -- Bound each summand by `eLpNorm` of tail indicator via Markov
  have hterm_le : ∀ i ∈ Finset.range n,
      P {ω : Ω | (n : ℝ) * δ ^ r ≤ Y i ω} ≤
        ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r) := by
    intro i _
    have hnd_pos : 0 < (n : ℝ) * δ ^ r := mul_pos hn_pos hδr_pos
    let ind_i : Ω → ℝ := {ω : Ω | M_nn ≤ ‖Y i ω‖₊}.indicator (Y i)
    have hind_aem : AEStronglyMeasurable ind_i P :=
      aestronglyMeasurable_tail_indicator (hUI.aestronglyMeasurable i) M_nn
    have hsub_ind : {ω : Ω | (n : ℝ) * δ ^ r ≤ Y i ω} ⊆
        {ω : Ω | ENNReal.ofReal ((n : ℝ) * δ ^ r) ≤ ‖ind_i ω‖ₑ} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hY_nn : 0 ≤ Y i ω := Real.rpow_nonneg (abs_nonneg _) r
      have hM_mem : ω ∈ {ω' : Ω | M_nn ≤ ‖Y i ω'‖₊} := by
        show M_nn ≤ ‖Y i ω‖₊
        exact_mod_cast (show (M_nn : ℝ) ≤ |Y i ω| by
          rw [abs_of_nonneg hY_nn]; exact hn_M.le.trans hω)
      dsimp [ind_i]
      rw [Set.indicator_of_mem hM_mem, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg hY_nn]
      exact ENNReal.ofReal_le_ofReal hω
    have hmarkov := mul_meas_ge_le_lintegral₀ hind_aem.enorm (ENNReal.ofReal ((n : ℝ) * δ ^ r))
    rw [← eLpNorm_one_eq_lintegral_enorm hind_aem, mul_comm] at hmarkov
    have h1 : P {ω : Ω | (n : ℝ) * δ ^ r ≤ Y i ω} * ENNReal.ofReal ((n : ℝ) * δ ^ r) ≤
        ENNReal.ofReal (ε_r * δ ^ r) :=
      (mul_le_mul_of_nonneg_right (measure_mono hsub_ind) zero_le).trans
        (hmarkov.trans (hM_spec i))
    exact (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hnd_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr h1
  calc P {ω : Ω | δ ≤ ‖(n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ) - 0‖}
      ≤ P (⋃ i ∈ Finset.range n, {ω : Ω | (n : ℝ) * δ ^ r ≤ Y i ω}) :=
        measure_mono hsub_union
    _ ≤ ∑ i ∈ Finset.range n, P {ω : Ω | (n : ℝ) * δ ^ r ≤ Y i ω} :=
        measure_biUnion_finset_le (Finset.range n) _
    _ ≤ ∑ _i ∈ Finset.range n,
          (ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r)) :=
        Finset.sum_le_sum hterm_le
    _ = ENNReal.ofReal ε_r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_div_of_pos (mul_pos hn_pos hδr_pos),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        field_simp [hn_pos.ne', hδr_pos.ne']
    _ = min ε 1 := ENNReal.ofReal_toReal (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
    _ ≤ ε := min_le_left ε 1

/-! ### Section 9.7: Semicontinuity and Convergence of Moments -/

/-- PSE Theorem 9.8.
Lower semicontinuity of expected norm under convergence in distribution: if `Z_n →_d Z₀` in a
Borel normed group `E` (such as `ℝ` or `EuclideanSpace ℝ (Fin k)`) and `∀ n, ∫⁻ ‖Z_n‖ₑ ∂(P n) ≤ C`
then `∫⁻ ‖Z₀‖ₑ ∂P' ≤ C`. The `liminf ≤ C` form is `theorem_9_8_liminf`. -/
theorem theorem_9_8
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ω n → E} {Z₀ : Ω' → E} {C : ℝ≥0∞}
    (hZ : TendstoInDistribution Z atTop Z₀ P P')
    (hC : ∀ n, (∫⁻ ω, ‖Z n ω‖ₑ ∂(P n)) ≤ C) :
    (∫⁻ ω', ‖Z₀ ω'‖ₑ ∂P') ≤ C := by
  let μs : ℕ → ProbabilityMeasure E :=
    fun n => ⟨(P n).map (Z n), isProbabilityMeasure_map_of_aemeasurable (hZ.forall_aemeasurable n)⟩
  let μ₀ : ProbabilityMeasure E :=
    ⟨P'.map Z₀, isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable_limit⟩
  have hopens : ∀ G : Set E, IsOpen G →
      (μ₀ : Measure E) G ≤ Filter.liminf (fun n => (μs n : Measure E) G) atTop :=
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hZ.tendsto hG
  have hlsc := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun x : E => ‖x‖) continuous_norm norm_nonneg hopens
  have hf_enorm : Measurable (fun x : E => ENNReal.ofReal ‖x‖) :=
    ENNReal.measurable_ofReal.comp measurable_norm
  have hmap0 : (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂(μ₀ : Measure E)) = ∫⁻ ω', ‖Z₀ ω'‖ₑ ∂P' := by
    change (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂(P'.map Z₀)) = _
    rw [lintegral_map' hf_enorm.aemeasurable hZ.aemeasurable_limit]
    simp_rw [ofReal_norm]
  have hmap_n : ∀ n, (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂(μs n : Measure E)) =
      ∫⁻ ω, ‖Z n ω‖ₑ ∂(P n) := by
    intro n
    change (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂((P n).map (Z n))) = _
    rw [lintegral_map' hf_enorm.aemeasurable (hZ.forall_aemeasurable n)]
    simp_rw [ofReal_norm]
  rw [hmap0] at hlsc
  simp_rw [hmap_n] at hlsc
  exact hlsc.trans ((liminf_le_liminf (Eventually.of_forall hC)).trans (by simp))

/-- PSE Theorem 9.8.
`liminf` form: if `Z_n →_d Z₀` in a Borel normed group `E` and
`liminf_{n → ∞} ∫⁻ ‖Z_n‖ₑ ∂(P n) ≤ C`, then `∫⁻ ‖Z₀‖ₑ ∂P' ≤ C`. -/
theorem theorem_9_8_liminf
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ω n → E} {Z₀ : Ω' → E} {C : ℝ≥0∞}
    (hZ : TendstoInDistribution Z atTop Z₀ P P')
    (hC : Filter.liminf (fun n => ∫⁻ ω, ‖Z n ω‖ₑ ∂(P n)) atTop ≤ C) :
    (∫⁻ ω', ‖Z₀ ω'‖ₑ ∂P') ≤ C := by
  let μs : ℕ → ProbabilityMeasure E :=
    fun n => ⟨(P n).map (Z n), isProbabilityMeasure_map_of_aemeasurable (hZ.forall_aemeasurable n)⟩
  let μ₀ : ProbabilityMeasure E :=
    ⟨P'.map Z₀, isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable_limit⟩
  have hopens : ∀ G : Set E, IsOpen G →
      (μ₀ : Measure E) G ≤ Filter.liminf (fun n => (μs n : Measure E) G) atTop :=
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hZ.tendsto hG
  have hlsc := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun x : E => ‖x‖) continuous_norm norm_nonneg hopens
  have hf_enorm : Measurable (fun x : E => ENNReal.ofReal ‖x‖) :=
    ENNReal.measurable_ofReal.comp measurable_norm
  have hmap0 : (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂(μ₀ : Measure E)) = ∫⁻ ω', ‖Z₀ ω'‖ₑ ∂P' := by
    change (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂(P'.map Z₀)) = _
    rw [lintegral_map' hf_enorm.aemeasurable hZ.aemeasurable_limit]
    simp_rw [ofReal_norm]
  have hmap_n : ∀ n, (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂(μs n : Measure E)) =
      ∫⁻ ω, ‖Z n ω‖ₑ ∂(P n) := by
    intro n
    change (∫⁻ x : E, ENNReal.ofReal ‖x‖ ∂((P n).map (Z n))) = _
    rw [lintegral_map' hf_enorm.aemeasurable (hZ.forall_aemeasurable n)]
    simp_rw [ofReal_norm]
  rw [hmap0] at hlsc
  simp_rw [hmap_n] at hlsc
  exact hlsc.trans hC

/-- PSE Theorem 9.9.
Uniform integrability + convergence in distribution implies integrability of the limit and
convergence of expectations (allowing row-specific probability spaces `(Ω n, P n)`): if
`Z_n →_d Z₀`, `∀ n, Integrable (Z n) (P n)`, and `∀ ε > 0, ∃ M, ∀ n, ∫_{|Z_n| > M} |Z_n| ≤ ε`,
then `Integrable Z₀ P' ∧ ∫ Z_n → ∫ Z₀`. -/
theorem theorem_9_9
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ P P')
    (hint : ∀ n, Integrable (Z n) (P n))
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
      ∀ n, (∫ ω in {ω | M < |Z n ω|}, |Z n ω| ∂(P n)) ≤ ε) :
    Integrable Z₀ P' ∧
      Tendsto (fun n => ∫ ω, Z n ω ∂(P n)) atTop (𝓝 (∫ ω', Z₀ ω' ∂P')) := by
  -- Step 1: Uniform `L¹` bound via `ε = 1` and `theorem_9_8` gives `Integrable Z₀ P'`
  obtain ⟨M₀, hM₀⟩ := hUI 1 zero_lt_one
  set K₀ : ℝ := max M₀ 0 + 1
  have hK₀_pos : 0 < K₀ := by positivity
  have hL1_unif : ∀ n, (∫⁻ ω, ‖Z n ω‖ₑ ∂(P n)) ≤ ENNReal.ofReal (K₀ + 1) := by
    intro n
    let tail_n : Ω n → ℝ := fun ω => if M₀ < |Z n ω| then |Z n ω| else 0
    have htail_meas : AEStronglyMeasurable tail_n (P n) :=
      ((Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
        measurable_id.abs measurable_const).comp_aemeasurable
          (hint n).aemeasurable).aestronglyMeasurable
    have htail_int : Integrable tail_n (P n) := by
      refine (hint n).abs.mono' htail_meas (ae_of_all _ fun ω => ?_)
      dsimp [tail_n]
      split_ifs <;> simp
    have htail_val : (∫ ω, tail_n ω ∂(P n)) = ∫ ω in {ω | M₀ < |Z n ω|}, |Z n ω| ∂(P n) := by
      have hind : tail_n = {ω | M₀ < |Z n ω|}.indicator (fun ω => |Z n ω|) := by
        ext ω; dsimp [tail_n]; split_ifs with h <;> simp [h]
      -- Use `integral_indicator` on `Z₀`? Wait: `Z n` is only `AEStronglyMeasurable`, so replace by mk!
      let g := (hint n).aestronglyMeasurable.mk (Z n)
      have hg_ae : Z n =ᵐ[P n] g := (hint n).aestronglyMeasurable.ae_eq_mk
      have hset_ae : ({ω | M₀ < |Z n ω|} : Set (Ω n)) =ᵐ[P n] {ω | M₀ < |g ω|} :=
        hg_ae.mono fun ω hω => propext (by simp [hω])
      have hind_g : tail_n =ᵐ[P n] {ω | M₀ < |g ω|}.indicator (fun ω => |g ω|) := by
        filter_upwards [hg_ae] with ω hω
        dsimp [tail_n]
        rw [hω]
        by_cases h : M₀ < |g ω| <;> simp [h]
      have hm_set_g : MeasurableSet {ω : Ω n | M₀ < |g ω|} :=
        measurableSet_lt measurable_const
          (hint n).aestronglyMeasurable.stronglyMeasurable_mk.measurable.abs
      rw [integral_congr_ae hind_g, integral_indicator hm_set_g,
        setIntegral_congr_set hset_ae.symm]
      exact integral_congr_ae (ae_restrict_of_ae (hg_ae.symm.mono fun _ h => by simp [h]))
    have hpt : ∀ ω, |Z n ω| ≤ K₀ + tail_n ω := by
      intro ω
      dsimp [tail_n, K₀]
      split_ifs with h
      · linarith [le_max_right M₀ 0]
      · have hle : |Z n ω| ≤ M₀ := not_lt.mp h
        linarith [le_max_left M₀ 0]
    have hInt_bound : (∫ ω, |Z n ω| ∂(P n)) ≤ K₀ + 1 := by
      calc (∫ ω, |Z n ω| ∂(P n))
          ≤ ∫ ω, (K₀ + tail_n ω) ∂(P n) :=
            integral_mono (hint n).abs ((integrable_const K₀).add htail_int) hpt
        _ = K₀ + ∫ ω, tail_n ω ∂(P n) := by
            rw [integral_add (integrable_const K₀) htail_int, integral_const,
              probReal_univ, smul_eq_mul, one_mul]
        _ ≤ K₀ + 1 := by rw [htail_val]; linarith [hM₀ n]
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hint n)]
    simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hInt_bound
  have hZ₀_lint := theorem_9_8 hZ hL1_unif
  have hZ₀_int : Integrable Z₀ P' :=
    ⟨hZ.aemeasurable_limit.aestronglyMeasurable,
      lt_of_le_of_lt hZ₀_lint ENNReal.ofReal_lt_top⟩
  refine ⟨hZ₀_int, ?_⟩
  -- Step 2: Two-sided bounded continuous clamping `z ↦ max (-M) (min z M)`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hUI (ε / 3) (by positivity)
  -- Tail integral of `Z₀` vanishes as `M → ∞` by DCT
  have hZ₀_tail_lim : Tendsto (fun M : ℝ =>
      ∫ ω', (if M < |Z₀ ω'| then |Z₀ ω'| else 0) ∂P') atTop (𝓝 0) := by
    have hmeas_M : ∀ M : ℝ, AEStronglyMeasurable
        (fun ω' => if M < |Z₀ ω'| then |Z₀ ω'| else 0) P' := fun M =>
      ((Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
        measurable_id.abs measurable_const).comp_aemeasurable
          hZ₀_int.aemeasurable).aestronglyMeasurable
    have hdom_M : ∀ M : ℝ, ∀ᵐ ω' ∂P',
        ‖if M < |Z₀ ω'| then |Z₀ ω'| else 0‖ ≤ |Z₀ ω'| := fun M =>
      ae_of_all P' fun ω' => by split_ifs <;> simp
    have hpt_lim : ∀ᵐ ω' ∂P',
        Tendsto (fun M : ℝ => if M < |Z₀ ω'| then |Z₀ ω'| else 0) atTop (𝓝 0) := by
      refine ae_of_all P' fun ω' => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |Z₀ ω'|] with M hM
      simp [not_lt.mpr hM]
    simpa using tendsto_integral_filter_of_dominated_convergence (fun ω' => |Z₀ ω'|)
      (Eventually.of_forall hmeas_M) (Eventually.of_forall hdom_M) hZ₀_int.abs hpt_lim
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (hZ₀_tail_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)))
  set M : ℝ := max (max M₁ M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hM_ge1 : M₁ ≤ M := (le_max_left M₁ M₂).trans (le_max_left _ 1)
  have hM_ge2 : M₂ ≤ M := (le_max_right M₁ M₂).trans (le_max_left _ 1)
  let clampFun : ℝ → ℝ := fun z => max (-M) (min z M)
  have hclamp_cont : Continuous clampFun :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_bdd : ∀ z : ℝ, ‖clampFun z‖ ≤ M := by
    intro z
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right z M)⟩
  let gM : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    clampFun hclamp_cont M hclamp_bdd
  have hclamp_rem : ∀ z : ℝ, |z - gM z| ≤ if M < |z| then |z| else 0 := by
    intro z
    change |z - max (-M) (min z M)| ≤ _
    split_ifs with h
    · rcases lt_abs.mp h with hz | hz
      · have hmin : min z M = M := min_eq_right hz.le
        have hmax : max (-M) M = M := max_eq_right (by linarith)
        rw [hmin, hmax, abs_of_pos (sub_pos.mpr hz), abs_of_pos (lt_trans hM_pos hz)]
        linarith
      · have hz' : z < -M := by linarith
        have hmin : min z M = z := min_eq_left (by linarith)
        have hmax : max (-M) z = -M := max_eq_left hz'.le
        rw [hmin, hmax, sub_neg_eq_add, abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
    · have habs : |z| ≤ M := not_lt.mp h
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      rw [min_eq_left hhi, max_eq_right hlo, sub_self, abs_zero]
  have hconv_gM := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hZ.forall_aemeasurable hZ.aemeasurable_limit).mp hZ gM
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hconv_gM (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  -- Bound `|∫ Z_n - ∫ gM(Z_n)| ≤ ε / 3`
  have hgM_int_n : Integrable (fun ω => gM (Z n ω)) (P n) :=
    Integrable.of_bound
      (gM.continuous.comp_aestronglyMeasurable (hint n).aestronglyMeasurable)
      ‖gM‖ (ae_of_all _ fun ω => gM.norm_coe_le_norm (Z n ω))
  have hgM_int_0 : Integrable (fun ω' => gM (Z₀ ω')) P' :=
    Integrable.of_bound
      (gM.continuous.comp_aestronglyMeasurable hZ₀_int.aestronglyMeasurable)
      ‖gM‖ (ae_of_all _ fun ω' => gM.norm_coe_le_norm (Z₀ ω'))
  let tail_Zn : Ω n → ℝ := fun ω => if M < |Z n ω| then |Z n ω| else 0
  have htail_Zn_meas : AEStronglyMeasurable tail_Zn (P n) :=
    ((Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
      measurable_id.abs measurable_const).comp_aemeasurable
        (hint n).aemeasurable).aestronglyMeasurable
  have htail_Zn_int : Integrable tail_Zn (P n) :=
    (hint n).abs.mono' htail_Zn_meas (ae_of_all _ fun ω => by dsimp [tail_Zn]; split_ifs <;> simp)
  have htail_Zn_le : (∫ ω, tail_Zn ω ∂(P n)) ≤ ε / 3 := by
    let gm := (hint n).aestronglyMeasurable.mk (Z n)
    have hgm_ae : Z n =ᵐ[P n] gm := (hint n).aestronglyMeasurable.ae_eq_mk
    have hset_ae : ({ω | M < |Z n ω|} : Set (Ω n)) =ᵐ[P n] {ω | M < |gm ω|} :=
      hgm_ae.mono fun ω hω => propext (by simp [hω])
    have hind_gm : tail_Zn =ᵐ[P n] {ω | M < |gm ω|}.indicator (fun ω => |gm ω|) := by
      filter_upwards [hgm_ae] with ω hω
      dsimp [tail_Zn]; rw [hω]; by_cases h : M < |gm ω| <;> simp [h]
    have hm_set : MeasurableSet {ω : Ω n | M < |gm ω|} :=
      measurableSet_lt measurable_const
        (hint n).aestronglyMeasurable.stronglyMeasurable_mk.measurable.abs
    have heq_set : (∫ ω, tail_Zn ω ∂(P n)) = ∫ ω in {ω | M < |Z n ω|}, |Z n ω| ∂(P n) := by
      rw [integral_congr_ae hind_gm, integral_indicator hm_set, setIntegral_congr_set hset_ae.symm]
      exact integral_congr_ae (ae_restrict_of_ae (hgm_ae.symm.mono fun _ h => by simp [h]))
    rw [heq_set]
    have hsub_M : {ω : Ω n | M < |Z n ω|} ⊆ {ω : Ω n | M₁ < |Z n ω|} :=
      fun ω hω => lt_of_le_of_lt hM_ge1 hω
    exact (setIntegral_mono_set (hint n).abs.integrableOn
      (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsub_M)).trans (hM₁ n)
  have herr_n : |(∫ ω, Z n ω ∂(P n)) - ∫ ω, gM (Z n ω) ∂(P n)| ≤ ε / 3 := by
    rw [← integral_sub (hint n) hgM_int_n]
    calc |∫ ω, (Z n ω - gM (Z n ω)) ∂(P n)|
        ≤ ∫ ω, |Z n ω - gM (Z n ω)| ∂(P n) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω => Z n ω - gM (Z n ω))
      _ ≤ ∫ ω, tail_Zn ω ∂(P n) :=
          integral_mono ((hint n).sub hgM_int_n).abs htail_Zn_int fun ω => hclamp_rem (Z n ω)
      _ ≤ ε / 3 := htail_Zn_le
  have herr_0 : |(∫ ω', Z₀ ω' ∂P') - ∫ ω', gM (Z₀ ω') ∂P'| < ε / 3 := by
    let tail_Z0 : Ω' → ℝ := fun ω' => if M < |Z₀ ω'| then |Z₀ ω'| else 0
    have htail_Z0_meas : AEStronglyMeasurable tail_Z0 P' :=
      ((Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
        measurable_id.abs measurable_const).comp_aemeasurable
          hZ₀_int.aemeasurable).aestronglyMeasurable
    have htail_Z0_int : Integrable tail_Z0 P' :=
      hZ₀_int.abs.mono' htail_Z0_meas (ae_of_all _ fun ω' => by dsimp [tail_Z0]; split_ifs <;> simp)
    rw [← integral_sub hZ₀_int hgM_int_0]
    calc |∫ ω', (Z₀ ω' - gM (Z₀ ω')) ∂P'|
        ≤ ∫ ω', |Z₀ ω' - gM (Z₀ ω')| ∂P' := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω' => Z₀ ω' - gM (Z₀ ω'))
      _ ≤ ∫ ω', tail_Z0 ω' ∂P' :=
          integral_mono (hZ₀_int.sub hgM_int_0).abs htail_Z0_int fun ω' => hclamp_rem (Z₀ ω')
      _ < ε / 3 := hM₂ M hM_ge2
  have herr_mid : |(∫ ω, gM (Z n ω) ∂(P n)) - ∫ ω', gM (Z₀ ω') ∂P'| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ n hn
  rw [Real.dist_eq]
  have htri : |(∫ ω, Z n ω ∂(P n)) - ∫ ω', Z₀ ω' ∂P'| ≤
      |(∫ ω, Z n ω ∂(P n)) - ∫ ω, gM (Z n ω) ∂(P n)| +
      |(∫ ω, gM (Z n ω) ∂(P n)) - ∫ ω', gM (Z₀ ω') ∂P'| +
      |(∫ ω', Z₀ ω' ∂P') - ∫ ω', gM (Z₀ ω') ∂P'| := by
    have h1 := abs_sub_le (∫ ω, Z n ω ∂(P n)) (∫ ω, gM (Z n ω) ∂(P n)) (∫ ω', Z₀ ω' ∂P')
    have h2 := abs_sub_le (∫ ω, gM (Z n ω) ∂(P n)) (∫ ω', gM (Z₀ ω') ∂P') (∫ ω', Z₀ ω' ∂P')
    have hsym := abs_sub_comm (∫ ω', gM (Z₀ ω') ∂P') (∫ ω', Z₀ ω' ∂P')
    linarith
  linarith

/-- PSE Theorem 9.9.
Absolute-moment corollary: under the hypotheses of `theorem_9_9`,
also `∫ |Z_n| ∂(P n) → ∫ |Z₀| ∂P'` (apply `theorem_9_9` to `|Z_n| →_d |Z₀|`). -/
theorem theorem_9_9_abs
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ}
    (hZ : TendstoInDistribution Z atTop Z₀ P P')
    (hint : ∀ n, Integrable (Z n) (P n))
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
      ∀ n, (∫ ω in {ω | M < |Z n ω|}, |Z n ω| ∂(P n)) ≤ ε) :
    Integrable Z₀ P' ∧
      Tendsto (fun n => ∫ ω, |Z n ω| ∂(P n)) atTop (𝓝 (∫ ω', |Z₀ ω'| ∂P')) := by
  refine ⟨(theorem_9_9 hZ hint hUI).1, ?_⟩
  have h := theorem_9_9 (hZ.continuous_comp continuous_abs) (fun n => (hint n).abs)
    (fun ε hε => by
      obtain ⟨M, hM⟩ := hUI ε hε
      exact ⟨M, fun n => by simpa only [Function.comp_apply, abs_abs] using hM n⟩)
  exact h.2

/-! ### Elementary Rademacher Khintchine and Marcinkiewicz-Zygmund Inequalities -/

private lemma cosh_le_exp_sq_div_two (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnn : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnn u hu
    · have h := hnn (-u) (by linarith)
      rwa [neg_neg, neg_sq, add_comm (Real.exp (-u)) (Real.exp u)] at h
  intro x hx
  -- Step 1: `0 ≤ x * (e^x + e^{-x}) - (e^x - e^{-x})` on `[0, ∞)`
  let f1 : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hf1_deriv : ∀ t : ℝ, HasDerivAt f1 (t * (Real.exp t - Real.exp (-t))) t := by
    intro t
    have he_pos : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have he_neg : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hprod := (hasDerivAt_id t).fun_mul (he_pos.fun_add he_neg)
    have hdiff := he_pos.fun_sub he_neg
    have hsub := hprod.fun_sub hdiff
    have hf1_eq : (fun s => id s * (Real.exp s + Real.exp (-s)) -
        (Real.exp s - Real.exp (-s))) = f1 := rfl
    rw [hf1_eq] at hsub
    exact hsub.congr_deriv (by dsimp; ring)
  have hf1_mono : MonotoneOn f1 (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf1_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hf1_deriv t).deriv]
    have hge : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [mem_Ioi.mp ht])
    exact mul_nonneg (mem_Ioi.mp ht).le (sub_nonneg.mpr hge)
  have hf1_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f1 t := by
    intro t ht
    have h0 : f1 0 = 0 := by simp [f1]
    exact h0 ▸ hf1_mono (Set.mem_Ici.mpr le_rfl) ht ht
  -- Step 2: `f2(t) = -(e^t + e^{-t})/2 * e^{-t^2/2}` is nondecreasing on `[0, ∞)`
  let f2 : ℝ → ℝ := fun t => -(((Real.exp t + Real.exp (-t)) / 2) * Real.exp (-(t ^ 2 / 2)))
  have hf2_deriv : ∀ t : ℝ, HasDerivAt f2 ((f1 t / 2) * Real.exp (-(t ^ 2 / 2))) t := by
    intro t
    have he_pos : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have he_neg : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hquad : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
      (((hasDerivAt_pow 2 t).div_const 2).fun_neg).congr_deriv (by ring)
    have hmul := (((he_pos.fun_add he_neg).div_const 2).fun_mul hquad.exp).fun_neg
    have hf2_eq : (fun s => -(((Real.exp s + Real.exp (-s)) / 2) * Real.exp (-(s ^ 2 / 2)))) = f2 := rfl
    rw [hf2_eq] at hmul
    exact hmul.congr_deriv (by dsimp [f1]; ring)
  have hf2_mono : MonotoneOn f2 (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf2_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf2_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hf2_deriv t).deriv]
    exact mul_nonneg (div_nonneg (hf1_nonneg t (mem_Ioi.mp ht).le) zero_le_two) (Real.exp_pos _).le
  have hle := hf2_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf2_0 : f2 0 = -1 := by simp [f2]
  rw [hf2_0] at hle
  have h1 : ((Real.exp x + Real.exp (-x)) / 2) * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
    dsimp [f2] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (x ^ 2 / 2)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul

private lemma rademacher_mgf_bound {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ *
      (∑ ε : Fin n → Bool, Real.exp (t * ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i)) ≤
      Real.exp (t ^ 2 * (∑ i : Fin n, (a i) ^ 2) / 2) := by
  have hsum_eq : (∑ ε : Fin n → Bool,
      Real.exp (t * ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i)) =
      ∏ i : Fin n, (Real.exp (t * a i) + Real.exp (-(t * a i))) := by
    have hrew : ∀ ε : Fin n → Bool,
        Real.exp (t * ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i) =
          ∏ i : Fin n, Real.exp ((if ε i then (1 : ℝ) else -1) * (t * a i)) := by
      intro ε
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      Real.exp ((if b then (1 : ℝ) else -1) * (t * a i)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hpow_inv : ((2 : ℝ) ^ n)⁻¹ = ∏ _i : Fin n, (2 : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hsum_eq, hpow_inv, ← Finset.prod_mul_distrib]
  calc (∏ i : Fin n, (2 : ℝ)⁻¹ * (Real.exp (t * a i) + Real.exp (-(t * a i))))
      ≤ ∏ i : Fin n, Real.exp ((t * a i) ^ 2 / 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        linarith [cosh_le_exp_sq_div_two (t * a i)]
    _ = Real.exp (t ^ 2 * (∑ i : Fin n, (a i) ^ 2) / 2) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring

private lemma rademacher_khintchine {n : ℕ} {r : ℝ} (hr : 0 < r) (a : Fin n → ℝ) :
    ((2 : ℝ) ^ n)⁻¹ *
      (∑ ε : Fin n → Bool, |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i| ^ r) ≤
      (2 * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2)) * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
  set v : ℝ := ∑ i : Fin n, (a i) ^ 2
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set m : ℕ := ⌈r⌉₊
  have hm_ge : r ≤ (m : ℝ) := Nat.le_ceil r
  have hfac_pos : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hrpow_exp : ∀ u : ℝ, 0 ≤ u → u ^ r ≤ (Nat.factorial m : ℝ) * Real.exp u := by
    intro u hu
    rcases le_or_gt u 1 with hu1 | hu1
    · calc u ^ r ≤ 1 := Real.rpow_le_one hu hu1 hr.le
        _ ≤ (Nat.factorial m : ℝ) * 1 := by linarith
        _ ≤ (Nat.factorial m : ℝ) * Real.exp u :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp hu) (by positivity)
    · calc u ^ r ≤ u ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hm_ge
        _ = u ^ m := Real.rpow_natCast u m
        _ ≤ (Nat.factorial m : ℝ) * Real.exp u := by
            have h := Real.pow_div_factorial_le_exp u hu m
            rw [div_le_iff₀ (by positivity)] at h
            linarith
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have ha0 : ∀ i : Fin n, a i = 0 := by
      intro i
      have hsq0 : (a i) ^ 2 ≤ 0 := by
        have := Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    simp [ha0, Real.zero_rpow hr.ne']
    positivity
  · set σ : ℝ := Real.sqrt v
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hσ_r : σ ^ r = v ^ (r / 2) := by
      dsimp [σ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le]
      congr 1; ring
    let S : (Fin n → Bool) → ℝ := fun ε => ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i
    have hpt : ∀ ε : Fin n → Bool, |S ε| ^ r ≤
        σ ^ r * (Nat.factorial m : ℝ) * (Real.exp (σ⁻¹ * S ε) + Real.exp ((-σ⁻¹) * S ε)) := by
      intro ε
      have h1 := hrpow_exp (|S ε| / σ) (div_nonneg (abs_nonneg _) hσ_pos.le)
      rw [Real.div_rpow (abs_nonneg _) hσ_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hσ_pos r)] at h1
      have hexp_abs : Real.exp (|S ε| / σ) ≤
          Real.exp (σ⁻¹ * S ε) + Real.exp ((-σ⁻¹) * S ε) := by
        rcases le_total 0 (S ε) with hS | hS
        · rw [abs_of_nonneg hS, div_eq_inv_mul]
          linarith [Real.exp_pos ((-σ⁻¹) * S ε)]
        · rw [abs_of_nonpos hS, show -S ε / σ = (-σ⁻¹) * S ε from by ring]
          linarith [Real.exp_pos (σ⁻¹ * S ε)]
      calc |S ε| ^ r ≤ (Nat.factorial m : ℝ) * Real.exp (|S ε| / σ) * σ ^ r := h1
        _ ≤ (Nat.factorial m : ℝ) * (Real.exp (σ⁻¹ * S ε) + Real.exp ((-σ⁻¹) * S ε)) * σ ^ r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_abs (by positivity))
              (Real.rpow_nonneg hσ_pos.le r)
        _ = σ ^ r * (Nat.factorial m : ℝ) * (Real.exp (σ⁻¹ * S ε) + Real.exp ((-σ⁻¹) * S ε)) := by ring
    have hmgf_pos := rademacher_mgf_bound a σ⁻¹
    have hmgf_neg := rademacher_mgf_bound a (-σ⁻¹)
    have hexp_half : σ⁻¹ ^ 2 * v / 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    have hexp_half_neg : (-σ⁻¹) ^ 2 * v / 2 = 1 / 2 := by
      rw [neg_sq, hexp_half]
    rw [hexp_half] at hmgf_pos
    rw [hexp_half_neg] at hmgf_neg
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, |S ε| ^ r
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
            (σ ^ r * (Nat.factorial m : ℝ) * (Real.exp (σ⁻¹ * S ε) + Real.exp ((-σ⁻¹) * S ε))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => hpt ε) (by positivity)
      _ = σ ^ r * (Nat.factorial m : ℝ) *
            (((2 : ℝ) ^ n)⁻¹ * (∑ ε : Fin n → Bool, Real.exp (σ⁻¹ * S ε)) +
              ((2 : ℝ) ^ n)⁻¹ * (∑ ε : Fin n → Bool, Real.exp ((-σ⁻¹) * S ε))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          ring
      _ ≤ σ ^ r * (Nat.factorial m : ℝ) * (Real.exp (1 / 2) + Real.exp (1 / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hmgf_pos hmgf_neg) (by positivity)
      _ = (2 * (Nat.factorial m : ℝ) * Real.exp (1 / 2)) * v ^ (r / 2) := by
          rw [hσ_r]; ring

private lemma convexOn_abs_rpow {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ Set.univ (fun z : ℝ => |z| ^ r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : |a * x + b * y| ^ r ≤ (a * |x| + b * |y|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have h3 := (convexOn_rpow hr).2 (abs_nonneg x) (abs_nonneg y) ha hb hab
  simp only [smul_eq_mul] at h3
  exact h2.trans h3

/-- Marcinkiewicz-Zygmund uniform `r`-th moment bound (`r ≥ 2`) for normalized sums of independent
mean-zero random variables: if `U : Fin n → Ω → ℝ` are mutually independent with mean `0` and
`E|U_i|^r ≤ C_U`, then `E|(√n)⁻¹ ∑_{i < n} U_i|^r ≤ 2^{r+1} (⌈r⌉₊)! e^{1/2} C_U`. -/
private lemma marcinkiewicz_zygmund_normalized_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {r C_U : ℝ} (hr : 2 ≤ r) (hCU_nn : 0 ≤ C_U)
    {U : Fin n → Ω → ℝ}
    (hmeas : ∀ i, Measurable (U i))
    (hindep : iIndepFun U P)
    (hint : ∀ i, Integrable (fun ω => |U i ω| ^ r) P)
    (hmean : ∀ i, (∫ ω, U i ω ∂P) = 0)
    (hB : ∀ i, (∫ ω, |U i ω| ^ r ∂P) ≤ C_U) :
    Integrable (fun ω => |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U i ω| ^ r) P ∧
      (∫ ω, |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U i ω| ^ r ∂P) ≤
        (2 : ℝ) ^ (r + 1) * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2) * C_U := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  -- Integrability of `|(√n)⁻¹ ∑_i U_i|^r` via convexity / finite sum bound
  have hsum_int : Integrable (fun ω => |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U i ω| ^ r) P := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hr0.ne']
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hcont : Continuous (fun z : ℝ => |z| ^ r) :=
        continuous_abs.rpow_const fun _ => Or.inr hr0.le
      have hmeas_S : Measurable (fun ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U i ω) :=
        (Finset.measurable_sum _ fun i _ => hmeas i).const_mul _
      -- Pointwise bound `|(√n)⁻¹ ∑_i u_i|^r ≤ n^{r/2 - 1} ∑_i |u_i|^r`
      have hdom : Integrable (fun ω => (n : ℝ) ^ (r / 2 - 1) * ∑ i : Fin n, |U i ω| ^ r) P :=
        (integrable_finsetSum _ fun i _ => hint i).const_mul _
      refine hdom.mono' (hcont.comp_aestronglyMeasurable hmeas_S.aestronglyMeasurable)
        (ae_of_all P fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      have havg : |(n : ℝ)⁻¹ * ∑ i : Fin n, U i ω| ^ r ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, |U i ω| ^ r := by
        have hj := (convexOn_abs_rpow hr1).map_sum_le
          (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := fun i => U i ω)
          (fun _ _ => inv_nonneg.mpr hn_pos.le)
          (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'])
          (fun _ _ => trivial)
        simpa [Finset.mul_sum, smul_eq_mul] using hj
      have hscale : |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U i ω| ^ r =
          (n : ℝ) ^ (r / 2) * |(n : ℝ)⁻¹ * ∑ i : Fin n, U i ω| ^ r := by
        have h1 : (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin n, U i ω) =
            Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, U i ω) := by
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          rw [Real.sq_sqrt hn_pos.le, mul_comm]
        rw [h1, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hn_pos),
          Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hn_pos.le]
        congr 2; ring
      rw [hscale]
      calc (n : ℝ) ^ (r / 2) * |(n : ℝ)⁻¹ * ∑ i : Fin n, U i ω| ^ r
          ≤ (n : ℝ) ^ (r / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |U i ω| ^ r) :=
            mul_le_mul_of_nonneg_left havg (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (r / 2 - 1) * ∑ i : Fin n, |U i ω| ^ r := by
            rw [← mul_assoc]
            congr 1
            rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, sub_eq_add_neg]
  refine ⟨hsum_int, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hr0.ne']
    positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Push `(U 0, ..., U (n-1))` forward to `ν = Measure.pi μ` on `Fin n → ℝ`
  let μ : Fin n → Measure ℝ := fun i => P.map (U i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i => isProbabilityMeasure_map_of_aemeasurable (hmeas i).aemeasurable
  let ν : Measure (Fin n → ℝ) := Measure.pi μ
  have hmap_tuple : P.map (fun ω i => U i ω) = ν :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (hmeas i).aemeasurable)).mp hindep
  have htuple_meas : Measurable (fun ω : Ω => fun i : Fin n => U i ω) :=
    Measurable.of_eval hmeas
  let F_sum : (Fin n → ℝ) → ℝ := fun x => |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, x i| ^ r
  have hF_cont : Continuous F_sum :=
    (((continuous_finsetSum _ fun i _ => continuous_apply i).const_smul
      ((Real.sqrt (n : ℝ))⁻¹)).abs).rpow_const fun _ => Or.inr hr0.le
  have hInt_ν_coord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |x i| ^ r) ν ∧
      (∫ x, |x i| ^ r ∂ν) ≤ C_U := by
    intro i
    have hemp := MeasureTheory.measurePreserving_eval μ i
    have hid_i : IdentDistrib (Function.eval i) (U i) ν P :=
      ⟨(measurable_pi_apply i).aemeasurable, (hmeas i).aemeasurable, hemp.map_eq⟩
    have hcont_r : Continuous (fun z : ℝ => |z| ^ r) :=
      continuous_abs.rpow_const fun _ => Or.inr hr0.le
    have hid_r := hid_i.comp hcont_r.measurable
    refine ⟨hid_r.symm.integrable_snd (hint i), ?_⟩
    have hid_eq : (∫ x, |x i| ^ r ∂ν) = ∫ ω, |U i ω| ^ r ∂P := hid_r.integral_eq
    exact hid_eq.trans_le (hB i)
  have hmean_ν_coord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i) ν ∧
      (∫ x, x i ∂ν) = 0 := by
    intro i
    have hemp := MeasureTheory.measurePreserving_eval μ i
    have hid_i : IdentDistrib (Function.eval i) (U i) ν P :=
      ⟨(measurable_pi_apply i).aemeasurable, (hmeas i).aemeasurable, hemp.map_eq⟩
    have hUi_int : Integrable (U i) P := by
      refine ((integrable_const (1 : ℝ)).add (hint i)).mono'
        (hmeas i).aestronglyMeasurable (ae_of_all P fun ω => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      by_cases h1 : |U i ω| ≤ 1
      · linarith [Real.rpow_nonneg (abs_nonneg (U i ω)) r]
      · have hgt : 1 < |U i ω| := not_le.mp h1
        have hp := Real.rpow_le_rpow_of_exponent_le hgt.le hr1
        rw [Real.rpow_one] at hp
        linarith
    exact ⟨hid_i.symm.integrable_snd hUi_int, hid_i.integral_eq.trans (hmean i)⟩
  have hLHS_eq : (∫ ω, |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U i ω| ^ r ∂P) =
      ∫ x, F_sum x ∂ν := by
    have hid_tup : IdentDistrib (fun ω i => U i ω) id P ν :=
      ⟨htuple_meas.aemeasurable, aemeasurable_id, hmap_tuple.trans Measure.map_id.symm⟩
    exact (hid_tup.comp hF_cont.measurable).integral_eq
  rw [hLHS_eq]
  -- Symmetrization on `ν.prod ν` via Jensen's inequality
  let H_diff : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p => |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, (p.1 i - p.2 i)| ^ r
  have hH_cont : Continuous H_diff := by
    unfold H_diff
    have hsum_c : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i : Fin n, (p.1 i - p.2 i)) :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)
    exact ((continuous_const.mul hsum_c).abs).rpow_const fun _ => Or.inr hr0.le
  -- Envelope for `H_diff` on `ν.prod ν`
  have hH_bound : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      H_diff p ≤ (n : ℝ) ^ (r / 2 - 1) * (2 : ℝ) ^ r *
        ∑ i : Fin n, (|p.1 i| ^ r + |p.2 i| ^ r) := by
    intro p
    have havg : |(n : ℝ)⁻¹ * ∑ i : Fin n, (p.1 i - p.2 i)| ^ r ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, |p.1 i - p.2 i| ^ r := by
      have hj := (convexOn_abs_rpow hr1).map_sum_le
        (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := fun i => p.1 i - p.2 i)
        (fun _ _ => inv_nonneg.mpr hn_pos.le)
        (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'])
        (fun _ _ => trivial)
      simpa only [Finset.mul_sum, smul_eq_mul] using hj
    have hscale : H_diff p =
        (n : ℝ) ^ (r / 2) * |(n : ℝ)⁻¹ * ∑ i : Fin n, (p.1 i - p.2 i)| ^ r := by
      dsimp [H_diff]
      have h1 : (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin n, (p.1 i - p.2 i)) =
          Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (p.1 i - p.2 i)) := by
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        rw [Real.sq_sqrt hn_pos.le, mul_comm]
      rw [h1, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hn_pos),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    have hsub_i : ∀ i : Fin n, |p.1 i - p.2 i| ^ r ≤
        (2 : ℝ) ^ r * (|p.1 i| ^ r + |p.2 i| ^ r) := by
      intro i
      set m := max |p.1 i| |p.2 i|
      have hm_nn : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
      have h1 : |p.1 i - p.2 i| ≤ 2 * m := by
        have := abs_sub (p.1 i) (p.2 i)
        linarith [le_max_left |p.1 i| |p.2 i|, le_max_right |p.1 i| |p.2 i|]
      have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hr0.le
      rw [Real.mul_rpow zero_le_two hm_nn] at h2
      have h3 : m ^ r ≤ |p.1 i| ^ r + |p.2 i| ^ r := by
        rcases max_cases |p.1 i| |p.2 i| with ⟨he, _⟩ | ⟨he, _⟩
        · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg (p.2 i)) r]
        · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg (p.1 i)) r]
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two r))
    rw [hscale]
    calc (n : ℝ) ^ (r / 2) * |(n : ℝ)⁻¹ * ∑ i : Fin n, (p.1 i - p.2 i)| ^ r
        ≤ (n : ℝ) ^ (r / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |p.1 i - p.2 i| ^ r) :=
          mul_le_mul_of_nonneg_left havg (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (r / 2) * ((n : ℝ)⁻¹ *
            ∑ i : Fin n, (2 : ℝ) ^ r * (|p.1 i| ^ r + |p.2 i| ^ r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsub_i i)
              (inv_nonneg.mpr hn_pos.le))
            (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (r / 2 - 1) * (2 : ℝ) ^ r *
            ∑ i : Fin n, (|p.1 i| ^ r + |p.2 i| ^ r) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
          have hpow_eq : (n : ℝ) ^ (r / 2) * (n : ℝ)⁻¹ = (n : ℝ) ^ (r / 2 - 1) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, sub_eq_add_neg]
          rw [hpow_eq]
  have hH_dom_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (n : ℝ) ^ (r / 2 - 1) * (2 : ℝ) ^ r *
        ∑ i : Fin n, (|p.1 i| ^ r + |p.2 i| ^ r)) (ν.prod ν) := by
    refine (integrable_finsetSum _ fun i _ => ?_).const_mul _
    exact ((hInt_ν_coord i).1.comp_fst ν).add ((hInt_ν_coord i).1.comp_snd ν)
  have hH_int : Integrable H_diff (ν.prod ν) := by
    refine hH_dom_int.mono' hH_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact hH_bound p
  have hsymm : (∫ x, F_sum x ∂ν) ≤ ∫ p, H_diff p ∂(ν.prod ν) := by
    rw [integral_prod _ hH_int]
    have hF_int : Integrable F_sum ν := by
      have hid_tup : IdentDistrib (fun ω i => U i ω) id P ν :=
        ⟨htuple_meas.aemeasurable, aemeasurable_id, hmap_tuple.trans Measure.map_id.symm⟩
      exact (hid_tup.comp hF_cont.measurable).integrable_snd hsum_int
    refine integral_mono hF_int hH_int.integral_prod_left fun x => ?_
    have hsub_y : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ => x i - y i) ν :=
      fun i => (integrable_const (x i)).sub (hmean_ν_coord i).1
    have hlin_int : Integrable (fun y : Fin n → ℝ =>
        (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, (x i - y i)) ν :=
      (integrable_finsetSum _ fun i _ => hsub_y i).const_mul _
    have hlin_val : (∫ y : Fin n → ℝ, ((Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, (x i - y i)) ∂ν) =
        (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, x i := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hsub_y i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub (integrable_const _) (hmean_ν_coord i).1, (hmean_ν_coord i).2, sub_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hslice_int : Integrable (fun y : Fin n → ℝ => H_diff (x, y)) ν := by
      have hdom_y : Integrable (fun y : Fin n → ℝ =>
          (n : ℝ) ^ (r / 2 - 1) * (2 : ℝ) ^ r *
            ∑ i : Fin n, (|x i| ^ r + |y i| ^ r)) ν :=
        (integrable_finsetSum _ fun i _ =>
          (integrable_const _).add (hInt_ν_coord i).1).const_mul _
      refine hdom_y.mono' (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact hH_bound (x, y)
    have hj := ConvexOn.map_integral_le (convexOn_abs_rpow hr1)
      ((continuous_abs.rpow_const fun _ => Or.inr hr0.le).continuousOn) isClosed_univ
      (ae_of_all ν fun _ => trivial) hlin_int hslice_int
    dsimp [F_sum]
    rwa [hlin_val] at hj
  -- Helper for integral invariance under `MeasurePreserving`
  have mp_int_eq : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      {m₁ : Measure α} {m₂ : Measure β} {φ : α → β} {ψ : β → ℝ},
      MeasurePreserving φ m₁ m₂ → AEStronglyMeasurable ψ m₂ →
      (∫ a, ψ (φ a) ∂m₁) = ∫ b, ψ b ∂m₂ := by
    intro α β _ _ m₁ m₂ φ ψ hmp hψ
    rw [← hmp.map_eq] at hψ ⊢
    exact (integral_map hmp.measurable.aemeasurable hψ).symm
  -- Transfer `ν.prod ν` to `pi_prod = Measure.pi (fun i => (μ i).prod (μ i))`
  let pi_prod : Measure (Fin n → ℝ × ℝ) := Measure.pi fun i => (μ i).prod (μ i)
  have hmp_arrow := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ μ
  let H_pi : (Fin n → ℝ × ℝ) → ℝ := fun g => H_diff (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n) g)
  have hInt_H_pi : Integrable H_pi pi_prod :=
    hmp_arrow.integrable_comp_of_integrable hH_int
  have hprod_eq_pi : (∫ p, H_diff p ∂(ν.prod ν)) = ∫ g, H_pi g ∂pi_prod :=
    (mp_int_eq hmp_arrow hH_int.aestronglyMeasurable).symm
  -- Rademacher sign invariance under coordinatewise swap on `pi_prod`
  have hswap_eq : ∀ ε : Fin n → Bool,
      (∫ g, H_pi g ∂pi_prod) =
        ∫ g, |(Real.sqrt (n : ℝ))⁻¹ *
          ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * ((g i).1 - (g i).2)| ^ r ∂pi_prod := by
    intro ε
    let f_ε : Fin n → ℝ × ℝ → ℝ × ℝ := fun i q => if ε i then q else q.swap
    have hf_mp : ∀ i : Fin n, MeasurePreserving (f_ε i) ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
      intro i
      dsimp [f_ε]
      split_ifs
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
    have hΦ_mp := measurePreserving_pi (fun i => (μ i).prod (μ i))
      (fun i => (μ i).prod (μ i)) hf_mp
    rw [← mp_int_eq hΦ_mp hInt_H_pi.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    change |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ((f_ε i (g i)).1 - (f_ε i (g i)).2)| ^ r = _
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [f_ε]
    cases ε i <;> simp
  -- Average over `ε : Fin n → Bool`, apply `rademacher_khintchine`, then convexity of `u^{r/2}`
  have hrad_avg : (∫ g, H_pi g ∂pi_prod) ≤
      (2 * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2)) *
        ∫ g, ((n : ℝ)⁻¹ * ∑ i : Fin n, |((g i).1 - (g i).2)| ^ r) ∂pi_prod := by
    have havg_id : (∫ g, H_pi g ∂pi_prod) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
          ∫ g, |(Real.sqrt (n : ℝ))⁻¹ *
            ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * ((g i).1 - (g i).2)| ^ r ∂pi_prod := by
      simp_rw [← hswap_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel_left₀ (by positivity)]
    have hInt_rad : ∀ ε : Fin n → Bool, Integrable (fun g : Fin n → ℝ × ℝ =>
        |(Real.sqrt (n : ℝ))⁻¹ *
          ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * ((g i).1 - (g i).2)| ^ r) pi_prod := by
      intro ε
      let f_ε : Fin n → ℝ × ℝ → ℝ × ℝ := fun i q => if ε i then q else q.swap
      have hf_mp : ∀ i : Fin n, MeasurePreserving (f_ε i) ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
        intro i; dsimp [f_ε]; split_ifs
        · exact MeasurePreserving.id _
        · exact Measure.measurePreserving_swap
      have hΦ_mp := measurePreserving_pi _ _ hf_mp
      refine (hΦ_mp.integrable_comp_of_integrable hInt_H_pi).congr (ae_of_all _ fun g => ?_)
      change |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ((f_ε i (g i)).1 - (f_ε i (g i)).2)| ^ r = _
      congr 2; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f_ε]
      cases ε i <;> simp
    have hInt_rhs : Integrable (fun g : Fin n → ℝ × ℝ =>
        (2 * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, |((g i).1 - (g i).2)| ^ r)) pi_prod := by
      have h1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          (2 * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, |p.1 i - p.2 i| ^ r)) (ν.prod ν) := by
        refine ((integrable_finsetSum _ fun i _ => ?_).const_mul _).const_mul _
        have hdom_i : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            (2 : ℝ) ^ r * (|p.1 i| ^ r + |p.2 i| ^ r)) (ν.prod ν) :=
          (((hInt_ν_coord i).1.comp_fst ν).add ((hInt_ν_coord i).1.comp_snd ν)).const_mul _
        have hcont_i : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => |p.1 i - p.2 i| ^ r) :=
          ((((continuous_apply i).comp continuous_fst).sub
            ((continuous_apply i).comp continuous_snd)).abs).rpow_const fun _ => Or.inr hr0.le
        refine hdom_i.mono' hcont_i.aestronglyMeasurable (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        set m := max |p.1 i| |p.2 i|
        have hm_nn : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
        have hb1 : |p.1 i - p.2 i| ≤ 2 * m := by
          have := abs_sub (p.1 i) (p.2 i)
          linarith [le_max_left |p.1 i| |p.2 i|, le_max_right |p.1 i| |p.2 i|]
        have hb2 := Real.rpow_le_rpow (abs_nonneg _) hb1 hr0.le
        rw [Real.mul_rpow zero_le_two hm_nn] at hb2
        have hb3 : m ^ r ≤ |p.1 i| ^ r + |p.2 i| ^ r := by
          rcases max_cases |p.1 i| |p.2 i| with ⟨he, _⟩ | ⟨he, _⟩
          · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg (p.2 i)) r]
          · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg (p.1 i)) r]
        exact hb2.trans (mul_le_mul_of_nonneg_left hb3 (Real.rpow_nonneg zero_le_two r))
      exact hmp_arrow.integrable_comp_of_integrable h1
    rw [havg_id, ← integral_finsetSum _ fun ε _ => hInt_rad ε, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_mono ((integrable_finsetSum _ fun ε _ => hInt_rad ε).const_mul _) hInt_rhs
      fun g => ?_
    dsimp only
    let a_g : Fin n → ℝ := fun i => (Real.sqrt (n : ℝ))⁻¹ * ((g i).1 - (g i).2)
    have hkh := rademacher_khintchine hr0 a_g
    have hrew_sum : (∑ ε : Fin n → Bool,
        |(Real.sqrt (n : ℝ))⁻¹ *
          ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * ((g i).1 - (g i).2)| ^ r) =
        ∑ ε : Fin n → Bool, |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a_g i| ^ r := by
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by dsimp [a_g]; ring
    rw [hrew_sum]
    refine hkh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Convexity of `u ↦ u ^ (r / 2)` (`1 ≤ r / 2` since `2 ≤ r`)
    have ha_sq : (∑ i : Fin n, (a_g i) ^ 2) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((g i).1 - (g i).2) ^ 2 := by
      dsimp [a_g]
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
      rw [← Finset.mul_sum]
    rw [ha_sq]
    have hj_r2 := (convexOn_rpow (by linarith : 1 ≤ r / 2)).map_sum_le
      (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
      (p := fun i : Fin n => ((g i).1 - (g i).2) ^ 2)
      (fun _ _ => inv_nonneg.mpr hn_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'])
      (fun i _ => Set.mem_Ici.mpr (sq_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj_r2
    refine hj_r2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (inv_nonneg.mpr hn_pos.le))
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    have hexp : (2 : ℝ) * (r / 2) = r := by ring
    rw [hexp]
  -- Bound `∫ g, ((n : ℝ)⁻¹ * ∑_i |g_i.1 - g_i.2|^r) ∂pi_prod ≤ 2^r * C_U`
  have hdiff_bound : (∫ g, ((n : ℝ)⁻¹ * ∑ i : Fin n, |((g i).1 - (g i).2)| ^ r) ∂pi_prod) ≤
      (2 : ℝ) ^ r * C_U := by
    have hback : (∫ g, ((n : ℝ)⁻¹ * ∑ i : Fin n, |((g i).1 - (g i).2)| ^ r) ∂pi_prod) =
        ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
          ((n : ℝ)⁻¹ * ∑ i : Fin n, |p.1 i - p.2 i| ^ r) ∂(ν.prod ν) := by
      have h1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          (n : ℝ)⁻¹ * ∑ i : Fin n, |p.1 i - p.2 i| ^ r) (ν.prod ν) := by
        refine (integrable_finsetSum _ fun i _ => ?_).const_mul _
        have hdom_i : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            (2 : ℝ) ^ r * (|p.1 i| ^ r + |p.2 i| ^ r)) (ν.prod ν) :=
          (((hInt_ν_coord i).1.comp_fst ν).add ((hInt_ν_coord i).1.comp_snd ν)).const_mul _
        have hcont_i : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => |p.1 i - p.2 i| ^ r) :=
          ((((continuous_apply i).comp continuous_fst).sub
            ((continuous_apply i).comp continuous_snd)).abs).rpow_const fun _ => Or.inr hr0.le
        refine hdom_i.mono' hcont_i.aestronglyMeasurable (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        set m := max |p.1 i| |p.2 i|
        have hm_nn : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
        have hb1 : |p.1 i - p.2 i| ≤ 2 * m := by
          have := abs_sub (p.1 i) (p.2 i)
          linarith [le_max_left |p.1 i| |p.2 i|, le_max_right |p.1 i| |p.2 i|]
        have hb2 := Real.rpow_le_rpow (abs_nonneg _) hb1 hr0.le
        rw [Real.mul_rpow zero_le_two hm_nn] at hb2
        have hb3 : m ^ r ≤ |p.1 i| ^ r + |p.2 i| ^ r := by
          rcases max_cases |p.1 i| |p.2 i| with ⟨he, _⟩ | ⟨he, _⟩
          · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg (p.2 i)) r]
          · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg (p.1 i)) r]
        exact hb2.trans (mul_le_mul_of_nonneg_left hb3 (Real.rpow_nonneg zero_le_two r))
      exact mp_int_eq hmp_arrow h1.aestronglyMeasurable
    rw [hback]
    have hterm_prod : ∀ i : Fin n, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (2 : ℝ) ^ (r - 1) * (|p.1 i| ^ r + |p.2 i| ^ r)) (ν.prod ν) := fun i =>
      (((hInt_ν_coord i).1.comp_fst ν).add ((hInt_ν_coord i).1.comp_snd ν)).const_mul _
    have hdom_prod : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((2 : ℝ) ^ (r - 1) * (|p.1 i| ^ r + |p.2 i| ^ r))) (ν.prod ν) :=
      (integrable_finsetSum _ fun i _ => hterm_prod i).const_mul _
    have hsub_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (n : ℝ)⁻¹ * ∑ i : Fin n, |p.1 i - p.2 i| ^ r) (ν.prod ν) := by
      refine hdom_prod.mono'
        (((continuous_finsetSum _ fun i _ =>
          ((((continuous_apply i).comp continuous_fst).sub
            ((continuous_apply i).comp continuous_snd)).abs).rpow_const
              fun _ => Or.inr hr0.le).const_smul ((n : ℝ)⁻¹)).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) r))]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hn_pos.le)
      -- Convexity `|(a + b)/2|^r ≤ (|a|^r + |b|^r)/2` gives `|a - b|^r ≤ 2^{r-1} (|a|^r + |b|^r)`
      have hconv_fn := (convexOn_abs_rpow hr1).2
      have hj2 := @hconv_fn (p.1 i) trivial (-p.2 i) trivial
        (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [smul_eq_mul, abs_neg] at hj2
      have hrew : |(1 / 2 : ℝ) * p.1 i + (1 / 2 : ℝ) * (-p.2 i)| ^ r =
          ((2 : ℝ) ^ (-r)) * |p.1 i - p.2 i| ^ r := by
        have : (1 / 2 : ℝ) * p.1 i + (1 / 2 : ℝ) * (-p.2 i) = (2 : ℝ)⁻¹ * (p.1 i - p.2 i) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
          Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow zero_le_two,
          Real.rpow_neg zero_le_two]
      rw [hrew] at hj2
      have hmul := mul_le_mul_of_nonneg_left hj2 (Real.rpow_nonneg zero_le_two r)
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      calc |p.1 i - p.2 i| ^ r
          ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * |p.1 i| ^ r + (1 / 2 : ℝ) * |p.2 i| ^ r) := hmul
        _ = (2 : ℝ) ^ (r - 1) * (|p.1 i| ^ r + |p.2 i| ^ r) := by
            have h2r : (2 : ℝ) ^ r * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 1) := by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
            calc (2 : ℝ) ^ r * ((1 / 2 : ℝ) * |p.1 i| ^ r + (1 / 2 : ℝ) * |p.2 i| ^ r)
                = ((2 : ℝ) ^ r * (1 / 2 : ℝ)) * (|p.1 i| ^ r + |p.2 i| ^ r) := by ring
              _ = (2 : ℝ) ^ (r - 1) * (|p.1 i| ^ r + |p.2 i| ^ r) := by rw [h2r]
    calc (∫ p : (Fin n → ℝ) × (Fin n → ℝ), ((n : ℝ)⁻¹ * ∑ i : Fin n, |p.1 i - p.2 i| ^ r) ∂(ν.prod ν))
        ≤ ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ((2 : ℝ) ^ (r - 1) * (|p.1 i| ^ r + |p.2 i| ^ r))) ∂(ν.prod ν) := by
          refine integral_mono hsub_int hdom_prod fun p => ?_
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hn_pos.le)
          have hconv_fn := (convexOn_abs_rpow hr1).2
          have hj2 := @hconv_fn (p.1 i) trivial (-p.2 i) trivial
            (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
          simp only [smul_eq_mul, abs_neg] at hj2
          have hrew : |(1 / 2 : ℝ) * p.1 i + (1 / 2 : ℝ) * (-p.2 i)| ^ r =
              ((2 : ℝ) ^ (-r)) * |p.1 i - p.2 i| ^ r := by
            have : (1 / 2 : ℝ) * p.1 i + (1 / 2 : ℝ) * (-p.2 i) = (2 : ℝ)⁻¹ * (p.1 i - p.2 i) := by ring
            rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
              Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow zero_le_two,
              Real.rpow_neg zero_le_two]
          rw [hrew] at hj2
          have hmul := mul_le_mul_of_nonneg_left hj2 (Real.rpow_nonneg zero_le_two r)
          rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
          have h2r : (2 : ℝ) ^ r * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 1) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
          calc |p.1 i - p.2 i| ^ r
              ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * |p.1 i| ^ r + (1 / 2 : ℝ) * |p.2 i| ^ r) := hmul
            _ = ((2 : ℝ) ^ r * (1 / 2 : ℝ)) * (|p.1 i| ^ r + |p.2 i| ^ r) := by ring
            _ = (2 : ℝ) ^ (r - 1) * (|p.1 i| ^ r + |p.2 i| ^ r) := by rw [h2r]
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ((2 : ℝ) ^ (r - 1) * (2 * ∫ x, |x i| ^ r ∂ν)) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hterm_prod i]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_add ((hInt_ν_coord i).1.comp_fst ν)
            ((hInt_ν_coord i).1.comp_snd ν)]
          have hf1 : (∫ p : (Fin n → ℝ) × (Fin n → ℝ), |p.1 i| ^ r ∂(ν.prod ν)) = ∫ x, |x i| ^ r ∂ν :=
            mp_int_eq (φ := Prod.fst) (ψ := fun x : Fin n → ℝ => |x i| ^ r)
              MeasureTheory.measurePreserving_fst (hInt_ν_coord i).1.aestronglyMeasurable
          have hf2 : (∫ p : (Fin n → ℝ) × (Fin n → ℝ), |p.2 i| ^ r ∂(ν.prod ν)) = ∫ x, |x i| ^ r ∂ν :=
            mp_int_eq (φ := Prod.snd) (ψ := fun x : Fin n → ℝ => |x i| ^ r)
              MeasureTheory.measurePreserving_snd (hInt_ν_coord i).1.aestronglyMeasurable
          rw [hf1, hf2]
          ring
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ((2 : ℝ) ^ r * C_U) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hn_pos.le)
          have h2r : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
            nth_rw 2 [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add zero_lt_two]
            congr 1; ring
          calc (2 : ℝ) ^ (r - 1) * (2 * ∫ x, |x i| ^ r ∂ν)
              = ((2 : ℝ) ^ (r - 1) * 2) * ∫ x, |x i| ^ r ∂ν := by ring
            _ = (2 : ℝ) ^ r * ∫ x, |x i| ^ r ∂ν := by rw [h2r]
            _ ≤ (2 : ℝ) ^ r * C_U :=
                mul_le_mul_of_nonneg_left (hInt_ν_coord i).2 (Real.rpow_nonneg zero_le_two r)
      _ = (2 : ℝ) ^ r * C_U := by
          simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have _ := hCU_nn
  calc (∫ x, F_sum x ∂ν)
      ≤ ∫ p, H_diff p ∂(ν.prod ν) := hsymm
    _ = ∫ g, H_pi g ∂pi_prod := hprod_eq_pi
    _ ≤ (2 * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2)) *
          ∫ g, ((n : ℝ)⁻¹ * ∑ i : Fin n, |((g i).1 - (g i).2)| ^ r) ∂pi_prod := hrad_avg
    _ ≤ (2 * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2)) * ((2 : ℝ) ^ r * C_U) :=
        mul_le_mul_of_nonneg_left hdiff_bound (by positivity)
    _ = (2 : ℝ) ^ (r + 1) * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2) * C_U := by
        have h2 : (2 : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + 1) := by
          nth_rw 1 [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add zero_lt_two]
          congr 1; ring
        calc (2 * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2)) * ((2 : ℝ) ^ r * C_U)
            = ((2 : ℝ) * (2 : ℝ) ^ r) * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2) * C_U := by ring
          _ = (2 : ℝ) ^ (r + 1) * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2) * C_U := by rw [h2]

/-- PSE Theorem 9.10.
Convergence of absolute moments of order `0 < s < r` (`r > 2`): under the heterogeneous CLT
conditions of Theorem 9.2 with `sup_{n,i} E|X_{n,i}|^r ≤ B` (`r > 2`) and `Z ~ N(0, σ²)`,
`∫ |Z_n|^s → ∫ |Z|^s` for `Z_n = √n (X̄_n - E[X̄_n])`. -/
theorem theorem_9_10
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n : ℕ, Fin n → Ω n → ℝ} {Z : Ω' → ℝ} {r s B σ_sq : ℝ}
    (hr : 2 < r) (hs0 : 0 < s) (hsr : s < r) (hσ_nn : 0 ≤ σ_sq)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => |X n i ω| ^ r) (P n))
    (hB : ∀ n (i : Fin n), (∫ ω, |X n i ω| ^ r ∂(P n)) ≤ B)
    (hvar_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, Var[X n i; P n])
      atTop (𝓝 σ_sq))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ_sq, hσ_nn⟩) P') :
    Tendsto (fun (n : ℕ) =>
      ∫ ω, |Real.sqrt (n : ℝ) *
        (((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω) -
          ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n))| ^ s ∂(P n))
      atTop (𝓝 (∫ ω', |Z ω'| ^ s ∂P')) := by
  let Z_seq : ∀ n : ℕ, Ω n → ℝ := fun n ω =>
    Real.sqrt (n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω) -
      ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n))
  have hδ : 0 < r - 2 := sub_pos.mpr hr
  have h2δ : 2 + (r - 2) = r := by ring
  have hclt := theorem_9_2 hδ hσ_nn hmeas hindep
    (fun n i => by simpa only [h2δ] using hint n i)
    (fun n i => by simpa only [h2δ] using hB n i)
    hvar_lim hZ
  have hcont_s : Continuous (fun z : ℝ => |z| ^ s) :=
    continuous_abs.rpow_const fun _ => Or.inr hs0.le
  have hW_dist := hclt.continuous_comp hcont_s
  -- Center `X n i` and apply `marcinkiewicz_zygmund_normalized_sum`
  let U : ∀ n : ℕ, Fin n → Ω n → ℝ := fun n i ω => X n i ω - ∫ ω', X n i ω' ∂(P n)
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hX_int1 : ∀ n i, Integrable (X n i) (P n) := by
    intro n i
    refine ((integrable_const (1 : ℝ)).add (hint n i)).mono'
      (hmeas n i).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    by_cases h1 : |X n i ω| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg (X n i ω)) r]
    · have hgt : 1 < |X n i ω| := not_le.mp h1
      have hp := Real.rpow_le_rpow_of_exponent_le hgt.le hr1
      rw [Real.rpow_one] at hp
      linarith
  have hZ_eq : ∀ n ω, Z_seq n ω = (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U n i ω := by
    intro n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Z_seq]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmean_sum : (∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', X n i ω' ∂(P n) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hX_int1 n i]
      dsimp [Z_seq, U]
      rw [hmean_sum, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc]
      congr 1
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      exact Real.sq_sqrt hn_pos.le
  set C_U : ℝ := (2 : ℝ) ^ (r + 1) * max B 0
  have hCU_nn : 0 ≤ C_U := mul_nonneg (Real.rpow_nonneg zero_le_two _) (le_max_right B 0)
  have hU_rpow : ∀ n (i : Fin n),
      Integrable (fun ω => |U n i ω| ^ r) (P n) ∧
      (∫ ω, |U n i ω| ^ r ∂(P n)) ≤ C_U := by
    intro n i
    set μ_ni := ∫ ω', X n i ω' ∂(P n)
    have hμ_le : |μ_ni| ^ r ≤ ∫ ω, |X n i ω| ^ r ∂(P n) := by
      have h1 : |μ_ni| ≤ ∫ ω, |X n i ω| ∂(P n) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (X n i)
      have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hr0.le
      have hj := ConvexOn.map_integral_le (convexOn_rpow hr1)
        (continuousOn_id.rpow_const fun _ _ => Or.inr hr0.le) isClosed_Ici
        (ae_of_all _ fun ω => abs_nonneg (X n i ω)) (hX_int1 n i).abs (hint n i)
      exact h2.trans hj
    have hpt : ∀ ω, |U n i ω| ^ r ≤ (2 : ℝ) ^ r * (|X n i ω| ^ r + |μ_ni| ^ r) := by
      intro ω
      set m := max |X n i ω| |μ_ni|
      have hm_nn : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
      have hb1 : |U n i ω| ≤ 2 * m := by
        have := abs_sub (X n i ω) μ_ni
        dsimp [U]
        linarith [le_max_left |X n i ω| |μ_ni|, le_max_right |X n i ω| |μ_ni|]
      have hb2 := Real.rpow_le_rpow (abs_nonneg _) hb1 hr0.le
      rw [Real.mul_rpow zero_le_two hm_nn] at hb2
      have hb3 : m ^ r ≤ |X n i ω| ^ r + |μ_ni| ^ r := by
        rcases max_cases |X n i ω| |μ_ni| with ⟨he, _⟩ | ⟨he, _⟩
        · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg μ_ni) r]
        · dsimp [m]; rw [he]; linarith [Real.rpow_nonneg (abs_nonneg (X n i ω)) r]
      exact hb2.trans (mul_le_mul_of_nonneg_left hb3 (Real.rpow_nonneg zero_le_two r))
    have hdom_sum : Integrable (fun ω => |X n i ω| ^ r + |μ_ni| ^ r) (P n) :=
      (hint n i).add (integrable_const (|μ_ni| ^ r))
    have hdom : Integrable (fun ω => (2 : ℝ) ^ r * (|X n i ω| ^ r + |μ_ni| ^ r)) (P n) :=
      hdom_sum.const_mul ((2 : ℝ) ^ r)
    have hcont_r : Continuous (fun z : ℝ => |z| ^ r) :=
      continuous_abs.rpow_const fun _ => Or.inr hr0.le
    have hI : Integrable (fun ω => |U n i ω| ^ r) (P n) := by
      refine hdom.mono' (hcont_r.comp_aestronglyMeasurable
        ((hmeas n i).sub_const _).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact hpt ω
    refine ⟨hI, ?_⟩
    have hle := integral_mono hI hdom hpt
    rw [integral_const_mul, integral_add (hint n i) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hle
    calc (∫ ω, |U n i ω| ^ r ∂(P n))
        ≤ (2 : ℝ) ^ r * (2 * ∫ ω, |X n i ω| ^ r ∂(P n)) :=
          hle.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two r))
      _ = (2 : ℝ) ^ (r + 1) * ∫ ω, |X n i ω| ^ r ∂(P n) := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      _ ≤ C_U := mul_le_mul_of_nonneg_left ((hB n i).trans (le_max_left B 0))
          (Real.rpow_nonneg zero_le_two _)
  have hU_meas : ∀ n i, Measurable (U n i) := fun n i => (hmeas n i).sub_const _
  have hU_indep : ∀ n, iIndepFun (U n) (P n) :=
    fun n => (hindep n).comp (fun i x => x - ∫ ω', X n i ω' ∂(P n))
      (fun _ => measurable_id.sub_const _)
  have hU_mean0 : ∀ n i, (∫ ω, U n i ω ∂(P n)) = 0 := by
    intro n i
    dsimp [U]
    rw [integral_sub (hX_int1 n i) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  set C_MZ : ℝ := (2 : ℝ) ^ (r + 1) * (Nat.factorial ⌈r⌉₊ : ℝ) * Real.exp (1 / 2) * C_U
  have hCMZ_nn : 0 ≤ C_MZ := by positivity
  have hZ_mz : ∀ n, Integrable (fun ω => |Z_seq n ω| ^ r) (P n) ∧
      (∫ ω, |Z_seq n ω| ^ r ∂(P n)) ≤ C_MZ := by
    intro n
    obtain ⟨hI, hle⟩ := marcinkiewicz_zygmund_normalized_sum hr.le hCU_nn
      (hU_meas n) (hU_indep n) (fun i => (hU_rpow n i).1) (hU_mean0 n)
      (fun i => (hU_rpow n i).2)
    have hfn : (fun ω => |Z_seq n ω| ^ r) =
        fun ω => |(Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U n i ω| ^ r := by
      ext ω; rw [hZ_eq n ω]
    rw [hfn]
    exact ⟨hI, hle⟩
  -- Deduce integrability and uniform integrability of `|Z_seq n|^s` via `p = r / s > 1`
  set p : ℝ := r / s
  have hp_gt1 : 1 < p := (one_lt_div hs0).mpr hsr
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt1
  let W : ∀ n : ℕ, Ω n → ℝ := fun n => (fun z : ℝ => |z| ^ s) ∘ Z_seq n
  have hW_meas : ∀ n, Measurable (W n) := fun n =>
    hcont_s.measurable.comp
      ((by rw [show Z_seq n = _ from funext (hZ_eq n)]
           exact (Finset.measurable_sum _ fun i _ => hU_meas n i).const_mul _))
  have hW_p : ∀ n ω, |W n ω| ^ p = |Z_seq n ω| ^ r := by
    intro n ω
    dsimp [W, p]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s),
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs0.ne']
  have hW_int : ∀ n, Integrable (W n) (P n) := by
    intro n
    refine ((integrable_const (1 : ℝ)).add (hZ_mz n).1).mono'
      (hW_meas n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, ← hW_p n ω]
    by_cases h1 : |W n ω| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg (W n ω)) p]
    · have hgt : 1 < |W n ω| := not_le.mp h1
      have hpow := Real.rpow_le_rpow_of_exponent_le hgt.le hp_gt1.le
      rw [Real.rpow_one] at hpow
      linarith
  have hW_UI : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
      ∀ n, (∫ ω in {ω | M < |W n ω|}, |W n ω| ∂(P n)) ≤ ε := by
    intro ε hε
    set M : ℝ := max 1 ((C_MZ / ε) ^ ((p - 1)⁻¹))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M, fun n => ?_⟩
    have hset : MeasurableSet {ω : Ω n | M < |W n ω|} :=
      measurableSet_lt measurable_const (hW_meas n).abs
    have hdom := (hZ_mz n).1.const_mul (M ^ (1 - p))
    have hle1 : (∫ ω in {ω | M < |W n ω|}, |W n ω| ∂(P n)) ≤
        ∫ ω in {ω | M < |W n ω|}, M ^ (1 - p) * |Z_seq n ω| ^ r ∂(P n) := by
      refine setIntegral_mono_on (hW_int n).abs.integrableOn hdom.integrableOn hset fun ω hω => ?_
      simp only [Set.mem_ofPred_eq] at hω
      have hw_pos : 0 < |W n ω| := lt_trans hM_pos hω
      have hdiv : 1 ≤ |W n ω| / M := (one_le_div hM_pos).mpr hω.le
      have hrpow := Real.one_le_rpow hdiv hp1_pos.le
      calc |W n ω| = |W n ω| * 1 := (mul_one _).symm
        _ ≤ |W n ω| * (|W n ω| / M) ^ (p - 1) :=
            mul_le_mul_of_nonneg_left hrpow hw_pos.le
        _ = M ^ (1 - p) * |W n ω| ^ p := by
            rw [div_eq_mul_inv, Real.mul_rpow hw_pos.le (inv_nonneg.mpr hM_pos.le),
              Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le,
              show -(p - 1) = 1 - p from by ring, ← mul_assoc]
            have hw1 : |W n ω| * |W n ω| ^ (p - 1) = |W n ω| ^ p := by
              nth_rw 1 [← Real.rpow_one |W n ω|]
              rw [← Real.rpow_add hw_pos]
              congr 1; ring
            rw [hw1, mul_comm]
        _ = M ^ (1 - p) * |Z_seq n ω| ^ r := by rw [hW_p n ω]
    have hle2 : (∫ ω in {ω | M < |W n ω|}, M ^ (1 - p) * |Z_seq n ω| ^ r ∂(P n)) ≤
        M ^ (1 - p) * C_MZ := by
      calc (∫ ω in {ω | M < |W n ω|}, M ^ (1 - p) * |Z_seq n ω| ^ r ∂(P n))
          ≤ ∫ ω, M ^ (1 - p) * |Z_seq n ω| ^ r ∂(P n) :=
            setIntegral_le_integral hdom (ae_of_all _ fun _ => by positivity)
        _ = M ^ (1 - p) * ∫ ω, |Z_seq n ω| ^ r ∂(P n) := integral_const_mul _ _
        _ ≤ M ^ (1 - p) * C_MZ := mul_le_mul_of_nonneg_left (hZ_mz n).2 (by positivity)
    rcases eq_or_lt_of_le hCMZ_nn with hC0 | hC_pos
    · rw [← hC0, mul_zero] at hle2
      exact (hle1.trans hle2).trans hε.le
    · have hM_lo : (C_MZ / ε) ^ ((p - 1)⁻¹) ≤ M := le_max_right _ _
      have hpow := Real.rpow_le_rpow (by positivity) hM_lo hp1_pos.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one,
        div_le_iff₀ hε] at hpow
      have hinv : M ^ (1 - p) * C_MZ ≤ ε := by
        rw [show 1 - p = -(p - 1) from by ring, Real.rpow_neg hM_pos.le]
        exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)).mpr (by linarith)
      exact (hle1.trans hle2).trans hinv
  exact (theorem_9_9 hW_dist hW_int hW_UI).2

/-- PSE Result (9.5 uniform square integrability and the Lindeberg condition).
General row lengths (array form): for rows `X n : Fin (r n) → Ω n → ℝ` of `L²`
variables with `r n → ∞`, `lim_{M → ∞} limsup_n max_{i < r n} E[X_{n,i}² 1{X_{n,i}² > M}] = 0`
(an `ℝ≥0∞` `limsup`) and `(r n)⁻¹ ∑_{i < r n} Var[X_{n,i}] ≥ δ > 0` eventually, Lindeberg's
condition `(9.1)` holds. Unlike `result_9_5_uniform_square_integrability_ennreal`, no mean-zero
hypothesis is assumed (that proof does not use it). -/
theorem result_9_5_uniform_square_integrability_rowLength
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {r : ℕ → ℕ} {X : ∀ n : ℕ, Fin (r n) → Ω n → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hr : Tendsto r atTop atTop)
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (husi : Tendsto (fun M : ℝ => Filter.limsup (fun n : ℕ =>
      ⨆ i : Fin (r n), ENNReal.ofReal (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)))
        atTop) atTop (𝓝 0))
    (hvar_lb : ∀ᶠ n : ℕ in atTop, δ ≤ (r n : ℝ)⁻¹ * ∑ i : Fin (r n), Var[X n i; P n]) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (∑ j : Fin (r n), Var[X n j; P n])⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (∑ j : Fin (r n), Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  have hηδ : 0 < η * δ / 2 := by positivity
  have hηδ_enn : (0 : ℝ≥0∞) < ENNReal.ofReal (η * δ / 2) := ENNReal.ofReal_pos.mpr hηδ
  have hev_M := husi.eventually (Iio_mem_nhds hηδ_enn)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_M
  set M : ℝ := max M₀ 1
  have hls_lt : Filter.limsup (fun n : ℕ =>
      ⨆ i : Fin (r n), ENNReal.ofReal (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)))
        atTop < ENNReal.ofReal (η * δ / 2) :=
    hM₀ M (le_max_left M₀ 1)
  have hev_n1 := eventually_lt_of_limsup_lt hls_lt
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M / (ε * δ))
  filter_upwards [hr.eventually_ge_atTop (max N₁ 1), hvar_lb, hev_n1] with n hn_ge hvar_n hmax_n
  have hn1 : 1 ≤ r n := (le_max_right N₁ 1).trans hn_ge
  have hn_pos : (0 : ℝ) < r n := Nat.cast_pos.mpr hn1
  have hn_N1 : M / (ε * δ) < (r n : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left N₁ 1).trans hn_ge))
  set σ2 := ∑ j : Fin (r n), Var[X n j; P n]
  have hσ2_ge : (r n : ℝ) * δ ≤ σ2 := by
    have hmul := mul_le_mul_of_nonneg_left hvar_n hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    linarith
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (mul_pos hn_pos hδ) hσ2_ge
  have hM_lt : M < ε * σ2 := by
    have h1 : M < (r n : ℝ) * (ε * δ) := (div_lt_iff₀ (mul_pos hε hδ)).mp hn_N1
    nlinarith
  have hnn_lhs : 0 ≤ σ2⁻¹ * ∑ i : Fin (r n),
      ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n) :=
    mul_nonneg (inv_nonneg.mpr hσ2_pos.le)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_lhs]
  have hterm_le : ∀ i : Fin (r n),
      (∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) ≤ η * δ / 2 := by
    intro i
    have hsub : {ω : Ω n | ε * σ2 ≤ (X n i ω) ^ 2} ⊆ {ω : Ω n | M < (X n i ω) ^ 2} :=
      fun ω hω => lt_of_lt_of_le hM_lt hω
    have hmono := setIntegral_mono_set (hL2 n i).integrable_sq.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)
    have hi_enn : ENNReal.ofReal (∫ ω in {ω | M < (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) <
        ENNReal.ofReal (η * δ / 2) :=
      (le_iSup (fun k : Fin (r n) => ENNReal.ofReal
        (∫ ω in {ω | M < (X n k ω) ^ 2}, (X n k ω) ^ 2 ∂(P n))) i).trans_lt hmax_n
    exact hmono.trans ((ENNReal.ofReal_lt_ofReal_iff hηδ).mp hi_enn).le
  have hsum_le : σ2⁻¹ * (∑ i : Fin (r n),
      ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) ≤
      σ2⁻¹ * ((r n : ℝ) * (η * δ / 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hσ2_pos.le)
    calc (∑ i : Fin (r n), ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n))
        ≤ ∑ _i : Fin (r n), (η * δ / 2) := Finset.sum_le_sum fun i _ => hterm_le i
      _ = (r n : ℝ) * (η * δ / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hfinal : σ2⁻¹ * ((r n : ℝ) * (η * δ / 2)) ≤ η / 2 := by
    have h1 : σ2⁻¹ ≤ ((r n : ℝ) * δ)⁻¹ := inv_anti₀ (mul_pos hn_pos hδ) hσ2_ge
    calc σ2⁻¹ * ((r n : ℝ) * (η * δ / 2))
        ≤ ((r n : ℝ) * δ)⁻¹ * ((r n : ℝ) * (η * δ / 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = η / 2 := by field_simp [hn_pos.ne', hδ.ne']
  linarith

/-- PSE Theorem 9.7.
Helper for `theorem_9_7_array`: the tail indicator
`1{‖f‖₊ ≥ M} f` of an a.e.-strongly measurable real function is a.e.-strongly measurable. -/
theorem ch09_tail_indicator_aesm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (M_nn : ℝ≥0) :
    AEStronglyMeasurable ({ω : Ω | M_nn ≤ ‖f ω‖₊}.indicator f) P := by
  have heq : {ω : Ω | M_nn ≤ ‖f ω‖₊}.indicator f =
      (fun x : ℝ => if (M_nn : ℝ) ≤ |x| then x else 0) ∘ f := by
    ext ω
    simp only [Function.comp_apply]
    by_cases h : ω ∈ {ω' : Ω | M_nn ≤ ‖f ω'‖₊}
    · have hr : (M_nn : ℝ) ≤ |f ω| := by exact_mod_cast h
      rw [Set.indicator_of_mem h]
      simp [hr]
    · have hr : ¬ (M_nn : ℝ) ≤ |f ω| := by exact_mod_cast h
      rw [Set.indicator_of_notMem h]
      simp [hr]
  rw [heq]
  exact ((Measurable.ite (measurableSet_le measurable_const measurable_id.abs)
    measurable_id measurable_const).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

/-- PSE Theorem 9.7.
Triangular-array and normed-space form: if `r > 0`, the entries
`X n i` (`i < n`) take values in a normed group `E`, and the whole array `‖X n i‖^r` is uniformly
integrable (`UniformIntegrable` over the index type `Σ n, Fin n`, with no independence), then
`n^{-1/r} max_{i < n} ‖X n i‖ →_p 0`. -/
theorem theorem_9_7_array
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E]
    {X : ∀ n : ℕ, Fin n → Ω → E} {r : ℝ}
    (hr : 0 < r)
    (hUI : UniformIntegrable (fun p : (Σ n : ℕ, Fin n) => fun ω => ‖X p.1 p.2 ω‖ ^ r) 1 P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.univ.sup fun i : Fin n => ‖X n i ω‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
  let Y : (Σ n : ℕ, Fin n) → Ω → ℝ := fun p ω => ‖X p.1 p.2 ω‖ ^ r
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  set ε_r : ℝ := (min ε 1).toReal
  have hε_r_pos : 0 < ε_r :=
    ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
      (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
  have hδr_pos : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
  obtain ⟨M_nn, hM_spec⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top
    (ENNReal.ofReal_pos.mpr (mul_pos hε_r_pos hδr_pos))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M_nn : ℝ) / δ ^ r)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_M : (M_nn : ℝ) < (n : ℝ) * δ ^ r := by
    have hgt : (M_nn : ℝ) / δ ^ r < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
    rwa [div_lt_iff₀ hδr_pos] at hgt
  have hsub_union : {ω : Ω | δ ≤ ‖(n : ℝ) ^ (-(1 / r)) *
      ((Finset.univ.sup fun i : Fin n => ‖X n i ω‖₊ : ℝ≥0) : ℝ) - 0‖} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω : Ω | (n : ℝ) * δ ^ r ≤ Y ⟨n, i⟩ ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_of_nonneg (NNReal.coe_nonneg _)] at hω
    have hsup_ge : δ * (n : ℝ) ^ (1 / r) ≤
        ((Finset.univ.sup fun i : Fin n => ‖X n i ω‖₊ : ℝ≥0) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hω (Real.rpow_nonneg hn_pos.le (1 / r))
      rw [mul_comm ((n : ℝ) ^ (-(1 / r))) _, mul_assoc, ← Real.rpow_add hn_pos,
        neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
    obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun j : Fin n => ‖X n j ω‖₊)
    rw [hi_eq] at hsup_ge
    change δ * (n : ℝ) ^ (1 / r) ≤ ‖X n i ω‖ at hsup_ge
    have hrpow := Real.rpow_le_rpow (by positivity) hsup_ge hr.le
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one, mul_comm] at hrpow
    exact Set.mem_biUnion hi_mem hrpow
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      P {ω : Ω | (n : ℝ) * δ ^ r ≤ Y ⟨n, i⟩ ω} ≤
        ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r) := by
    intro i _
    have hnd_pos : 0 < (n : ℝ) * δ ^ r := mul_pos hn_pos hδr_pos
    let ind_i : Ω → ℝ := {ω : Ω | M_nn ≤ ‖Y ⟨n, i⟩ ω‖₊}.indicator (Y ⟨n, i⟩)
    have hind_aem : AEStronglyMeasurable ind_i P :=
      ch09_tail_indicator_aesm (hUI.aestronglyMeasurable ⟨n, i⟩) M_nn
    have hsub_ind : {ω : Ω | (n : ℝ) * δ ^ r ≤ Y ⟨n, i⟩ ω} ⊆
        {ω : Ω | ENNReal.ofReal ((n : ℝ) * δ ^ r) ≤ ‖ind_i ω‖ₑ} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hY_nn : 0 ≤ Y ⟨n, i⟩ ω := Real.rpow_nonneg (norm_nonneg _) r
      have hM_mem : ω ∈ {ω' : Ω | M_nn ≤ ‖Y ⟨n, i⟩ ω'‖₊} := by
        show M_nn ≤ ‖Y ⟨n, i⟩ ω‖₊
        exact_mod_cast (show (M_nn : ℝ) ≤ |Y ⟨n, i⟩ ω| by
          rw [abs_of_nonneg hY_nn]; exact hn_M.le.trans hω)
      dsimp [ind_i]
      rw [Set.indicator_of_mem hM_mem, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg hY_nn]
      exact ENNReal.ofReal_le_ofReal hω
    have hmarkov := mul_meas_ge_le_lintegral₀ hind_aem.enorm (ENNReal.ofReal ((n : ℝ) * δ ^ r))
    rw [← eLpNorm_one_eq_lintegral_enorm hind_aem, mul_comm] at hmarkov
    have h1 : P {ω : Ω | (n : ℝ) * δ ^ r ≤ Y ⟨n, i⟩ ω} * ENNReal.ofReal ((n : ℝ) * δ ^ r) ≤
        ENNReal.ofReal (ε_r * δ ^ r) :=
      (mul_le_mul_of_nonneg_right (measure_mono hsub_ind) zero_le).trans
        (hmarkov.trans (hM_spec ⟨n, i⟩))
    exact (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hnd_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr h1
  calc P {ω : Ω | δ ≤ ‖(n : ℝ) ^ (-(1 / r)) *
        ((Finset.univ.sup fun i : Fin n => ‖X n i ω‖₊ : ℝ≥0) : ℝ) - 0‖}
      ≤ P (⋃ i ∈ (Finset.univ : Finset (Fin n)),
          {ω : Ω | (n : ℝ) * δ ^ r ≤ Y ⟨n, i⟩ ω}) :=
        measure_mono hsub_union
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), P {ω : Ω | (n : ℝ) * δ ^ r ≤ Y ⟨n, i⟩ ω} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)),
          (ENNReal.ofReal (ε_r * δ ^ r) / ENNReal.ofReal ((n : ℝ) * δ ^ r)) :=
        Finset.sum_le_sum hterm_le
    _ = ENNReal.ofReal ε_r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_div_of_pos (mul_pos hn_pos hδr_pos),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        field_simp [hn_pos.ne', hδr_pos.ne']
    _ = min ε 1 := ENNReal.ofReal_toReal (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
    _ ≤ ε := min_le_left ε 1

/-- PSE Theorem 9.7.
Normed-space form for a single sequence: `theorem_9_7` with `|X_i|` replaced by `‖X_i‖` for
`X_i` taking values in any normed group `E` (such as `EuclideanSpace ℝ (Fin k)`). It is a corollary of
`theorem_9_7_array`. -/
theorem theorem_9_7_normed
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E]
    {X : ℕ → Ω → E} {r : ℝ}
    (hr : 0 < r)
    (hUI : UniformIntegrable (fun i ω => ‖X i ω‖ ^ r) 1 P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
  have hUI' : UniformIntegrable
      (fun p : (Σ n : ℕ, Fin n) => fun ω => ‖X (p.2 : ℕ) ω‖ ^ r) 1 P := by
    obtain ⟨hunif, C, hC⟩ := hUI
    refine ⟨unifIntegrable_iff.2 fun ε hε => ?_, C, fun p => hC p.2⟩
    obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hunif ε hε
    exact ⟨δ, hδ, fun p s hs => h p.2 s hs⟩
  have key : ∀ (n : ℕ) (ω : Ω), (Finset.range n).sup (fun i => ‖X i ω‖₊) =
      (Finset.univ : Finset (Fin n)).sup (fun i => ‖X (i : ℕ) ω‖₊) := by
    intro n ω
    refine le_antisymm (Finset.sup_le fun i hi => ?_) (Finset.sup_le fun j _ => ?_)
    · exact Finset.le_sup (f := fun j : Fin n => ‖X (j : ℕ) ω‖₊)
        (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)
    · exact Finset.le_sup (f := fun i => ‖X i ω‖₊) (Finset.mem_range.mpr j.2)
  have hfun : (fun (n : ℕ) (ω : Ω) => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ)) =
      fun (n : ℕ) (ω : Ω) => (n : ℝ) ^ (-(1 / r)) *
        (((Finset.univ : Finset (Fin n)).sup fun i => ‖X (i : ℕ) ω‖₊ : ℝ≥0) : ℝ) := by
    funext n ω
    rw [key n ω]
  rw [hfun]
  exact theorem_9_7_array (X := fun n (i : Fin n) => X i) hr hUI'

/-- PSE Theorem 9.10.
Helper for `theorem_9_10_integer_moments`: a uniform bound on `E|W_n|^p` for some
`p > 1` gives integrability of every `W_n` and the tail form of uniform integrability that
`theorem_9_9` takes (the argument of Theorem 9.6, on row-specific spaces). -/
theorem ch09_ui_of_rpow_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ∀ n, Ω n → ℝ} {p C : ℝ} (hp : 1 < p)
    (hmeas : ∀ n, Measurable (W n))
    (hint : ∀ n, Integrable (fun ω => |W n ω| ^ p) (P n))
    (hC : ∀ n, (∫ ω, |W n ω| ^ p ∂(P n)) ≤ C) :
    (∀ n, Integrable (W n) (P n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n, (∫ ω in {ω | M < |W n ω|}, |W n ω| ∂(P n)) ≤ ε := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hW_int : ∀ n, Integrable (W n) (P n) := by
    intro n
    refine ((integrable_const (1 : ℝ)).add (hint n)).mono'
      (hmeas n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    by_cases h1 : |W n ω| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg (W n ω)) p]
    · have hgt : 1 < |W n ω| := not_le.mp h1
      have hpow := Real.rpow_le_rpow_of_exponent_le hgt.le hp.le
      rw [Real.rpow_one] at hpow
      linarith
  refine ⟨hW_int, fun ε hε => ?_⟩
  set C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  set M : ℝ := max 1 ((C' / ε) ^ ((p - 1)⁻¹))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, fun n => ?_⟩
  have hset : MeasurableSet {ω : Ω n | M < |W n ω|} :=
    measurableSet_lt measurable_const (hmeas n).abs
  have hdom := (hint n).const_mul (M ^ (1 - p))
  have hle1 : (∫ ω in {ω | M < |W n ω|}, |W n ω| ∂(P n)) ≤
      ∫ ω in {ω | M < |W n ω|}, M ^ (1 - p) * |W n ω| ^ p ∂(P n) := by
    refine setIntegral_mono_on (hW_int n).abs.integrableOn hdom.integrableOn hset fun ω hω => ?_
    have hω' : M < |W n ω| := hω
    have hw_pos : 0 < |W n ω| := lt_trans hM_pos hω'
    have hdiv : 1 ≤ |W n ω| / M := (one_le_div hM_pos).mpr hω'.le
    have hrpow := Real.one_le_rpow hdiv hp1_pos.le
    calc |W n ω| = |W n ω| * 1 := (mul_one _).symm
      _ ≤ |W n ω| * (|W n ω| / M) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left hrpow hw_pos.le
      _ = M ^ (1 - p) * |W n ω| ^ p := by
          rw [div_eq_mul_inv, Real.mul_rpow hw_pos.le (inv_nonneg.mpr hM_pos.le),
            Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le,
            show -(p - 1) = 1 - p from by ring, ← mul_assoc]
          have hw1 : |W n ω| * |W n ω| ^ (p - 1) = |W n ω| ^ p := by
            nth_rw 1 [← Real.rpow_one |W n ω|]
            rw [← Real.rpow_add hw_pos]
            congr 1; ring
          rw [hw1, mul_comm]
  have hle2 : (∫ ω in {ω | M < |W n ω|}, M ^ (1 - p) * |W n ω| ^ p ∂(P n)) ≤
      M ^ (1 - p) * C' := by
    calc (∫ ω in {ω | M < |W n ω|}, M ^ (1 - p) * |W n ω| ^ p ∂(P n))
        ≤ ∫ ω, M ^ (1 - p) * |W n ω| ^ p ∂(P n) :=
          setIntegral_le_integral hdom (ae_of_all _ fun _ => by positivity)
      _ = M ^ (1 - p) * ∫ ω, |W n ω| ^ p ∂(P n) := integral_const_mul _ _
      _ ≤ M ^ (1 - p) * C' :=
          mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (by positivity)
  rcases eq_or_lt_of_le hC'_nn with hC0 | hC_pos
  · rw [← hC0, mul_zero] at hle2
    exact (hle1.trans hle2).trans hε.le
  · have hM_lo : (C' / ε) ^ ((p - 1)⁻¹) ≤ M := le_max_right _ _
    have hpow := Real.rpow_le_rpow (by positivity) hM_lo hp1_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one,
      div_le_iff₀ hε] at hpow
    have hinv : M ^ (1 - p) * C' ≤ ε := by
      rw [show 1 - p = -(p - 1) from by ring, Real.rpow_neg hM_pos.le]
      exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)).mpr (by linarith)
    exact (hle1.trans hle2).trans hinv

/-- PSE Theorem 9.10.
Helper for `theorem_9_10_integer_moments`: if `Z_n →_d Z₀` with
`sup_n E|Z_n|^q ≤ C`, then for every integer `1 ≤ k < q` the limit `Z₀^k` is integrable and
`E[Z_n^k] → E[Z₀^k]` (uniform integrability of `Z_n^k` at exponent `q / k > 1`, then
`theorem_9_9`). -/
theorem ch09_tendsto_integral_pow
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ} {q C : ℝ} {k : ℕ}
    (hZ : TendstoInDistribution Z atTop Z₀ P P')
    (hmeas : ∀ n, Measurable (Z n))
    (hk : 1 ≤ k) (hkq : (k : ℝ) < q)
    (hint : ∀ n, Integrable (fun ω => |Z n ω| ^ q) (P n))
    (hC : ∀ n, (∫ ω, |Z n ω| ^ q ∂(P n)) ≤ C) :
    Integrable (fun ω' => Z₀ ω' ^ k) P' ∧
      Tendsto (fun n => ∫ ω, Z n ω ^ k ∂(P n)) atTop (𝓝 (∫ ω', Z₀ ω' ^ k ∂P')) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set p : ℝ := q / k with hp_def
  have hp : 1 < p := (one_lt_div hk0).mpr hkq
  let W : ∀ n, Ω n → ℝ := fun n => (fun z : ℝ => z ^ k) ∘ Z n
  have hW_p : ∀ n ω, |W n ω| ^ p = |Z n ω| ^ q := by
    intro n ω
    simp only [W, Function.comp_apply, abs_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hp_def,
      mul_div_cancel₀ _ hk0.ne']
  have hW_meas : ∀ n, Measurable (W n) := fun n =>
    (continuous_pow k).measurable.comp (hmeas n)
  obtain ⟨hW_int, hW_UI⟩ := ch09_ui_of_rpow_bound (W := W) hp hW_meas
    (fun n => by simpa only [hW_p] using hint n) (fun n => by simpa only [hW_p] using hC n)
  exact theorem_9_9 (hZ.continuous_comp (continuous_pow k)) hW_int hW_UI

/-- PSE Theorem 9.10.
Integer moments: under the hypotheses of `theorem_9_10`, for every
natural `k < r`, `E[Z_n^k] → E[Z^k]` for `Z_n = √n (X̄_n - E[X̄_n])` and `Z ~ N(0, σ²)`. The
proof applies `theorem_9_10` at `s = (k + r) / 2` to bound `E|Z_n|^s` uniformly, then
`theorem_9_9` to `Z_n^k`. -/
theorem theorem_9_10_integer_moments
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n : ℕ, Fin n → Ω n → ℝ} {Z : Ω' → ℝ} {r B σ_sq : ℝ} {k : ℕ}
    (hr : 2 < r) (hkr : (k : ℝ) < r) (hσ_nn : 0 ≤ σ_sq)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => |X n i ω| ^ r) (P n))
    (hB : ∀ n (i : Fin n), (∫ ω, |X n i ω| ^ r ∂(P n)) ≤ B)
    (hvar_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, Var[X n i; P n])
      atTop (𝓝 σ_sq))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ_sq, hσ_nn⟩) P') :
    Tendsto (fun (n : ℕ) =>
      ∫ ω, (Real.sqrt (n : ℝ) *
        (((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω) -
          ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n))) ^ k ∂(P n))
      atTop (𝓝 (∫ ω', (Z ω') ^ k ∂P')) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  let Z_seq : ∀ n : ℕ, Ω n → ℝ := fun n ω =>
    Real.sqrt (n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω) -
      ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n))
  have hδ : 0 < r - 2 := sub_pos.mpr hr
  have h2δ : 2 + (r - 2) = r := by ring
  have hclt : TendstoInDistribution Z_seq atTop Z P P' := theorem_9_2 hδ hσ_nn hmeas hindep
    (fun n i => by simpa only [h2δ] using hint n i)
    (fun n i => by simpa only [h2δ] using hB n i)
    hvar_lim hZ
  have hr0 : 0 < r := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set s : ℝ := ((k : ℝ) + r) / 2 with hs_def
  have hs0 : 0 < s := by rw [hs_def]; linarith
  have hsr : s < r := by rw [hs_def]; linarith
  have hks : (k : ℝ) < s := by rw [hs_def]; linarith
  have hmom := theorem_9_10 hr hs0 hsr hσ_nn hmeas hindep hint hB hvar_lim hZ
  obtain ⟨C, hC⟩ := hmom.bddAbove_range
  have hZ_meas : ∀ n, Measurable (Z_seq n) := fun n =>
    (((Finset.measurable_sum _ fun i _ => hmeas n i).const_mul _).sub_const _).const_mul _
  have hXLp : ∀ n i, MemLp (X n i) (ENNReal.ofReal r) (P n) := by
    intro n i
    refine (integrable_norm_rpow_iff (hmeas n i).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hr0.le]
    simpa only [Real.norm_eq_abs] using hint n i
  have hZ_int : ∀ n, Integrable (fun ω => |Z_seq n ω| ^ s) (P n) := by
    intro n
    have hsum : MemLp (fun ω => ∑ i : Fin n, X n i ω) (ENNReal.ofReal r) (P n) :=
      memLp_finsetSum _ fun i _ => hXLp n i
    have hZLp : MemLp (Z_seq n) (ENNReal.ofReal r) (P n) :=
      ((hsum.const_mul _).sub (memLp_const _)).const_mul _
    have hZLs : MemLp (Z_seq n) (ENNReal.ofReal s) (P n) :=
      hZLp.mono_exponent (ENNReal.ofReal_le_ofReal hsr.le)
    have h := hZLs.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hs0.le] at h
    simpa only [Real.norm_eq_abs] using h
  have hbound : ∀ n, (∫ ω, |Z_seq n ω| ^ s ∂(P n)) ≤ C := fun n => hC ⟨n, rfl⟩
  exact (ch09_tendsto_integral_pow hclt hZ_meas hk hks hZ_int hbound).2

end Hansen_PSE.Ch09
