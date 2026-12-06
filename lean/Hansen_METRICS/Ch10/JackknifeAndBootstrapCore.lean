import Hansen_METRICS.AppA
import Hansen_METRICS.AppB
import Hansen_METRICS.Ch03
import Hansen_METRICS.Ch04
import Hansen_METRICS.Ch06
import Hansen_METRICS.Ch07
import Hansen_PSE.Common.Cumulants
import StatLean.AsymptoticStatistics.EmpiricalProcess.HalfLineQuantile
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.Tuple.Sort

/-!
ECON Chapter 10: jackknife variance estimation and bootstrap basics.

Jackknife variance results (Result 10.3, Result 10.5), the bootstrap observation-inclusion
probability (Result 10.6), the transformation-respecting percentile interval (Result 10.8) and
the Marcinkiewicz-type weak law of large numbers (Theorem 10.20).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch10

open Hansen_PSE.Common

private lemma tendstoInMeasure_comp_continuousAt_const
    {Ω E F : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {f : ℕ → Ω → E} {a : E} {h : E → F}
    (hh : ContinuousAt h a)
    (hf : TendstoInMeasure P f atTop (fun _ => a)) :
    TendstoInMeasure P (fun n ω => h (f n ω)) atTop (fun _ => h a) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (by
      -- Convert `ε : ℝ≥0∞` (`0 < ε`) to a real radius `min 1 ε.toReal > 0`
      exact hh)
    (if htop : ε = ⊤ then 1 else ε.toReal)
    (by
      split_ifs with htop
      · exact one_pos
      · exact ENNReal.toReal_pos hε.ne' htop)
  have hfδ := hf (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfδ
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hdist_lt : dist (f n ω) a < δ := by
    rw [edist_dist] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hlt
  have hh_lt := hδ hdist_lt
  rw [edist_dist] at hω
  split_ifs at hh_lt with htop
  · subst htop
    exact absurd (edist_lt_top (h (f n ω)) (h a)) (not_lt_of_ge (by rwa [← edist_dist] at hω))
  · have hlt2 : ENNReal.ofReal (dist (h (f n ω)) (h a)) < ε := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).mpr hh_lt
    exact not_le.mpr hlt2 hω

/-! ### Section 0: Marcinkiewicz-Type Weak Law of Large Numbers (Theorem 10.20) -/

/-- ECON Theorem 10.20.
Marcinkiewicz-type Weak Law of Large Numbers: if `u : ℕ → Ω → E` is uniformly integrable in `L¹(P)`
(`UniformIntegrable u 1 P`, with no independence assumption needed) and `1 < r`, then
`(n : ℝ) ^ (-r) * ∑ i ∈ Finset.range n, ‖u i ω‖ ^ r` converges in probability to `0`. -/
theorem theorem_10_20
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → E} {r : ℝ} (hr : 1 < r)
    (hUI : UniformIntegrable u 1 P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-r) * ∑ i ∈ Finset.range n, ‖u i ω‖ ^ r)
      atTop (fun _ => (0 : ℝ)) := by
  have hint : ∀ i, Integrable (u i) P :=
    fun i => memLp_one_iff_integrable.mp (hUI.memLp i)
  have hAUI : Ch06.AsympUI (fun _ => P) u :=
    (Ch06.asympUI_iff_uniformIntegrable hint).mpr hUI
  have hAUI1 : Ch06.AsympUI (fun _ => P) (fun i ω => ‖u i ω‖ ^ (1 : ℝ)) := by
    simpa only [Ch06.AsympUI, Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _), abs_norm,
      enorm_norm] using hAUI
  have hmax_raw := Ch06.theorem_6_15 zero_lt_one (fun i => (hint i).norm.aemeasurable) hAUI1
  let M_max : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ((Finset.sup (Finset.range n) fun i => ‖u i ω‖₊ : ℝ≥0) : ℝ)
  have hmax_inm : TendstoInMeasure P M_max atTop (fun _ => (0 : ℝ)) := by
    refine hmax_raw.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp [M_max]
    rw [one_div_one, Real.rpow_neg_one]
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have hpow_cont : ContinuousAt (fun x : ℝ => |x| ^ (r - 1)) 0 :=
    ((continuous_abs.rpow_const fun _ => Or.inr hr1_pos.le).continuousAt)
  have hpow_inm : TendstoInMeasure P (fun n ω => |M_max n ω| ^ (r - 1)) atTop (fun _ => (0 : ℝ)) := by
    have hm := Ch06.theorem_6_6 hpow_cont hmax_inm
    simpa [Real.zero_rpow hr1_pos.ne'] using hm
  have hpow_op : IsLittleOpF (fun _ => P) (fun n ω => |M_max n ω| ^ (r - 1)) atTop 1 := by
    intro ε hε
    have h1 := (tendstoInMeasure_iff_norm.mp hpow_inm) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Pi.one_apply, abs_one, mul_one, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    exact hω.le
  set C_nn : ℝ≥0 := Classical.choose hUI.2
  have hC : ∀ i, eLpNorm (u i) 1 P ≤ C_nn := Classical.choose_spec hUI.2
  have h_int_le : ∀ i, ∫ ω, ‖u i ω‖ ∂P ≤ (C_nn : ℝ) := by
    intro i
    rw [integral_norm_eq_lintegral_enorm (hint i).1, ← eLpNorm_one_eq_lintegral_enorm]
    · exact ENNReal.toReal_mono ENNReal.coe_ne_top (hC i)
    · exact (hint i).1
  let A_mean : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖u i ω‖
  have hA_aem : ∀ n, AEMeasurable (A_mean n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => (hint i).norm.aemeasurable).const_mul _
  have hA_Op : BoundedInProbability (fun _ => P) A_mean atTop 1 := by
    have hraw : ∃ C : ℝ, ∀ᶠ n in atTop,
        (∫⁻ ω, ‖A_mean n ω‖ₑ ^ (1 : ℝ) ∂P) ≤ ENNReal.ofReal (C * 1) := by
      refine ⟨(C_nn : ℝ), Eventually.of_forall fun n => ?_⟩
      simp only [ENNReal.rpow_one, mul_one]
      have hA_int : Integrable (A_mean n) P :=
        (integrable_finsetSum (Finset.range n) fun i _ => (hint i).norm).const_mul _
      have hA_nn : ∀ ω, 0 ≤ A_mean n ω := fun ω =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have heq : (∫⁻ ω, ‖A_mean n ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, A_mean n ω ∂P) := by
        have h := (ofReal_integral_norm_eq_lintegral_enorm hA_int).symm
        simpa [Real.norm_of_nonneg (hA_nn _)] using h
      rw [heq]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [A_mean]
      rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i _ => (hint i).norm]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hn_r : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω, ‖u i ω‖ ∂P
            ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, (C_nn : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h_int_le i) (inv_nonneg.mpr hn_r.le)
          _ = (C_nn : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn_r.ne']
    have h1 := (Ch06.theorem_6_11 (a := fun _ : ℕ => (1 : ℝ)) hA_aem zero_lt_one
      (Eventually.of_forall fun _ => zero_lt_one)).1 hraw
    have hfn : (fun _ : ℕ => (1 : ℝ) ^ (1 / (1 : ℝ))) = (1 : ℕ → ℝ) := by ext; simp
    rwa [hfn] at h1
  have hprod_op : IsLittleOpF (fun _ => P)
      (fun n ω => |M_max n ω| ^ (r - 1) * A_mean n ω) atTop 1 :=
    (Ch06.result_6_7_stochastic_order_arithmetic (fun _ => P)).2.2.2.2.1 hpow_op hA_Op
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hp := hprod_op (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => zero_le) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hempty : {ω : Ω | ε ≤ ‖((0 : ℕ) : ℝ) ^ (-r) * ∑ i ∈ Finset.range 0, ‖u i ω‖ ^ r - 0‖} = ∅ := by
      ext ω; simp [not_le.mpr hε]
    rw [hempty, measure_empty]
    exact zero_le
  · refine measure_mono fun ω hω => ?_
    have hn_r : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    simp only [Set.mem_ofPred_eq, sub_zero, Pi.one_apply, abs_one, mul_one,
      Real.norm_eq_abs] at hω ⊢
    have hlhs_nn : 0 ≤ (n : ℝ) ^ (-r) * ∑ i ∈ Finset.range n, ‖u i ω‖ ^ r :=
      mul_nonneg (Real.rpow_nonneg hn_r.le _)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    rw [abs_of_nonneg hlhs_nn] at hω
    set S_sup : ℝ := ((Finset.sup (Finset.range n) fun i => ‖u i ω‖₊ : ℝ≥0) : ℝ)
    have hS_nn : 0 ≤ S_sup := NNReal.coe_nonneg _
    have hM_nn : 0 ≤ M_max n ω := mul_nonneg (inv_nonneg.mpr hn_r.le) hS_nn
    have hsum_le : (∑ i ∈ Finset.range n, ‖u i ω‖ ^ r) ≤
        S_sup ^ (r - 1) * ∑ i ∈ Finset.range n, ‖u i ω‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : ‖u i ω‖ ≤ S_sup := by
        exact_mod_cast Finset.le_sup (f := fun j => ‖u j ω‖₊) hi
      rcases eq_or_lt_of_le (norm_nonneg (u i ω)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hr0.ne', mul_zero]
      · have hsplit : ‖u i ω‖ ^ r = ‖u i ω‖ ^ (r - 1) * ‖u i ω‖ := by
          calc ‖u i ω‖ ^ r = ‖u i ω‖ ^ ((r - 1) + 1) := by congr 1; ring
            _ = ‖u i ω‖ ^ (r - 1) * ‖u i ω‖ ^ (1 : ℝ) := Real.rpow_add hpos (r - 1) 1
            _ = ‖u i ω‖ ^ (r - 1) * ‖u i ω‖ := by rw [Real.rpow_one]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hi_le hr1_pos.le) hpos.le
    have hexp_n : (n : ℝ) ^ (-r) = ((n : ℝ)⁻¹) ^ (r - 1) * (n : ℝ)⁻¹ := by
      rw [Real.inv_rpow hn_r.le, ← Real.rpow_neg hn_r.le, ← Real.rpow_neg_one (n : ℝ),
        ← Real.rpow_add hn_r]
      congr 1; ring
    have hbound : (n : ℝ) ^ (-r) * ∑ i ∈ Finset.range n, ‖u i ω‖ ^ r ≤
        |M_max n ω| ^ (r - 1) * A_mean n ω := by
      calc (n : ℝ) ^ (-r) * ∑ i ∈ Finset.range n, ‖u i ω‖ ^ r
          ≤ (n : ℝ) ^ (-r) * (S_sup ^ (r - 1) * ∑ i ∈ Finset.range n, ‖u i ω‖) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hn_r.le _)
        _ = (((n : ℝ)⁻¹) ^ (r - 1) * S_sup ^ (r - 1)) * A_mean n ω := by
            dsimp [A_mean]; rw [hexp_n]; ring
        _ = (M_max n ω) ^ (r - 1) * A_mean n ω := by
            dsimp [M_max]
            rw [Real.mul_rpow (inv_nonneg.mpr hn_r.le) hS_nn]
        _ = |M_max n ω| ^ (r - 1) * A_mean n ω := by rw [abs_of_nonneg hM_nn]
    have hrhs_le := (hω.trans hbound).trans (le_abs_self _)
    linarith

private lemma uniformIntegrable_of_identDistrib
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → E} (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hint0 : Integrable (Z 0) P) :
    UniformIntegrable Z 1 P := by
  have hint : ∀ i, Integrable (Z i) P := fun i => (hident i).symm.integrable_snd hint0
  rw [← Ch06.asympUI_iff_uniformIntegrable hint]
  have hconst_UI : UniformIntegrable (fun _ : Fin 1 => Z 0) 1 P :=
    uniformIntegrable_finite le_rfl ENNReal.one_ne_top
      (fun _ => memLp_one_iff_integrable.mpr hint0)
  have h0_UI : UniformIntegrable (fun _ : ℕ => Z 0) 1 P :=
    ⟨by simpa [UnifIntegrable] using hconst_UI.1,
      Classical.choose hconst_UI.2, fun _ => Classical.choose_spec hconst_UI.2 0⟩
  have h0_AUI : Ch06.AsympUI (fun _ => P) (fun _ : ℕ => Z 0) :=
    (Ch06.asympUI_iff_uniformIntegrable (fun _ => hint0)).mpr h0_UI
  have htail_eq : ∀ (M : ℝ) (n : ℕ),
      (∫⁻ ω in {ω | M < ‖Z n ω‖}, ‖Z n ω‖ₑ ∂P) =
        ∫⁻ ω in {ω | M < ‖Z 0 ω‖}, ‖Z 0 ω‖ₑ ∂P := by
    intro M n
    let φ : E → ℝ≥0∞ := {x : E | M < ‖x‖}.indicator fun x => ‖x‖ₑ
    have hφ_meas : Measurable φ :=
      measurable_id.enorm.indicator (measurableSet_lt measurable_const measurable_norm)
    have h_ind : ∀ f : Ω → E, AEMeasurable f P →
        (∫⁻ ω in {ω | M < ‖f ω‖}, ‖f ω‖ₑ ∂P) = ∫⁻ ω, φ (f ω) ∂P := by
      intro f hf
      let g := hf.mk f
      have hg_ae : f =ᵐ[P] g := hf.ae_eq_mk
      have hset_g : MeasurableSet {ω : Ω | M < ‖g ω‖} :=
        measurableSet_lt measurable_const hf.measurable_mk.norm
      have hset_ae : ({ω : Ω | M < ‖f ω‖} : Set Ω) =ᵐ[P] {ω : Ω | M < ‖g ω‖} :=
        hg_ae.mono fun ω hω => propext (by simp [hω])
      rw [Measure.restrict_congr_set hset_ae]
      have h1 : (∫⁻ ω in {ω | M < ‖g ω‖}, ‖f ω‖ₑ ∂P) =
          ∫⁻ ω in {ω | M < ‖g ω‖}, ‖g ω‖ₑ ∂P :=
        lintegral_congr_ae (ae_restrict_of_ae (hg_ae.mono fun _ h => by simp [h]))
      rw [h1, ← lintegral_indicator hset_g]
      refine lintegral_congr_ae (hg_ae.mono fun ω hω => ?_)
      simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, hω]
    rw [h_ind (Z n) (hint n).aemeasurable, h_ind (Z 0) hint0.aemeasurable]
    rw [← lintegral_map' hφ_meas.aemeasurable (hint n).aemeasurable, (hident n).map_eq,
      lintegral_map' hφ_meas.aemeasurable hint0.aemeasurable]
  simpa only [Ch06.AsympUI, htail_eq] using h0_AUI

/-! ### Section 1: Jackknife Variance Estimation (Definitions & Results 10.3) -/

/-- ECON Result (10.3 jackknife variance of the mean).
Sample mean `θ̄ = G⁻¹ ∑_{i : Fin G} θ̂_{(-i)}` of leave-one-out (or delete-cluster) estimators. -/
def ch10j_jackknifeMean {G q : ℕ} (θ_loo : Fin G → EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  (G : ℝ)⁻¹ • ∑ i : Fin G, θ_loo i

/-- ECON Result (10.3 jackknife variance of the mean).
Tukey's jackknife variance estimator `(10.1)`:
`V̂_θ^{jack} = ((G - 1) / G) • ∑_{i : Fin G} (θ̂_{(-i)} - θ̄)(θ̂_{(-i)} - θ̄)'`. -/
def ch10j_jackknifeVar {G q : ℕ} (θ_loo : Fin G → EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin q) (Fin q) ℝ :=
  (((G : ℝ) - 1) / (G : ℝ)) •
    ∑ i : Fin G,
      Matrix.vecMulVec (θ_loo i - ch10j_jackknifeMean θ_loo).ofLp
        (θ_loo i - ch10j_jackknifeMean θ_loo).ofLp

/-- ECON Result (10.3 jackknife variance of the mean).
Leave-one-out sample mean `Ȳ_{(-i)} = (n - 1)⁻¹ • ∑_{j ≠ i} Y_j` `(10.2)`. -/
def ch10j_looSampleMean {n q : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin q)) (i : Fin n) :
    EuclideanSpace ℝ (Fin q) :=
  ((n : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i, Y j

/-- ECON Result (10.3 jackknife variance of the mean).
Leave-one-out OLS estimator `β̂_{(-i)}` deleting observation `i` from the first `n` observations. -/
def ch10j_olsLooEstimator {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) (i : Fin n) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2
    (((∑ j ∈ (Finset.range n).erase (i : ℕ), Matrix.of fun a b => X j ω a * X j ω b)⁻¹) *ᵥ
      (∑ j ∈ (Finset.range n).erase (i : ℕ), Y j ω • X j ω).ofLp)

private lemma euclideanSpace_sum_apply {ι : Type*} {q : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin q)) (a : Fin q) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih => simp [Finset.sum_insert hj, ih]

/-- ECON Result (10.3 jackknife variance of the mean).
Deterministic finite-sample identities `(10.2)`-`(10.3)` for `2 ≤ n` and any sample
`Y : Fin n → EuclideanSpace ℝ (Fin q)`:
1. `ch10j_looSampleMean Y i = (n / (n - 1)) • Ȳ - (1 / (n - 1)) • Y i`,
2. `ch10j_jackknifeMean (ch10j_looSampleMean Y) = Ȳ`,
3. `ch10j_looSampleMean Y i - Ȳ = ((n - 1)⁻¹) • (Ȳ - Y i)`, and
4. `ch10j_jackknifeVar (ch10j_looSampleMean Y) = (n * (n - 1))⁻¹ • ∑ i, (Y i - Ȳ)(Y i - Ȳ)'`. -/
theorem result_10_3_jackknife_variance_mean
    {n q : ℕ} (hn : 2 ≤ n) (Y : Fin n → EuclideanSpace ℝ (Fin q)) :
    let Ybar : EuclideanSpace ℝ (Fin q) := (n : ℝ)⁻¹ • ∑ i : Fin n, Y i
    (∀ i : Fin n,
        ch10j_looSampleMean Y i =
          ((n : ℝ) / ((n : ℝ) - 1)) • Ybar - (1 / ((n : ℝ) - 1)) • Y i) ∧
      ch10j_jackknifeMean (ch10j_looSampleMean Y) = Ybar ∧
      (∀ i : Fin n, ch10j_looSampleMean Y i - Ybar = ((n : ℝ) - 1)⁻¹ • (Ybar - Y i)) ∧
      ch10j_jackknifeVar (ch10j_looSampleMean Y) =
        ((n : ℝ) * ((n : ℝ) - 1))⁻¹ •
          ∑ i : Fin n, Matrix.vecMulVec (Y i - Ybar).ofLp (Y i - Ybar).ofLp := by
  intro Ybar
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hsum_erase : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, Y j = (∑ j : Fin n, Y j) - Y i := by
    intro i
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h1 : ∀ i : Fin n,
      ch10j_looSampleMean Y i = ((n : ℝ) / ((n : ℝ) - 1)) • Ybar - (1 / ((n : ℝ) - 1)) • Y i := by
    intro i
    ext a
    simp only [ch10j_looSampleMean, Ybar, hsum_erase i, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hn_ne, hn1_ne]
  have h3 : ∀ i : Fin n, ch10j_looSampleMean Y i - Ybar = ((n : ℝ) - 1)⁻¹ • (Ybar - Y i) := by
    intro i
    rw [h1 i]
    ext a
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hn1_ne]
    ring
  have hsum_dev : ∑ i : Fin n, (Ybar - Y i) = 0 := by
    ext a
    simp only [Ybar, PiLp.zero_apply, euclideanSpace_sum_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_ne]
    ring
  have h2 : ch10j_jackknifeMean (ch10j_looSampleMean Y) = Ybar := by
    have hrew : ∀ i : Fin n, ch10j_looSampleMean Y i = Ybar + ((n : ℝ) - 1)⁻¹ • (Ybar - Y i) := by
      intro i
      ext a
      have h3a := congr_fun (congr_arg WithLp.ofLp (h3 i)) a
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply] at h3a ⊢
      linarith
    dsimp [ch10j_jackknifeMean]
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_dev, smul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext a
    simp only [PiLp.smul_apply, nsmul_eq_mul, smul_eq_mul]
    field_simp [hn_ne]
  refine ⟨h1, h2, h3, ?_⟩
  dsimp only [ch10j_jackknifeVar]
  rw [h2]
  simp_rw [h3]
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  have hterm : ∀ i : Fin n,
      (((n : ℝ) - 1)⁻¹ * (Ybar a - Y i a)) * (((n : ℝ) - 1)⁻¹ * (Ybar b - Y i b)) =
        (((n : ℝ) - 1)⁻¹) ^ 2 * ((Y i a - Ybar a) * (Y i b - Ybar b)) := fun _ => by ring
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hn_ne, hn1_ne]

private lemma jackknife_hc3_identity
    {n k : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin k) ℝ} (hX : (Xᵀ * X).PosDef)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1) (y : Fin n → ℝ) :
    let β_loo : Fin n → EuclideanSpace ℝ (Fin k) := fun i => WithLp.toLp 2 (Ch03.looCoef X y i)
    let μ_tilde : Fin k → ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, Ch03.looError X y i • X i
    let v_mu : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ μ_tilde
    ch10j_jackknifeVar β_loo =
        (((n : ℝ) - 1) / (n : ℝ)) • Ch04.ch04b_hc3 X y -
          ((n : ℝ) - 1) • Matrix.vecMulVec v_mu v_mu ∧
      ch10j_jackknifeVar β_loo ≤ Ch04.ch04b_hc3 X y := by
  intro β_loo μ_tilde v_mu
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h37 : ∀ i : Fin n, Ch03.looCoef X y i =
      Ch03.olsCoef X y - (Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i) := by
    intro i
    rw [(Ch03.theorem_3_7 hX (hlev i) y).1, Matrix.mulVec_smul]
  have hmean : (ch10j_jackknifeMean β_loo).ofLp = Ch03.olsCoef X y - v_mu := by
    ext a
    simp only [ch10j_jackknifeMean, β_loo, v_mu, μ_tilde, PiLp.smul_apply, euclideanSpace_sum_apply,
      h37, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, Matrix.mulVec_smul, Matrix.mulVec_sum,
      Finset.sum_apply, Pi.smul_apply]
    field_simp [hn_ne]
  have hdev : ∀ i : Fin n, (β_loo i - ch10j_jackknifeMean β_loo).ofLp =
      -((Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i - μ_tilde)) := by
    intro i
    ext a
    have hm := congr_fun hmean a
    simp only [PiLp.sub_apply, β_loo, hm, h37 i, v_mu, Matrix.mulVec_sub, Pi.sub_apply,
      Pi.neg_apply]
    ring
  have hsum_u : ∑ i : Fin n, (Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i) = (n : ℝ) • v_mu := by
    dsimp only [v_mu, μ_tilde]
    rw [← Matrix.mulVec_sum, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have houter_hc3 : ∑ i : Fin n,
      Matrix.vecMulVec ((Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i))
        ((Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i)) = Ch04.ch04b_hc3 X y := by
    have hGsym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    dsimp only [Ch04.ch04b_hc3]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Ch03.theorem_3_7 hX (hlev i) y).2]
    ext a b
    have hsym_ab : ∀ r s : Fin k, (Xᵀ * X)⁻¹ r s = (Xᵀ * X)⁻¹ s r := fun r s => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hGsym s) r
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hsym_ab b r]
    ring
  have hid : ch10j_jackknifeVar β_loo =
      (((n : ℝ) - 1) / (n : ℝ)) • Ch04.ch04b_hc3 X y -
        ((n : ℝ) - 1) • Matrix.vecMulVec v_mu v_mu := by
    dsimp only [ch10j_jackknifeVar]
    have hpt : ∀ i : Fin n,
        Matrix.vecMulVec (β_loo i - ch10j_jackknifeMean β_loo).ofLp
          (β_loo i - ch10j_jackknifeMean β_loo).ofLp =
        Matrix.vecMulVec ((Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i) - v_mu)
          ((Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i) - v_mu) := by
      intro i
      rw [hdev i]
      dsimp only [v_mu]
      rw [← Matrix.mulVec_sub]
      ext a b; simp [Matrix.vecMulVec_apply]
    simp_rw [hpt]
    set u : Fin n → Fin k → ℝ := fun i => (Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i)
    have hexp : (∑ i : Fin n, Matrix.vecMulVec (u i - v_mu) (u i - v_mu)) =
        (∑ i : Fin n, Matrix.vecMulVec (u i) (u i)) - (n : ℝ) • Matrix.vecMulVec v_mu v_mu := by
      ext a b
      have hua : ∑ i : Fin n, u i a = (n : ℝ) * v_mu a := by
        simpa [Finset.sum_apply] using congr_fun hsum_u a
      have hub : ∑ i : Fin n, u i b = (n : ℝ) * v_mu b := by
        simpa [Finset.sum_apply] using congr_fun hsum_u b
      have hexpand : ∀ i : Fin n, (u i a - v_mu a) * (u i b - v_mu b) =
          u i a * u i b - u i a * v_mu b - v_mu a * u i b + v_mu a * v_mu b := fun _ => by ring
      simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.sub_apply, smul_eq_mul, hexpand]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hua, hub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hexp, houter_hc3, smul_sub, smul_smul]
    congr 2
    field_simp [hn_ne]
  refine ⟨hid, ?_⟩
  rw [hid, Matrix.le_iff]
  have hdiff : Ch04.ch04b_hc3 X y -
      ((((n : ℝ) - 1) / (n : ℝ)) • Ch04.ch04b_hc3 X y -
        ((n : ℝ) - 1) • Matrix.vecMulVec v_mu v_mu) =
      (n : ℝ)⁻¹ • Ch04.ch04b_hc3 X y + ((n : ℝ) - 1) • Matrix.vecMulVec v_mu v_mu := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hn_ne]
    ring
  rw [hdiff]
  have hhc3_psd : (Ch04.ch04b_hc3 X y).PosSemidef := by
    rw [← houter_hc3]
    exact Matrix.posSemidef_sum _ fun i _ => by
      have hp := Matrix.posSemidef_vecMulVec_self_star
        ((Xᵀ * X)⁻¹ *ᵥ (Ch03.looError X y i • X i))
      rwa [star_trivial] at hp
  have hmu_psd : (Matrix.vecMulVec v_mu v_mu).PosSemidef := by
    have hp := Matrix.posSemidef_vecMulVec_self_star v_mu
    rwa [star_trivial] at hp
  exact (hhc3_psd.smul (inv_nonneg.mpr hn_pos.le)).add (hmu_psd.smul hn1_nn)

/-- ECON Result (10.3 jackknife and HC3).
1. Exact finite-sample MacKinnon-White `(10.5)` identity & Loewner bound: for `1 ≤ n`,
   `(Xᵀ * X).PosDef`, and `∀ i : Fin n, Ch03.lev X i < 1`,
   `ch10j_jackknifeVar (fun i => toLp 2 (Ch03.looCoef X y i)) = ((n - 1) / n) • ch04b_hc3 X y - (n - 1) • ((XᵀX)⁻¹ μ̃)((XᵀX)⁻¹ μ̃)'`
   and `ch10j_jackknifeVar ≤ ch04b_hc3`.
2. Large-sample equivalence: under `Ch07.Assumption7_2 P Y X`,
   `n • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) - Ch07.varHatHC3 Y X n ω →p 0` and
   `n • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) →p Ch07.asympVarBeta P (Y 0) (X 0)`. -/
theorem result_10_3_jackknife_hc3 :
    (∀ {n k : ℕ} (_hn : 1 ≤ n) {X : Matrix (Fin n) (Fin k) ℝ} (_hX : (Xᵀ * X).PosDef)
      (_hlev : ∀ i : Fin n, Ch03.lev X i < 1) (y : Fin n → ℝ),
      let β_loo : Fin n → EuclideanSpace ℝ (Fin k) := fun i => WithLp.toLp 2 (Ch03.looCoef X y i)
      let μ_tilde : Fin k → ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, Ch03.looError X y i • X i
      let v_mu : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ μ_tilde
      ch10j_jackknifeVar β_loo =
          (((n : ℝ) - 1) / (n : ℝ)) • Ch04.ch04b_hc3 X y -
            ((n : ℝ) - 1) • Matrix.vecMulVec v_mu v_mu ∧
        ch10j_jackknifeVar β_loo ≤ Ch04.ch04b_hc3 X y) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
      (_h : Ch07.Assumption7_2 P Y X),
      TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) - Ch07.varHatHC3 Y X n ω)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω))
        atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0))) := by
  refine ⟨fun {_ _} hn {_} hX hlev y => jackknife_hc3_identity hn hX hlev y, ?_⟩
  · intro Ω _ P _ k Y X h
    have h1 : Ch07.Assumption7_1 P Y X :=
      ⟨h.indep, h.ident, h.memLp_Y.mono_exponent (by norm_num),
        h.memLp_X.mono_exponent (by norm_num), h.posDef_Q⟩
    have hQhat_inm := (Ch07.theorem_7_1 h1).1
    have hQinv_inm := (Ch07.theorem_7_1 h1).2.2.1
    have hdet_pos : 0 < (Ch07.popGram P (X 0)).det := h.posDef_Q.det_pos
    have hdet_inm : TendstoInMeasure P (fun (n : ℕ) ω => (Ch07.sampleGram X n ω).det) atTop
        (fun _ => (Ch07.popGram P (X 0)).det) :=
      Ch06.theorem_6_6 (Continuous.matrix_det continuous_id).continuousAt hQhat_inm
    have hX_indep : iIndepFun X P :=
      h.indep.comp (fun _ p => p.2) (fun _ => measurable_snd)
    have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P :=
      fun i => (h.ident i).comp measurable_snd
    have hlev_inm : TendstoInMeasure P (Ch07.maxLeverage X) atTop (fun _ => (0 : ℝ)) := by
      have h17 := (Ch07.theorem_7_17 hX_indep hX_ident h.posDef_Q le_rfl
        (by rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by norm_num]; exact h1.memLp_X)).1
      simpa [show (1 : ℝ) - 2 / 2 = 0 from by norm_num] using h17
    have homega_inm := (Ch07.theorem_7_6 h).1
    have hHC3_inm := (Ch07.theorem_7_7 h).2.2.2.2
    have htr_cont : Continuous (Matrix.trace : Matrix (Fin k) (Fin k) ℝ → ℝ) :=
      continuous_finsetSum Finset.univ fun a _ =>
        ((continuous_apply a).comp (continuous_apply a) : Continuous fun M : Matrix (Fin k) (Fin k) ℝ => M a a)
    have htr_inm : TendstoInMeasure P (fun (n : ℕ) ω => (Ch07.omegaHat Y X n ω).trace) atTop
        (fun _ => (Ch07.scoreCov P (Y 0) (X 0)).trace) :=
      Ch06.theorem_6_6 htr_cont.continuousAt homega_inm
    have hdiff_inm : TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) - Ch07.varHatHC3 Y X n ω)
        atTop (fun _ => 0) := by
      have h_inv_hc3 : TendstoInMeasure P
          (fun (n : ℕ) ω => (n : ℝ)⁻¹ • Ch07.varHatHC3 Y X n ω) atTop (fun _ => 0) := by
        have hn_inm : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ)⁻¹) atTop (fun _ => (0 : ℝ)) := by
          rw [tendstoInMeasure_iff_norm]
          intro ε hε
          have hev := tendsto_inv_atTop_nhds_zero_nat.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
          refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
          filter_upwards [hev] with n hn
          have hempty : {ω : Ω | ε ≤ ‖(n : ℝ)⁻¹ - 0‖} = ∅ := by
            ext ω
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at hn
            simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_empty_iff_false,
              iff_false, not_le]
            rwa [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          rw [hempty, measure_empty]
        have hm := Ch06.theorem_6_6 (g := fun p : ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 • p.2)
          (continuous_fst.smul continuous_snd).continuousAt
          (tendstoInMeasure_prodMk_const hn_inm hHC3_inm)
        simpa using hm
      let R_bound : ℕ → Ω → ℝ := fun n ω =>
        ‖(Ch07.sampleGram X n ω)⁻¹‖ ^ 2 *
          (2 * Ch07.maxLeverage X n ω * (1 + (Ch07.omegaHat Y X n ω).trace)) ^ 2 +
          ‖(n : ℝ)⁻¹ • Ch07.varHatHC3 Y X n ω‖
      have hR_inm : TendstoInMeasure P R_bound atTop (fun _ => (0 : ℝ)) := by
        have hnorm_Qinv : TendstoInMeasure P (fun (n : ℕ) ω => ‖(Ch07.sampleGram X n ω)⁻¹‖) atTop
            (fun _ => ‖(Ch07.popGram P (X 0))⁻¹‖) :=
          Ch06.theorem_6_6 continuous_norm.continuousAt hQinv_inm
        have hnorm_hc3 : TendstoInMeasure P (fun (n : ℕ) ω => ‖(n : ℝ)⁻¹ • Ch07.varHatHC3 Y X n ω‖)
            atTop (fun _ => (0 : ℝ)) := by
          simpa using Ch06.theorem_6_6 continuous_norm.continuousAt h_inv_hc3
        let φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
          fun p => p.1.1 ^ 2 * (2 * p.1.2 * (1 + p.2.1)) ^ 2 + p.2.2
        have hφ_cont : Continuous φ := by
          dsimp only [φ]; fun_prop
        have hp1 := tendstoInMeasure_prodMk_const hnorm_Qinv hlev_inm
        have hp2 := tendstoInMeasure_prodMk_const htr_inm hnorm_hc3
        have hm := Ch06.theorem_6_6 hφ_cont.continuousAt (tendstoInMeasure_prodMk_const hp1 hp2)
        have h0 : φ ((‖(Ch07.popGram P (X 0))⁻¹‖, 0), ((Ch07.scoreCov P (Y 0) (X 0)).trace, 0)) = 0 := by
          simp [φ]
        rw [h0] at hm
        exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb_det := (tendstoInMeasure_iff_norm.mp hdet_inm) ((Ch07.popGram P (X 0)).det / 2)
        (half_pos hdet_pos)
      have hb_lev := (tendstoInMeasure_iff_norm.mp hlev_inm) (1 / 2) (by norm_num)
      have hb_R := (tendstoInMeasure_iff_norm.mp hR_inm) ε hε
      have hsum3 : Tendsto (fun n =>
          P {ω | (Ch07.popGram P (X 0)).det / 2 ≤ ‖(Ch07.sampleGram X n ω).det - (Ch07.popGram P (X 0)).det‖} +
          P {ω | (1 / 2 : ℝ) ≤ ‖Ch07.maxLeverage X n ω - 0‖} +
          P {ω | ε ≤ ‖R_bound n ω - 0‖}) atTop (𝓝 0) := by
        simpa using (hb_det.add hb_lev).add hb_R
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum3
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn1 : 1 ≤ n := by omega
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      refine (measure_mono fun ω hω => ?_).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨hdet_good, hlev_good⟩, hR_good⟩ := hnot
      -- On the good event:
      -- `Xmat : Matrix (Fin n) (Fin k) ℝ := fun i a => X i ω a`, `yvec : Fin n → ℝ := fun i => Y i ω`
      let Xmat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X (i : ℕ) ω a
      let yvec : Fin n → ℝ := fun i => Y (i : ℕ) ω
      have hXtX : Xmatᵀ * Xmat = (n : ℝ) • Ch07.sampleGram X n ω := by
        ext a b
        simp only [Xmat, Ch07.sampleGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
        rw [mul_inv_cancel_left₀ hn_ne]
      have hdet_Qhat_pos : 0 < (Ch07.sampleGram X n ω).det := by
        rw [Real.norm_eq_abs] at hdet_good
        linarith [(abs_lt.mp hdet_good).1]
      have hXpd : (Xmatᵀ * Xmat).PosDef := by
        rw [Ch03.posDef_transpose_mul_self_iff]
        have hdet_XtX_ne : (Xmatᵀ * Xmat).det ≠ 0 := by
          rw [hXtX, Matrix.det_smul, Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero k hn_ne) hdet_Qhat_pos.ne'
        intro u v huv
        by_contra hne
        have hker : Xmat *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
        exact hdet_XtX_ne
          ((Ch03.result_3_24_collinearity_nonuniqueness Xmat).1 ⟨u - v, sub_ne_zero.mpr hne, hker⟩).1
      have hlev_eq : ∀ i : Fin n, Ch03.lev Xmat i = Ch07.leverage X n (i : ℕ) ω := by
        intro i
        rw [Ch03.lev_eq_quadForm, Ch07.leverage_eq_inv_mul_sampleGram X hn1 (i : ℕ) ω,
          hXtX, Ch07.matrix_smul_inv hn_ne, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rfl
      have hmax_nn : 0 ≤ Ch07.maxLeverage X n ω := NNReal.coe_nonneg _
      have hmax_lt_half : Ch07.maxLeverage X n ω < 1 / 2 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hmax_nn] using hlev_good
      have hlev_lt_half : ∀ i : Fin n, Ch03.lev Xmat i < 1 / 2 := by
        intro i
        rw [hlev_eq i]
        have hi_nn : 0 ≤ Ch07.leverage X n (i : ℕ) ω := Ch07.leverage_nonneg X n (i : ℕ) ω
        have hi_le : Ch07.leverage X n (i : ℕ) ω ≤ Ch07.maxLeverage X n ω := by
          have hle_nn := Finset.le_sup (f := fun j => ‖Ch07.leverage X n j ω‖₊) (Finset.mem_range.mpr i.2)
          have hc := NNReal.coe_le_coe.mpr hle_nn
          rwa [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hi_nn] at hc
        exact lt_of_le_of_lt hi_le hmax_lt_half
      have hlev_lt_one : ∀ i : Fin n, Ch03.lev Xmat i < 1 :=
        fun i => lt_trans (hlev_lt_half i) (by norm_num)
      have hloo_match : ch10j_olsLooEstimator Y X n ω = fun i => WithLp.toLp 2 (Ch03.looCoef Xmat yvec i) := by
        ext i a
        dsimp only [ch10j_olsLooEstimator, Ch03.looCoef]
        have hG_eq : (∑ j ∈ (Finset.range n).erase (i : ℕ), Matrix.of fun r s => X j ω r * X j ω s) =
            Xmatᵀ * Xmat - Matrix.vecMulVec (Xmat i) (Xmat i) := by
          ext r s
          simp only [Xmat, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.sum_apply]
          rw [eq_sub_iff_add_eq,
            Finset.sum_erase_add (Finset.range n) (fun j => X j ω r * X j ω s) (Finset.mem_range.mpr i.2),
            ← Fin.sum_univ_eq_sum_range (fun j => X j ω r * X j ω s)]
        have hrhs_eq : (∑ j ∈ (Finset.range n).erase (i : ℕ), Y j ω • X j ω).ofLp =
            Xmatᵀ *ᵥ yvec - yvec i • Xmat i := by
          ext r
          simp only [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, Xmat, yvec,
            Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
            Pi.smul_apply]
          rw [eq_sub_iff_add_eq,
            Finset.sum_erase_add (Finset.range n) (fun j => Y j ω * X j ω r) (Finset.mem_range.mpr i.2),
            ← Fin.sum_univ_eq_sum_range (fun j => Y j ω * X j ω r)]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hG_eq, hrhs_eq]
      have hols_match : (Ch07.olsEstimator Y X n ω).ofLp = Ch03.olsCoef Xmat yvec := by
        dsimp only [Ch07.olsEstimator, Ch03.olsCoef]
        rw [hXtX, Ch07.matrix_smul_inv hn_ne, Matrix.smul_mulVec]
        ext a
        simp only [Ch07.sampleCross, PiLp.smul_apply, euclideanSpace_sum_apply, smul_eq_mul,
          Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Xmat, yvec, Matrix.of_apply]
        simp_rw [← Fin.sum_univ_eq_sum_range (fun j => Y j ω * X j ω _)]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
      have hres_match : ∀ i : Fin n, Ch03.olsResid Xmat yvec i = Ch07.olsResidual Y X n (i : ℕ) ω := by
        intro i
        dsimp only [Ch03.olsResid, Ch03.olsFitted, Ch07.olsResidual, Xmat, yvec]
        rw [← hols_match]
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
      have hhc3_match : (n : ℝ) • Ch04.ch04b_hc3 Xmat yvec = Ch07.varHatHC3 Y X n ω := by
        dsimp only [Ch04.ch04b_hc3, Ch07.varHatHC3, Ch07.omegaTilde]
        rw [hXtX, Ch07.matrix_smul_inv hn_ne]
        ext a b
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Matrix.of_apply, smul_eq_mul, hlev_eq, hres_match, Xmat]
        simp_rw [← Fin.sum_univ_eq_sum_range
          (fun j => (((1 - Ch07.leverage X n j ω) ^ 2)⁻¹ * Ch07.olsResidual Y X n j ω ^ 2) *
            (X j ω _ * X j ω _))]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun i _ => ?_
        have hinv2 : ((1 - Ch07.leverage X n (i : ℕ) ω)⁻¹) ^ 2 =
            ((1 - Ch07.leverage X n (i : ℕ) ω) ^ 2)⁻¹ := inv_pow _ 2
        rw [hinv2]
        field_simp [hn_ne]
      let μ_tilde : Fin k → ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, Ch03.looError Xmat yvec i • Xmat i
      let v_mu : Fin k → ℝ := (Xmatᵀ * Xmat)⁻¹ *ᵥ μ_tilde
      have hid1 : (n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) - Ch07.varHatHC3 Y X n ω =
          -((n : ℝ)⁻¹ • Ch07.varHatHC3 Y X n ω) -
            ((n : ℝ) * ((n : ℝ) - 1)) • Matrix.vecMulVec v_mu v_mu := by
        rw [hloo_match]
        have hpart1 := (jackknife_hc3_identity hn1 hXpd hlev_lt_one yvec).1
        rw [hpart1, smul_sub, smul_smul, ← hhc3_match]
        ext a b
        dsimp only [v_mu, μ_tilde]
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hn_ne]
        ring
      have horth : ∑ i : Fin n, Ch03.olsResid Xmat yvec i • Xmat i = 0 := by
        have h32 := Ch03.theorem_3_2 hXpd yvec
        ext a
        dsimp only [Ch03.olsResid, Ch03.olsFitted]
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm]
          using congr_fun h32 a
      have hμ_rew : μ_tilde = (n : ℝ)⁻¹ • ∑ i : Fin n,
          (Ch03.lev Xmat i / (1 - Ch03.lev Xmat i) * Ch03.olsResid Xmat yvec i) • Xmat i := by
        dsimp only [μ_tilde]
        have hsub0 : (∑ i : Fin n, Ch03.looError Xmat yvec i • Xmat i) =
            (∑ i : Fin n, Ch03.looError Xmat yvec i • Xmat i) -
              ∑ i : Fin n, Ch03.olsResid Xmat yvec i • Xmat i := by rw [horth, sub_zero]
        rw [hsub0, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [(Ch03.theorem_3_7 hXpd (hlev_lt_one i) yvec).2, ← sub_smul]
        congr 1
        have h1h : 1 - Ch03.lev Xmat i ≠ 0 := (sub_pos.mpr (hlev_lt_one i)).ne'
        field_simp [h1h]; ring
      let μ_eucl : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 μ_tilde
      have hμ_norm : ‖μ_eucl‖ ≤
          2 * Ch07.maxLeverage X n ω * (1 + (Ch07.omegaHat Y X n ω).trace) := by
        have hμ_eq : μ_eucl = (n : ℝ)⁻¹ • ∑ i : Fin n,
            (Ch03.lev Xmat i / (1 - Ch03.lev Xmat i) * Ch03.olsResid Xmat yvec i) •
              X (i : ℕ) ω := by
          ext a
          simp only [μ_eucl, hμ_rew, PiLp.smul_apply, euclideanSpace_sum_apply,
            Pi.smul_apply, Finset.sum_apply, Xmat, Matrix.of_apply]
        have htr_eq : (Ch07.omegaHat Y X n ω).trace =
            (n : ℝ)⁻¹ * ∑ i : Fin n, (Ch07.olsResidual Y X n (i : ℕ) ω) ^ 2 * ‖X (i : ℕ) ω‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Ch07.omegaHat, Matrix.smul_apply, Matrix.sum_apply,
            Matrix.of_apply, smul_eq_mul, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
            ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        have hsum_xe : (n : ℝ)⁻¹ * ∑ i : Fin n,
            |Ch03.olsResid Xmat yvec i| * ‖X (i : ℕ) ω‖ ≤
            1 + (Ch07.omegaHat Y X n ω).trace := by
          rw [htr_eq]
          have hpt_am : ∀ i : Fin n,
              |Ch03.olsResid Xmat yvec i| * ‖X (i : ℕ) ω‖ ≤
                1 + (Ch07.olsResidual Y X n (i : ℕ) ω) ^ 2 * ‖X (i : ℕ) ω‖ ^ 2 := by
            intro i
            rw [hres_match i]
            set z := |Ch07.olsResidual Y X n (i : ℕ) ω| * ‖X (i : ℕ) ω‖
            have hz : z ^ 2 = (Ch07.olsResidual Y X n (i : ℕ) ω) ^ 2 * ‖X (i : ℕ) ω‖ ^ 2 := by
              dsimp only [z]; rw [mul_pow, sq_abs]
            nlinarith [sq_nonneg (z - 1)]
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, |Ch03.olsResid Xmat yvec i| * ‖X (i : ℕ) ω‖
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                  (1 + (Ch07.olsResidual Y X n (i : ℕ) ω) ^ 2 * ‖X (i : ℕ) ω‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt_am i)
                  (inv_nonneg.mpr hn_pos.le)
            _ = 1 + (n : ℝ)⁻¹ * ∑ i : Fin n,
                  (Ch07.olsResidual Y X n (i : ℕ) ω) ^ 2 * ‖X (i : ℕ) ω‖ ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_add, mul_one, inv_mul_cancel₀ hn_ne]
        rw [hμ_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
        have h1 : ‖∑ i : Fin n,
            (Ch03.lev Xmat i / (1 - Ch03.lev Xmat i) * Ch03.olsResid Xmat yvec i) • X (i : ℕ) ω‖ ≤
            ∑ i : Fin n, (2 * Ch07.maxLeverage X n ω) *
              (|Ch03.olsResid Xmat yvec i| * ‖X (i : ℕ) ω‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          have hi_nn : 0 ≤ Ch03.lev Xmat i := (Ch03.theorem_3_6 hXpd).1 i |>.1
          have hi_half : Ch03.lev Xmat i < 1 / 2 := hlev_lt_half i
          have hi_max : Ch03.lev Xmat i ≤ Ch07.maxLeverage X n ω := by
            rw [hlev_eq i]
            have hle_nn := Finset.le_sup (f := fun j => ‖Ch07.leverage X n j ω‖₊) (Finset.mem_range.mpr i.2)
            have hc := NNReal.coe_le_coe.mpr hle_nn
            rwa [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hlev_eq i ▸ hi_nn)] at hc
          rw [abs_of_nonneg (div_nonneg hi_nn (by linarith)), div_le_iff₀ (by linarith)]
          nlinarith
        calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
              (Ch03.lev Xmat i / (1 - Ch03.lev Xmat i) * Ch03.olsResid Xmat yvec i) • X (i : ℕ) ω‖
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * Ch07.maxLeverage X n ω) *
                (|Ch03.olsResid Xmat yvec i| * ‖X (i : ℕ) ω‖) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
          _ = 2 * Ch07.maxLeverage X n ω *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, |Ch03.olsResid Xmat yvec i| * ‖X (i : ℕ) ω‖) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ 2 * Ch07.maxLeverage X n ω * (1 + (Ch07.omegaHat Y X n ω).trace) :=
              mul_le_mul_of_nonneg_left hsum_xe (by positivity)
      have hv_norm_sq : ((n : ℝ) * ((n : ℝ) - 1)) * ‖Matrix.vecMulVec v_mu v_mu‖ ≤
          ‖(Ch07.sampleGram X n ω)⁻¹‖ ^ 2 *
            (2 * Ch07.maxLeverage X n ω * (1 + (Ch07.omegaHat Y X n ω).trace)) ^ 2 := by
        have hv_eq : v_mu = (n : ℝ)⁻¹ • ((Ch07.sampleGram X n ω)⁻¹ *ᵥ μ_tilde) := by
          dsimp only [v_mu]; rw [hXtX, Ch07.matrix_smul_inv hn_ne, Matrix.smul_mulVec]
        let w_eucl : EuclideanSpace ℝ (Fin k) :=
          WithLp.toLp 2 ((Ch07.sampleGram X n ω)⁻¹ *ᵥ μ_tilde)
        have houter_frob : ‖Matrix.vecMulVec v_mu v_mu‖ = ((n : ℝ)⁻¹) ^ 2 * ‖w_eucl‖ ^ 2 := by
          have heq_m : Matrix.vecMulVec v_mu v_mu =
              (((n : ℝ)⁻¹) ^ 2) • Matrix.of fun a b => w_eucl a * w_eucl b := by
            ext a b
            simp only [hv_eq, w_eucl, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.smul_apply, Matrix.of_apply]
            ring
          rw [heq_m, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
            Ch07.frobenius_norm_outer_self]
        have hw_le : ‖w_eucl‖ ^ 2 ≤ ‖(Ch07.sampleGram X n ω)⁻¹‖ ^ 2 * ‖μ_eucl‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have h1 : (∑ a : Fin k, ‖w_eucl a‖ ^ 2) ≤
              (∑ a : Fin k, ∑ b : Fin k, ‖(Ch07.sampleGram X n ω)⁻¹ a b‖ ^ 2) *
                ∑ b : Fin k, ‖μ_eucl b‖ ^ 2 := by
            refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (Finset.sum_mul _ _ _).symm
            dsimp only [w_eucl, Matrix.mulVec, dotProduct]
            rw [Real.norm_eq_abs, sq_abs]
            simpa [μ_eucl, Real.norm_eq_abs, sq_abs] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun b : Fin k => (Ch07.sampleGram X n ω)⁻¹ a b) (fun b : Fin k => μ_tilde b)
          have hfrob_sq : ‖(Ch07.sampleGram X n ω)⁻¹‖ ^ 2 =
              ∑ a : Fin k, ∑ b : Fin k, ‖(Ch07.sampleGram X n ω)⁻¹ a b‖ ^ 2 := by
            rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
            simp_rw [Real.rpow_two]
            exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hfrob_sq, PiLp.norm_sq_eq_of_L2]
          exact h1
        have hfactor_le : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ)⁻¹) ^ 2 ≤ 1 := by
          have hprod_le : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
          calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ)⁻¹) ^ 2
              ≤ (n : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
            _ = 1 := by field_simp [hn_ne]
        have hμ_sq : ‖μ_eucl‖ ^ 2 ≤
            (2 * Ch07.maxLeverage X n ω * (1 + (Ch07.omegaHat Y X n ω).trace)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hμ_norm 2
        calc ((n : ℝ) * ((n : ℝ) - 1)) * ‖Matrix.vecMulVec v_mu v_mu‖
            = ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ)⁻¹) ^ 2) * ‖w_eucl‖ ^ 2 := by
              rw [houter_frob]; ring
          _ ≤ 1 * ‖w_eucl‖ ^ 2 := mul_le_mul_of_nonneg_right hfactor_le (sq_nonneg _)
          _ ≤ ‖(Ch07.sampleGram X n ω)⁻¹‖ ^ 2 * ‖μ_eucl‖ ^ 2 := by linarith
          _ ≤ ‖(Ch07.sampleGram X n ω)⁻¹‖ ^ 2 *
              (2 * Ch07.maxLeverage X n ω * (1 + (Ch07.omegaHat Y X n ω).trace)) ^ 2 :=
              mul_le_mul_of_nonneg_left hμ_sq (sq_nonneg _)
      have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have htot_norm : ‖(n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) - Ch07.varHatHC3 Y X n ω‖ ≤
          R_bound n ω := by
        rw [hid1]
        calc ‖-((n : ℝ)⁻¹ • Ch07.varHatHC3 Y X n ω) -
              ((n : ℝ) * ((n : ℝ) - 1)) • Matrix.vecMulVec v_mu v_mu‖
            ≤ ‖-((n : ℝ)⁻¹ • Ch07.varHatHC3 Y X n ω)‖ +
              ‖((n : ℝ) * ((n : ℝ) - 1)) • Matrix.vecMulVec v_mu v_mu‖ := norm_sub_le _ _
          _ = ‖(n : ℝ)⁻¹ • Ch07.varHatHC3 Y X n ω‖ +
              ((n : ℝ) * ((n : ℝ) - 1)) * ‖Matrix.vecMulVec v_mu v_mu‖ := by
              rw [norm_neg]
              congr 1
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn_pos.le hn1_nn)]
          _ ≤ R_bound n ω := by dsimp only [R_bound]; linarith
      have hR_nn : 0 ≤ R_bound n ω := by dsimp only [R_bound]; positivity
      have hR_lt : R_bound n ω < ε := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hR_nn] using hR_good
      simp only [Set.mem_ofPred_eq, sub_zero] at hω
      linarith
    refine ⟨hdiff_inm, ?_⟩
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hdiff_inm hHC3_inm)
    refine hsum.congr (fun n => Eventually.of_forall fun ω => by simp)
      (Eventually.of_forall fun _ => by simp)

/-- ECON Result (10.3 jackknife and HC3).
Middle link of the finite-sample Loewner chain stated in the remark:
under `1 ≤ n`, `(Xᵀ * X).PosDef` and `∀ i, Ch03.lev X i < 1`, the delete-one jackknife variance of
the OLS coefficients satisfies `V̂^{jack} ≤ ((n - 1) / n) • V̂^{HC3}`. -/
theorem result_10_3_jackknife_hc3_le_scaled
    {n k : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin k) ℝ} (hX : (Xᵀ * X).PosDef)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1) (y : Fin n → ℝ) :
    ch10j_jackknifeVar (fun i => WithLp.toLp 2 (Ch03.looCoef X y i)) ≤
      (((n : ℝ) - 1) / (n : ℝ)) • Ch04.ch04b_hc3 X y := by
  have h := (result_10_3_jackknife_hc3.{0}.1 hn hX hlev y).1
  simp only at h
  rw [h, Matrix.le_iff, sub_sub_cancel]
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp := Matrix.posSemidef_vecMulVec_self_star
    ((Xᵀ * X)⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i : Fin n, Ch03.looError X y i • X i))
  rw [star_trivial] at hp
  exact hp.smul hn1

/-! ### Deterministic Jackknife Delta-Method Linearization & Smooth Transformations -/

private lemma frobenius_norm_vecMulVec {p q : ℕ} (x : Fin p → ℝ) (y : Fin q → ℝ) :
    ‖Matrix.vecMulVec x y‖ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have hsq : ‖Matrix.vecMulVec x y‖ ^ 2 = (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  have hrhs_nn : 0 ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (Matrix.vecMulVec x y),
    sq_nonneg (‖Matrix.vecMulVec x y‖ - ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)]

private lemma sum_norm_sub_jackknifeMean_sq_le {G m : ℕ} (hG : 1 ≤ G)
    (z : Fin G → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin G, ‖z i - ch10j_jackknifeMean z‖ ^ 2 ≤ ∑ i : Fin G, ‖z i - c‖ ^ 2 := by
  have hG_pos : 0 < (G : ℝ) := Nat.cast_pos.mpr hG
  have hG_ne : (G : ℝ) ≠ 0 := hG_pos.ne'
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hmean_a : ∑ i : Fin G, z i a = (G : ℝ) * ch10j_jackknifeMean z a := by
    simp only [ch10j_jackknifeMean, PiLp.smul_apply, euclideanSpace_sum_apply, smul_eq_mul]
    field_simp [hG_ne]
  have hid : (∑ i : Fin G, ‖(z i - c) a‖ ^ 2) - ∑ i : Fin G, ‖(z i - ch10j_jackknifeMean z) a‖ ^ 2 =
      (G : ℝ) * (ch10j_jackknifeMean z a - c a) ^ 2 := by
    have hpt : ∀ i : Fin G,
        ‖(z i - c) a‖ ^ 2 - ‖(z i - ch10j_jackknifeMean z) a‖ ^ 2 =
          2 * (ch10j_jackknifeMean z a - c a) * z i a + (c a ^ 2 - ch10j_jackknifeMean z a ^ 2) := by
      intro i
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean_a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ (G : ℝ) * (ch10j_jackknifeMean z a - c a) ^ 2 := mul_nonneg hG_pos.le (sq_nonneg _)
  linarith

private lemma clm_norm_le_frobenius {d q : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖L v‖ ≤ ‖clmToMatrix L‖ * ‖v‖ := by
  have hsq : ‖L v‖ ^ 2 ≤ (‖clmToMatrix L‖ * ‖v‖) ^ 2 := by
    have hv_eq : (L v).ofLp = clmToMatrix L *ᵥ v.ofLp := by
      conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L]
      rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hfrob : ‖clmToMatrix L‖ ^ 2 = ∑ a : Fin q, ∑ b : Fin d, ‖clmToMatrix L a b‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp_rw [Real.rpow_two]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hfrob, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have ha : (L v) a = ∑ b : Fin d, clmToMatrix L a b * v b := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hv_eq a
    rw [ha, Real.norm_eq_abs, sq_abs]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => clmToMatrix L a b) (fun b => v b)
  have hrhs_nn : 0 ≤ ‖clmToMatrix L‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (L v)]

private theorem jackknife_linearization_bound
    {G d q : ℕ} (hG : 1 ≤ G)
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {θ₀ θ_hat : EuclideanSpace ℝ (Fin d)}
    {θ_loo : Fin G → EuclideanSpace ℝ (Fin d)}
    {δ ε_D : ℝ} (hεD : 0 ≤ ε_D)
    (hdiff : ∀ u ∈ Metric.ball θ₀ δ, DifferentiableAt ℝ r u)
    (hfderiv_le : ∀ u ∈ Metric.ball θ₀ δ, ‖fderiv ℝ r u - fderiv ℝ r θ₀‖ ≤ ε_D)
    (hhat : θ_hat ∈ Metric.ball θ₀ δ)
    (hloo : ∀ i : Fin G, θ_loo i ∈ Metric.ball θ₀ δ) :
    let L₀ := fderiv ℝ r θ₀
    let J₀ := clmToMatrix L₀
    ‖ch10j_jackknifeVar (fun i => r (θ_loo i)) - J₀ * ch10j_jackknifeVar θ_loo * J₀ᵀ‖ ≤
      (2 * ‖J₀‖ * ε_D + ε_D ^ 2) *
        ((((G : ℝ) - 1) / (G : ℝ)) * ∑ i : Fin G, ‖θ_loo i - θ_hat‖ ^ 2) := by
  intro L₀ J₀
  have hG_pos : 0 < (G : ℝ) := Nat.cast_pos.mpr hG
  have hG1_nn : 0 ≤ ((G : ℝ) - 1) / (G : ℝ) := by
    have : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    exact div_nonneg (by linarith) hG_pos.le
  let h_rem : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) := fun u => r u - L₀ u
  have hh_deriv : ∀ u ∈ Metric.ball θ₀ δ,
      HasFDerivWithinAt h_rem (fderiv ℝ r u - L₀) (Metric.ball θ₀ δ) u := fun u hu =>
    ((hdiff u hu).hasFDerivAt.sub L₀.hasFDerivAt).hasFDerivWithinAt
  let rem : Fin G → EuclideanSpace ℝ (Fin q) := fun i => h_rem (θ_loo i) - h_rem θ_hat
  have hrem_le : ∀ i : Fin G, ‖rem i‖ ≤ ε_D * ‖θ_loo i - θ_hat‖ := fun i =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hh_deriv hfderiv_le
      (convex_ball θ₀ δ) hhat (hloo i)
  let u_vec : Fin G → EuclideanSpace ℝ (Fin q) := fun i => L₀ (θ_loo i - ch10j_jackknifeMean θ_loo)
  let δ_vec : Fin G → EuclideanSpace ℝ (Fin q) := fun i => rem i - ch10j_jackknifeMean rem
  have h_decomp : ∀ i : Fin G,
      r (θ_loo i) - ch10j_jackknifeMean (fun j => r (θ_loo j)) = u_vec i + δ_vec i := by
    intro i
    have hmean_r : ch10j_jackknifeMean (fun j => r (θ_loo j)) =
        (r θ_hat - L₀ θ_hat) + L₀ (ch10j_jackknifeMean θ_loo) + ch10j_jackknifeMean rem := by
      have hpt : ∀ j : Fin G, r (θ_loo j) = (r θ_hat - L₀ θ_hat) + L₀ (θ_loo j) + rem j := by
        intro j; dsimp only [rem, h_rem]; abel
      dsimp only [ch10j_jackknifeMean]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← map_sum, map_smul]
      ext a
      simp only [PiLp.add_apply, PiLp.smul_apply, nsmul_eq_mul, smul_eq_mul]
      field_simp [hG_pos.ne']
    rw [hmean_r]
    dsimp only [u_vec, δ_vec, rem, h_rem]
    rw [map_sub]
    abel
  have hlin_jack : J₀ * ch10j_jackknifeVar θ_loo * J₀ᵀ =
      (((G : ℝ) - 1) / (G : ℝ)) •
        ∑ i : Fin G, Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp := by
    dsimp only [ch10j_jackknifeVar]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hu_eq : (u_vec i).ofLp = J₀ *ᵥ (θ_loo i - ch10j_jackknifeMean θ_loo).ofLp := by
      dsimp only [u_vec, J₀]
      conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L₀]
      exact ProbabilityTheory.ofLp_matrixToEuclideanCLMRect (clmToMatrix L₀)
        (θ_loo i - ch10j_jackknifeMean θ_loo)
    rw [hu_eq]
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => by ring
  rw [hlin_jack]
  dsimp only [ch10j_jackknifeVar]
  simp_rw [h_decomp]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hG1_nn, ← Finset.sum_sub_distrib]
  set S : ℝ := ∑ i : Fin G, ‖θ_loo i - θ_hat‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_u_sq : ∑ i : Fin G, ‖u_vec i‖ ^ 2 ≤ ‖J₀‖ ^ 2 * S := by
    calc ∑ i : Fin G, ‖u_vec i‖ ^ 2
        ≤ ∑ i : Fin G, (‖J₀‖ * ‖θ_loo i - ch10j_jackknifeMean θ_loo‖) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (clm_norm_le_frobenius L₀ _) 2
      _ = ‖J₀‖ ^ 2 * ∑ i : Fin G, ‖θ_loo i - ch10j_jackknifeMean θ_loo‖ ^ 2 := by
          simp_rw [mul_pow]; rw [← Finset.mul_sum]
      _ ≤ ‖J₀‖ ^ 2 * S :=
          mul_le_mul_of_nonneg_left (sum_norm_sub_jackknifeMean_sq_le hG θ_loo θ_hat) (sq_nonneg _)
  have hsum_δ_sq : ∑ i : Fin G, ‖δ_vec i‖ ^ 2 ≤ ε_D ^ 2 * S := by
    calc ∑ i : Fin G, ‖δ_vec i‖ ^ 2
        ≤ ∑ i : Fin G, ‖rem i‖ ^ 2 := sum_norm_sub_jackknifeMean_sq_le hG rem 0 |>.trans_eq (by simp)
      _ ≤ ∑ i : Fin G, (ε_D * ‖θ_loo i - θ_hat‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrem_le i) 2
      _ = ε_D ^ 2 * S := by simp_rw [mul_pow]; rw [← Finset.mul_sum]
  have hterm_le : ∀ i : Fin G,
      ‖Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
          Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp‖ ≤
        2 * (‖u_vec i‖ * ‖δ_vec i‖) + ‖δ_vec i‖ ^ 2 := by
    intro i
    have hexp : Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
        Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp =
        Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp +
          Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp +
          Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp := by
      ext a b; simp [Matrix.vecMulVec_apply]; ring
    rw [hexp]
    calc ‖Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp +
            Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp +
            Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp‖
        ≤ ‖Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp +
            Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp‖ +
          ‖Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp‖ := norm_add_le _ _
      _ ≤ ‖Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp‖ +
          ‖Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp‖ +
          ‖Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 2 * (‖u_vec i‖ * ‖δ_vec i‖) + ‖δ_vec i‖ ^ 2 := by
          simp only [frobenius_norm_vecMulVec, WithLp.toLp_ofLp]; ring
  have hcs_uδ : ∑ i : Fin G, ‖u_vec i‖ * ‖δ_vec i‖ ≤ ‖J₀‖ * ε_D * S := by
    have hsq := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖u_vec i‖) (fun i => ‖δ_vec i‖)).trans
      (mul_le_mul hsum_u_sq hsum_δ_sq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) hS_nn))
    have hrhs_eq : (‖J₀‖ ^ 2 * S) * (ε_D ^ 2 * S) = (‖J₀‖ * ε_D * S) ^ 2 := by ring
    rw [hrhs_eq] at hsq
    have hnn : 0 ≤ ‖J₀‖ * ε_D * S := mul_nonneg (mul_nonneg (norm_nonneg _) hεD) hS_nn
    have hlhs_nn : 0 ≤ ∑ i : Fin G, ‖u_vec i‖ * ‖δ_vec i‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hsum_diff : ‖∑ i : Fin G,
      (Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
        Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp)‖ ≤
      (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * S := by
    calc ‖∑ i : Fin G,
            (Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
              Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp)‖
        ≤ ∑ i : Fin G, (2 * (‖u_vec i‖ * ‖δ_vec i‖) + ‖δ_vec i‖ ^ 2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm_le i)
      _ = 2 * (∑ i : Fin G, ‖u_vec i‖ * ‖δ_vec i‖) + ∑ i : Fin G, ‖δ_vec i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (‖J₀‖ * ε_D * S) + ε_D ^ 2 * S := add_le_add (by linarith) hsum_δ_sq
      _ = (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * S := by ring
  calc (((G : ℝ) - 1) / (G : ℝ)) *
        ‖∑ i : Fin G,
          (Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
            Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp)‖
      ≤ (((G : ℝ) - 1) / (G : ℝ)) * ((2 * ‖J₀‖ * ε_D + ε_D ^ 2) * S) :=
        mul_le_mul_of_nonneg_left hsum_diff hG1_nn
    _ = (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * ((((G : ℝ) - 1) / (G : ℝ)) * S) := by ring

/-- ECON Result (10.3 jackknife for transformed OLS).
Under `Ch07.Assumption7_2 P Y X`, if `r : ℝ^k → ℝ^q` is differentiable on a neighborhood of
`β = Ch07.projCoef P (Y 0) (X 0)` with `ContinuousAt (fderiv ℝ r) β`, then the delete-one
jackknife variance estimator for `θ̂ = r(β̂)` satisfies:
1. `n • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) - Ch07.varHatTheta .hc3 Y X r n ω →p 0`, and
2. `n • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) →p Ch07.asympVarTheta P (Y 0) (X 0) r`. -/
theorem result_10_3_jackknife_transformed_ols
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_diff : ∀ᶠ u in 𝓝 (Ch07.projCoef P (Y 0) (X 0)), DifferentiableAt ℝ r u)
    (hr_cont : ContinuousAt (fderiv ℝ r) (Ch07.projCoef P (Y 0) (X 0))) :
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ) • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) -
          Ch07.varHatTheta .hc3 Y X r n ω)
      atTop (fun _ => 0) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)))
      atTop (fun _ => Ch07.asympVarTheta P (Y 0) (X 0) r) := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set J₀ := clmToMatrix (fderiv ℝ r β)
  have h1 : Ch07.Assumption7_1 P Y X :=
    ⟨h.indep, h.ident, h.memLp_Y.mono_exponent (by norm_num),
      h.memLp_X.mono_exponent (by norm_num), h.posDef_Q⟩
  have hβ_inm := (Ch07.theorem_7_1 h1).2.2.2.2
  have hQhat_inm := (Ch07.theorem_7_1 h1).1
  have hdet_pos : 0 < (Ch07.popGram P (X 0)).det := h.posDef_Q.det_pos
  have hdet_inm : TendstoInMeasure P (fun (n : ℕ) ω => (Ch07.sampleGram X n ω).det) atTop
      (fun _ => (Ch07.popGram P (X 0)).det) :=
    Ch06.theorem_6_6 (Continuous.matrix_det continuous_id).continuousAt hQhat_inm
  have hX_indep : iIndepFun X P := h.indep.comp (fun _ p => p.2) (fun _ => measurable_snd)
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => (h.ident i).comp measurable_snd
  have hlev_inm : TendstoInMeasure P (Ch07.maxLeverage X) atTop (fun _ => (0 : ℝ)) := by
    have h17 := (Ch07.theorem_7_17 hX_indep hX_ident h.posDef_Q le_rfl
      (by rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by norm_num]; exact h1.memLp_X)).1
    simpa [show (1 : ℝ) - 2 / 2 = 0 from by norm_num] using h17
  have hHC3_inm := (Ch07.theorem_7_7 h).2.2.2.2
  have hjack_β := (result_10_3_jackknife_hc3.2 h).2
  have hlin_inm : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ) • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) -
          J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω)) * J₀ᵀ)
      atTop (fun _ => 0) := by
    have htr_cont : Continuous (Matrix.trace : Matrix (Fin k) (Fin k) ℝ → ℝ) :=
      continuous_finsetSum Finset.univ fun a _ =>
        ((continuous_apply a).comp (continuous_apply a) : Continuous fun M : Matrix (Fin k) (Fin k) ℝ => M a a)
    have htr_hc3 : TendstoInMeasure P (fun (n : ℕ) ω => (Ch07.varHatHC3 Y X n ω).trace) atTop
        (fun _ => (Ch07.asympVarBeta P (Y 0) (X 0)).trace) :=
      Ch06.theorem_6_6 htr_cont.continuousAt hHC3_inm
    set M_tr : ℝ := |(Ch07.asympVarBeta P (Y 0) (X 0)).trace| + 1
    have hM_pos : 0 < M_tr := by dsimp [M_tr]; positivity
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    set ε_D : ℝ := min 1 (ε / (2 * (2 * ‖J₀‖ + 1) * M_tr))
    have hεD_pos : 0 < ε_D := lt_min one_pos (div_pos hε (by positivity))
    have hεD_prod : (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr < ε := by
      have hεD_le1 : ε_D ≤ 1 := min_le_left _ _
      have hεD_le2 : ε_D ≤ ε / (2 * (2 * ‖J₀‖ + 1) * M_tr) := min_le_right _ _
      have hsq : ε_D ^ 2 ≤ ε_D := by nlinarith
      calc (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr
          ≤ ((2 * ‖J₀‖ + 1) * ε_D) * M_tr :=
            mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
        _ ≤ ((2 * ‖J₀‖ + 1) * (ε / (2 * (2 * ‖J₀‖ + 1) * M_tr))) * M_tr :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hεD_le2 (by positivity)) hM_pos.le
        _ = ε / 2 := by
            have hne1 : 2 * ‖J₀‖ + 1 ≠ 0 := by positivity
            field_simp [hne1, hM_pos.ne']
        _ < ε := half_lt_self hε
    obtain ⟨δ, hδ_pos, hball_diff, hball_fderiv⟩ :
        ∃ δ > 0, (∀ u ∈ Metric.ball β δ, DifferentiableAt ℝ r u) ∧
          (∀ u ∈ Metric.ball β δ, ‖fderiv ℝ r u - fderiv ℝ r β‖ ≤ ε_D) := by
      obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.eventually_nhds_iff_ball.mp hr_diff
      obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.eventually_nhds_iff_ball.mp
        (hr_cont.eventually (Metric.ball_mem_nhds (fderiv ℝ r β) hεD_pos))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu => hd₁ u (Metric.ball_subset_ball (min_le_left _ _) hu),
        fun u hu => ?_⟩
      have hlt := hd₂ u (Metric.ball_subset_ball (min_le_right _ _) hu)
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hb_det := (tendstoInMeasure_iff_norm.mp hdet_inm) ((Ch07.popGram P (X 0)).det / 2)
      (half_pos hdet_pos)
    have hb_lev := (tendstoInMeasure_iff_norm.mp hlev_inm) (1 / 2) (by norm_num)
    have hb_β := (tendstoInMeasure_iff_norm.mp hβ_inm) (δ / 2) (half_pos hδ_pos)
    have hb_tr := (tendstoInMeasure_iff_norm.mp htr_hc3) 1 one_pos
    have hsum4 : Tendsto (fun n =>
        P {ω | (Ch07.popGram P (X 0)).det / 2 ≤ ‖(Ch07.sampleGram X n ω).det - (Ch07.popGram P (X 0)).det‖} +
        P {ω | (1 / 2 : ℝ) ≤ ‖Ch07.maxLeverage X n ω - 0‖} +
        P {ω | δ / 2 ≤ ‖Ch07.olsEstimator Y X n ω - β‖} +
        P {ω | (1 : ℝ) ≤ ‖(Ch07.varHatHC3 Y X n ω).trace - (Ch07.asympVarBeta P (Y 0) (X 0)).trace‖})
        atTop (𝓝 0) := by
      simpa using ((hb_det.add hb_lev).add hb_β).add hb_tr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum4
      (Eventually.of_forall fun _ => zero_le) ?_
    -- Choose `N` so `(N : ℝ)⁻¹ * M_tr < (δ / 2) ^ 2`
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M_tr / ((δ / 2) ^ 2))
    filter_upwards [eventually_ge_atTop (max 2 N₀)] with n hn_max
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_max
    have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn_max
    have hn1 : 1 ≤ n := by omega
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨⟨hdet_good, hlev_good⟩, hβ_good⟩, htr_good⟩ := hnot
    let Xmat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X (i : ℕ) ω a
    let yvec : Fin n → ℝ := fun i => Y (i : ℕ) ω
    have hXtX : Xmatᵀ * Xmat = (n : ℝ) • Ch07.sampleGram X n ω := by
      ext a b
      simp only [Xmat, Ch07.sampleGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
      rw [mul_inv_cancel_left₀ hn_ne]
    have hdet_Qhat_pos : 0 < (Ch07.sampleGram X n ω).det := by
      rw [Real.norm_eq_abs] at hdet_good; linarith [(abs_lt.mp hdet_good).1]
    have hXpd : (Xmatᵀ * Xmat).PosDef := by
      rw [Ch03.posDef_transpose_mul_self_iff]
      have hdet_XtX_ne : (Xmatᵀ * Xmat).det ≠ 0 := by
        rw [hXtX, Matrix.det_smul, Fintype.card_fin]
        exact mul_ne_zero (pow_ne_zero k hn_ne) hdet_Qhat_pos.ne'
      intro u v huv
      by_contra hne
      have hker : Xmat *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      exact hdet_XtX_ne
        ((Ch03.result_3_24_collinearity_nonuniqueness Xmat).1 ⟨u - v, sub_ne_zero.mpr hne, hker⟩).1
    have hlev_eq : ∀ i : Fin n, Ch03.lev Xmat i = Ch07.leverage X n (i : ℕ) ω := by
      intro i
      rw [Ch03.lev_eq_quadForm, Ch07.leverage_eq_inv_mul_sampleGram X hn1 (i : ℕ) ω,
        hXtX, Ch07.matrix_smul_inv hn_ne, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rfl
    have hlev_lt_one : ∀ i : Fin n, Ch03.lev Xmat i < 1 := by
      intro i
      rw [hlev_eq i]
      have hi_nn : 0 ≤ Ch07.leverage X n (i : ℕ) ω := Ch07.leverage_nonneg X n (i : ℕ) ω
      have hmax_nn : 0 ≤ Ch07.maxLeverage X n ω := NNReal.coe_nonneg _
      have hi_le : Ch07.leverage X n (i : ℕ) ω ≤ Ch07.maxLeverage X n ω := by
        have hle_nn := Finset.le_sup (f := fun j => ‖Ch07.leverage X n j ω‖₊) (Finset.mem_range.mpr i.2)
        have hc := NNReal.coe_le_coe.mpr hle_nn
        rwa [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hi_nn] at hc
      have hmax_lt : Ch07.maxLeverage X n ω < 1 / 2 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hmax_nn] using hlev_good
      linarith
    have hloo_match : ch10j_olsLooEstimator Y X n ω = fun i => WithLp.toLp 2 (Ch03.looCoef Xmat yvec i) := by
      ext i a
      dsimp only [ch10j_olsLooEstimator, Ch03.looCoef]
      have hG_eq : (∑ j ∈ (Finset.range n).erase (i : ℕ), Matrix.of fun r' s' => X j ω r' * X j ω s') =
          Xmatᵀ * Xmat - Matrix.vecMulVec (Xmat i) (Xmat i) := by
        ext r' s'
        simp only [Xmat, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.sum_apply]
        rw [eq_sub_iff_add_eq,
          Finset.sum_erase_add (Finset.range n) (fun j => X j ω r' * X j ω s') (Finset.mem_range.mpr i.2),
          ← Fin.sum_univ_eq_sum_range (fun j => X j ω r' * X j ω s')]
      have hrhs_eq : (∑ j ∈ (Finset.range n).erase (i : ℕ), Y j ω • X j ω).ofLp =
          Xmatᵀ *ᵥ yvec - yvec i • Xmat i := by
        ext r'
        simp only [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, Xmat, yvec,
          Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Pi.smul_apply]
        rw [eq_sub_iff_add_eq,
          Finset.sum_erase_add (Finset.range n) (fun j => Y j ω * X j ω r') (Finset.mem_range.mpr i.2),
          ← Fin.sum_univ_eq_sum_range (fun j => Y j ω * X j ω r')]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hG_eq, hrhs_eq]
    have hols_match : (Ch07.olsEstimator Y X n ω).ofLp = Ch03.olsCoef Xmat yvec := by
      dsimp only [Ch07.olsEstimator, Ch03.olsCoef]
      rw [hXtX, Ch07.matrix_smul_inv hn_ne, Matrix.smul_mulVec]
      ext a
      simp only [Ch07.sampleCross, PiLp.smul_apply, euclideanSpace_sum_apply, smul_eq_mul,
        Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Xmat, yvec, Matrix.of_apply]
      simp_rw [← Fin.sum_univ_eq_sum_range (fun j => Y j ω * X j ω _)]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    have hres_match : ∀ i : Fin n, Ch03.olsResid Xmat yvec i = Ch07.olsResidual Y X n (i : ℕ) ω := by
      intro i
      dsimp only [Ch03.olsResid, Ch03.olsFitted, Ch07.olsResidual, Xmat, yvec]
      rw [← hols_match]
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    have hhc3_match : (n : ℝ) • Ch04.ch04b_hc3 Xmat yvec = Ch07.varHatHC3 Y X n ω := by
      dsimp only [Ch04.ch04b_hc3, Ch07.varHatHC3, Ch07.omegaTilde]
      rw [hXtX, Ch07.matrix_smul_inv hn_ne]
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        Matrix.of_apply, smul_eq_mul, hlev_eq, hres_match, Xmat]
      simp_rw [← Fin.sum_univ_eq_sum_range
        (fun j => (((1 - Ch07.leverage X n j ω) ^ 2)⁻¹ * Ch07.olsResidual Y X n j ω ^ 2) *
          (X j ω _ * X j ω _))]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ =>
        Finset.sum_congr rfl fun i _ => ?_
      have hinv2 : ((1 - Ch07.leverage X n (i : ℕ) ω)⁻¹) ^ 2 =
          ((1 - Ch07.leverage X n (i : ℕ) ω) ^ 2)⁻¹ := inv_pow _ 2
      rw [hinv2]
      field_simp [hn_ne]
    have hsum_loo_sq : ∑ i : Fin n,
        ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ ^ 2 =
        (n : ℝ)⁻¹ * (Ch07.varHatHC3 Y X n ω).trace := by
      have hdiff_i : ∀ i : Fin n,
          (ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω).ofLp =
            -((Xmatᵀ * Xmat)⁻¹ *ᵥ (Ch03.looError Xmat yvec i • Xmat i)) := by
        intro i
        rw [hloo_match]
        ext a
        have hols_a := congr_fun hols_match a
        have h37 := congr_fun (Ch03.theorem_3_7 hXpd (hlev_lt_one i) yvec).1 a
        simp only [PiLp.sub_apply, hols_a, h37, Matrix.mulVec_smul,
          Pi.sub_apply, Pi.neg_apply]
        ring
      have houter : Ch04.ch04b_hc3 Xmat yvec = ∑ i : Fin n,
          Matrix.vecMulVec ((Xmatᵀ * Xmat)⁻¹ *ᵥ (Ch03.looError Xmat yvec i • Xmat i))
            ((Xmatᵀ * Xmat)⁻¹ *ᵥ (Ch03.looError Xmat yvec i • Xmat i)) := by
        have hGsym : ((Xmatᵀ * Xmat)⁻¹)ᵀ = (Xmatᵀ * Xmat)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
        dsimp only [Ch04.ch04b_hc3]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(Ch03.theorem_3_7 hXpd (hlev_lt_one i) yvec).2]
        ext a b
        have hsym_ab : ∀ r' s' : Fin k, (Xmatᵀ * Xmat)⁻¹ r' s' = (Xmatᵀ * Xmat)⁻¹ s' r' :=
          fun r' s' => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hGsym s') r'
        simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => ?_
        rw [hsym_ab b r']
        ring
      have htr_hc3_eq : (Ch04.ch04b_hc3 Xmat yvec).trace =
          ∑ i : Fin n, ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ ^ 2 := by
        rw [houter, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PiLp.norm_sq_eq_of_L2]
        have hdi := hdiff_i i
        simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hda := congr_fun hdi a
        rw [hda, Pi.neg_apply, Real.norm_eq_abs, abs_neg, sq_abs, sq]
      rw [← hhc3_match, Matrix.trace_smul, smul_eq_mul, htr_hc3_eq, inv_mul_cancel_left₀ hn_ne]
    have htr_le : (Ch07.varHatHC3 Y X n ω).trace < M_tr := by
      rw [Real.norm_eq_abs] at htr_good
      have h1' := (abs_lt.mp htr_good).2
      dsimp only [M_tr]
      linarith [le_abs_self (Ch07.asympVarBeta P (Y 0) (X 0)).trace]
    have hhat_ball : Ch07.olsEstimator Y X n ω ∈ Metric.ball β δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hβ_good]
    have hloo_ball : ∀ i : Fin n, ch10j_olsLooEstimator Y X n ω i ∈ Metric.ball β δ := by
      intro i
      have hi_sq : ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ ^ 2 < (δ / 2) ^ 2 := by
        have hi_le_sum : ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ ^ 2 ≤
            ∑ j : Fin n, ‖ch10j_olsLooEstimator Y X n ω j - Ch07.olsEstimator Y X n ω‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun j => ‖ch10j_olsLooEstimator Y X n ω j - Ch07.olsEstimator Y X n ω‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hsum_loo_sq] at hi_le_sum
        have hN_lt : M_tr / ((δ / 2) ^ 2) < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
        have hinv_M : (n : ℝ)⁻¹ * M_tr < (δ / 2) ^ 2 := by
          rw [div_lt_iff₀ (by positivity)] at hN_lt
          rw [inv_mul_lt_iff₀ hn_pos]
          linarith
        calc ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ ^ 2
            ≤ (n : ℝ)⁻¹ * (Ch07.varHatHC3 Y X n ω).trace := hi_le_sum
          _ ≤ (n : ℝ)⁻¹ * M_tr := mul_le_mul_of_nonneg_left htr_le.le (inv_nonneg.mpr hn_pos.le)
          _ < (δ / 2) ^ 2 := hinv_M
      have hi_lt : ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ < δ / 2 := by
        nlinarith [norm_nonneg (ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω)]
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖ch10j_olsLooEstimator Y X n ω i - β‖
          ≤ ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ +
            ‖Ch07.olsEstimator Y X n ω - β‖ := by
            simpa using norm_add_le (ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω)
              (Ch07.olsEstimator Y X n ω - β)
        _ < δ / 2 + δ / 2 := add_lt_add hi_lt hβ_good
        _ = δ := add_halves δ
    -- Apply `jackknife_linearization_bound`.
    have hbound := jackknife_linearization_bound hn1 hεD_pos.le hball_diff hball_fderiv
      hhat_ball hloo_ball
    have hmul_n : ‖(n : ℝ) • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) -
        J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω)) * J₀ᵀ‖ ≤
        (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr := by
      have hrew : (n : ℝ) • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) -
          J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω)) * J₀ᵀ =
          (n : ℝ) • (ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) -
            J₀ * ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) * J₀ᵀ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
      have hn1_le : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; linarith
      have hn1_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        exact div_nonneg (by linarith) hn_pos.le
      calc (n : ℝ) * ‖ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)) -
              J₀ * ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω) * J₀ᵀ‖
          ≤ (n : ℝ) * ((2 * ‖J₀‖ * ε_D + ε_D ^ 2) *
              ((((n : ℝ) - 1) / (n : ℝ)) *
                ∑ i : Fin n, ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hbound hn_pos.le
        _ = (2 * ‖J₀‖ * ε_D + ε_D ^ 2) *
              ((((n : ℝ) - 1) / (n : ℝ)) * (Ch07.varHatHC3 Y X n ω).trace) := by
            rw [hsum_loo_sq]
            have : (n : ℝ) * ((2 * ‖J₀‖ * ε_D + ε_D ^ 2) *
                ((((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ)⁻¹ * (Ch07.varHatHC3 Y X n ω).trace))) =
                (2 * ‖J₀‖ * ε_D + ε_D ^ 2) *
                  ((((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) * ((n : ℝ)⁻¹ * (Ch07.varHatHC3 Y X n ω).trace))) := by ring
            rw [this, mul_inv_cancel_left₀ hn_ne]
        _ ≤ (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * (1 * M_tr) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htr_nn : 0 ≤ ∑ i : Fin n, ‖ch10j_olsLooEstimator Y X n ω i - Ch07.olsEstimator Y X n ω‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have htr_hc3_nn : 0 ≤ (Ch07.varHatHC3 Y X n ω).trace := by
              rw [hsum_loo_sq] at htr_nn
              exact nonneg_of_mul_nonneg_right htr_nn (inv_pos.mpr hn_pos)
            exact mul_le_mul hn1_le htr_le.le htr_hc3_nn zero_le_one
        _ = (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr := by ring
    simp only [Set.mem_ofPred_eq, sub_zero] at hω
    linarith
  let congFixed : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ := fun V => J₀ * V * J₀ᵀ
  have hcongFixed_cont : Continuous congFixed := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [congFixed, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have hc : Continuous (fun V : Matrix (Fin k) (Fin k) ℝ => V b a) :=
      (continuous_apply a).comp (continuous_apply b)
    exact (continuous_const.mul hc).mul continuous_const
  have hJ_jack_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_olsLooEstimator Y X n ω)) * J₀ᵀ)
      atTop (fun _ => Ch07.asympVarTheta P (Y 0) (X 0) r) := by
    have hm := tendstoInMeasure_comp_continuousAt_const (h := congFixed)
      hcongFixed_cont.continuousAt hjack_β
    refine hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => ?_)
    dsimp only [congFixed, Ch07.asympVarTheta, Ch07.gradTransposed, J₀, β]
    rw [Matrix.transpose_transpose]
  have hjack_r_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) • ch10j_jackknifeVar (fun i => r (ch10j_olsLooEstimator Y X n ω i)))
      atTop (fun _ => Ch07.asympVarTheta P (Y 0) (X 0) r) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hlin_inm hJ_jack_inm)
    exact hm.congr (fun n => Eventually.of_forall fun ω => by simp)
      (Eventually.of_forall fun _ => by simp)
  have hvarHatTheta_inm : TendstoInMeasure P (Ch07.varHatTheta .hc3 Y X r)
      atTop (fun _ => Ch07.asympVarTheta P (Y 0) (X 0) r) := by
    have hR_inm : TendstoInMeasure P (fun (n : ℕ) ω => Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω))
        atTop (fun _ => Ch07.gradTransposed r β) := by
      rw [Ch07.tendstoInMeasure_matrix_iff_entry]
      intro a j
      have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
        (continuous_clmToMatrix_apply j a).continuousAt.comp hr_cont
      exact tendstoInMeasure_comp_continuousAt_const
        (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
    let congMap : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ :=
      fun p => p.1ᵀ * p.2 * p.1
    have hcong_cont : Continuous congMap := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ => ?_
      have hc1 : Continuous (fun p : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 b i) :=
        (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
      have hc2 : Continuous (fun p : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ => p.2 b a) :=
        (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
      have hc3 : Continuous (fun p : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 a j) :=
        (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
      exact (hc1.mul hc2).mul hc3
    have hm := tendstoInMeasure_comp_continuousAt_const (h := congMap)
      hcong_cont.continuousAt (tendstoInMeasure_prodMk_const hR_inm hHC3_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  refine ⟨?_, hjack_r_inm⟩
  have hsub := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ => p.1 - p.2)
    (continuous_fst.sub continuous_snd).continuousAt
    (tendstoInMeasure_prodMk_const hjack_r_inm hvarHatTheta_inm)
  exact hsub.congr (fun _ => Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => sub_self _)

/-- ECON Result (10.3 smooth functions of sample means).
For i.i.d. random vectors `W : ℕ → Ω → EuclideanSpace ℝ (Fin d)` with `MemLp (W 0) 2 P` and
mean `μ = ∫ ω, W 0 ω ∂P`, if `g : ℝ^d → ℝ^q` is differentiable on a neighborhood of `μ` with
`ContinuousAt (fderiv ℝ g) μ`, then the delete-one jackknife variance estimator of `θ̂ = g(W̄)`
satisfies:
1. `n • ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω) i)) →p
   clmToMatrix (fderiv ℝ g μ) * covMatrix (W 0) P * (clmToMatrix (fderiv ℝ g μ))ᵀ`, and
2. its difference from the plug-in delta-method covariance estimator
   `Hansen_PSE.Ch08.pluginAsympCov id g W n ω` converges in probability to `0`. -/
theorem result_10_3_smooth_functions_sample_means
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d q : ℕ} {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun W P) (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hL2 : MemLp (W 0) 2 P)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    (hg_diff : ∀ᶠ u in 𝓝 (∫ ω, W 0 ω ∂P), DifferentiableAt ℝ g u)
    (hg_cont : ContinuousAt (fderiv ℝ g) (∫ ω, W 0 ω ∂P)) :
    let μ := ∫ ω, W 0 ω ∂P
    let J₀ := clmToMatrix (fderiv ℝ g μ)
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ) • ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω) i)))
      atTop (fun _ => J₀ * covMatrix (W 0) P * J₀ᵀ) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ) • ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω) i)) -
          Hansen_PSE.Ch08.pluginAsympCov id g W n ω)
      atTop (fun _ => 0) := by
  intro μ J₀
  have hW_int : Integrable (W 0) P := hL2.integrable one_le_two
  have hWbar_inm : TendstoInMeasure P (Hansen_PSE.Ch08.pluginSampleMean id W) atTop (fun _ => μ) := by
    have h61 := Ch06.theorem_6_1 hindep hident hW_int
    refine h61.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [Hansen_PSE.Ch08.pluginSampleMean]
  have hVhat_entry := Hansen_PSE.Ch08.theorem_8_10_sampleCov hindep hident measurable_id hL2
  have hVhat_inm : TendstoInMeasure P (Hansen_PSE.Ch08.pluginSampleCov id W) atTop
      (fun _ => covMatrix (W 0) P) :=
    (Ch07.tendstoInMeasure_matrix_iff_entry).mpr hVhat_entry
  have hjack_mean_eq : ∀ {n : ℕ} (_hn : 2 ≤ n) (ω : Ω),
      (n : ℝ) • ch10j_jackknifeVar (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω)) =
        Hansen_PSE.Ch08.pluginSampleCov id W n ω := by
    intro n hn ω
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have h4 := (result_10_3_jackknife_variance_mean hn (fun j : Fin n => W (j : ℕ) ω)).2.2.2
    rw [h4, smul_smul]
    ext a b
    have hWbar_eq : ∀ c : Fin d,
        ((n : ℝ)⁻¹ • ∑ j : Fin n, W (j : ℕ) ω) c =
          Hansen_PSE.Ch08.pluginSampleMean id W n ω c := by
      intro c
      simp only [Hansen_PSE.Ch08.pluginSampleMean, id_eq, PiLp.smul_apply,
        euclideanSpace_sum_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j => W j ω c)]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.sub_apply,
      hWbar_eq a, hWbar_eq b, Hansen_PSE.Ch08.pluginSampleCov, Matrix.of_apply, id_eq, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (W j ω a - Hansen_PSE.Ch08.pluginSampleMean id W n ω a) *
        (W j ω b - Hansen_PSE.Ch08.pluginSampleMean id W n ω b))]
    have hcoef : (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))⁻¹ = ((n : ℝ) - 1)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    rw [hcoef]
  have hjack_W_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) • ch10j_jackknifeVar (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω)))
      atTop (fun _ => covMatrix (W 0) P) := by
    refine hVhat_inm.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Eventually.of_forall fun ω => (hjack_mean_eq hn ω).symm
  have hlin_inm : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ) • ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω) i)) -
          J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω))) * J₀ᵀ)
      atTop (fun _ => 0) := by
    have htr_cont : Continuous (Matrix.trace : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
      continuous_finsetSum Finset.univ fun a _ =>
        ((continuous_apply a).comp (continuous_apply a) : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M a a)
    have htr_Vhat : TendstoInMeasure P (fun (n : ℕ) ω => (Hansen_PSE.Ch08.pluginSampleCov id W n ω).trace)
        atTop (fun _ => (covMatrix (W 0) P).trace) :=
      Ch06.theorem_6_6 htr_cont.continuousAt hVhat_inm
    set M_tr : ℝ := |(covMatrix (W 0) P).trace| + 1
    have hM_pos : 0 < M_tr := by dsimp [M_tr]; positivity
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    set ε_D : ℝ := min 1 (ε / (2 * (2 * ‖J₀‖ + 1) * M_tr))
    have hεD_pos : 0 < ε_D := lt_min one_pos (div_pos hε (by positivity))
    have hεD_prod : (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr < ε := by
      have hεD_le1 : ε_D ≤ 1 := min_le_left _ _
      have hεD_le2 : ε_D ≤ ε / (2 * (2 * ‖J₀‖ + 1) * M_tr) := min_le_right _ _
      have hsq : ε_D ^ 2 ≤ ε_D := by nlinarith
      calc (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr
          ≤ ((2 * ‖J₀‖ + 1) * ε_D) * M_tr :=
            mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
        _ ≤ ((2 * ‖J₀‖ + 1) * (ε / (2 * (2 * ‖J₀‖ + 1) * M_tr))) * M_tr :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hεD_le2 (by positivity)) hM_pos.le
        _ = ε / 2 := by
            have hne1 : 2 * ‖J₀‖ + 1 ≠ 0 := by positivity
            field_simp [hne1, hM_pos.ne']
        _ < ε := half_lt_self hε
    obtain ⟨δ, hδ_pos, hball_diff, hball_fderiv⟩ :
        ∃ δ > 0, (∀ u ∈ Metric.ball μ δ, DifferentiableAt ℝ g u) ∧
          (∀ u ∈ Metric.ball μ δ, ‖fderiv ℝ g u - fderiv ℝ g μ‖ ≤ ε_D) := by
      obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.eventually_nhds_iff_ball.mp hg_diff
      obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.eventually_nhds_iff_ball.mp
        (hg_cont.eventually (Metric.ball_mem_nhds (fderiv ℝ g μ) hεD_pos))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu => hd₁ u (Metric.ball_subset_ball (min_le_left _ _) hu),
        fun u hu => ?_⟩
      have hlt := hd₂ u (Metric.ball_subset_ball (min_le_right _ _) hu)
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hb_Wbar := (tendstoInMeasure_iff_norm.mp hWbar_inm) (δ / 2) (half_pos hδ_pos)
    have hb_tr := (tendstoInMeasure_iff_norm.mp htr_Vhat) 1 one_pos
    have hsum2 : Tendsto (fun n =>
        P {ω | δ / 2 ≤ ‖Hansen_PSE.Ch08.pluginSampleMean id W n ω - μ‖} +
        P {ω | (1 : ℝ) ≤ ‖(Hansen_PSE.Ch08.pluginSampleCov id W n ω).trace - (covMatrix (W 0) P).trace‖})
        atTop (𝓝 0) := by
      simpa using hb_Wbar.add hb_tr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum2
      (Eventually.of_forall fun _ => zero_le) ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M_tr / ((δ / 2) ^ 2) + 1)
    filter_upwards [eventually_ge_atTop (max 2 N₀)] with n hn_max
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_max
    have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn_max
    have hn1 : 1 ≤ n := by omega
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    obtain ⟨hWbar_good, htr_good⟩ := hnot
    set W_fin : Fin n → EuclideanSpace ℝ (Fin d) := fun j => W (j : ℕ) ω
    set Wbar : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ j : Fin n, W_fin j
    have hWbar_match : Wbar = Hansen_PSE.Ch08.pluginSampleMean id W n ω := by
      ext a
      simp only [Wbar, W_fin, Hansen_PSE.Ch08.pluginSampleMean, id_eq, PiLp.smul_apply,
        euclideanSpace_sum_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j => W j ω a)]
    have hsum_loo_sq : ∑ i : Fin n, ‖ch10j_looSampleMean W_fin i - Wbar‖ ^ 2 =
        ((n : ℝ) - 1)⁻¹ * (Hansen_PSE.Ch08.pluginSampleCov id W n ω).trace := by
      have h3 : ∀ i : Fin n, ch10j_looSampleMean W_fin i - Wbar = ((n : ℝ) - 1)⁻¹ • (Wbar - W_fin i) :=
        (result_10_3_jackknife_variance_mean hn2 W_fin).2.2.1
      have hterm_sq : ∀ i : Fin n,
          ‖ch10j_looSampleMean W_fin i - Wbar‖ ^ 2 = (((n : ℝ) - 1)⁻¹) ^ 2 * ‖W_fin i - Wbar‖ ^ 2 := by
        intro i
        rw [h3 i, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1_pos), mul_pow,
          norm_sub_rev]
      simp_rw [hterm_sq, ← Finset.mul_sum]
      have htr_eq : (Hansen_PSE.Ch08.pluginSampleCov id W n ω).trace =
          ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, ‖W_fin i - Wbar‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Hansen_PSE.Ch08.pluginSampleCov, Matrix.of_apply,
          id_eq, PiLp.norm_sq_eq_of_L2]
        rw [← Finset.mul_sum]
        congr 1
        have hconv_sum : ∀ a : Fin d,
            (∑ j ∈ Finset.range n,
              (W j ω a - Hansen_PSE.Ch08.pluginSampleMean id W n ω a) *
                (W j ω a - Hansen_PSE.Ch08.pluginSampleMean id W n ω a)) =
            ∑ j : Fin n, (W_fin j a - Wbar a) * (W_fin j a - Wbar a) := by
          intro a
          rw [← Fin.sum_univ_eq_sum_range
            (fun j => (W j ω a - Hansen_PSE.Ch08.pluginSampleMean id W n ω a) *
              (W j ω a - Hansen_PSE.Ch08.pluginSampleMean id W n ω a))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hWbar_match]
        simp_rw [hconv_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sq]
      rw [htr_eq]
      ring
    have htr_le : (Hansen_PSE.Ch08.pluginSampleCov id W n ω).trace < M_tr := by
      rw [Real.norm_eq_abs] at htr_good
      have h1' := (abs_lt.mp htr_good).2
      dsimp only [M_tr]
      linarith [le_abs_self (covMatrix (W 0) P).trace]
    have hhat_ball : Wbar ∈ Metric.ball μ δ := by
      rw [hWbar_match, Metric.mem_ball, dist_eq_norm]
      linarith [hWbar_good]
    have hloo_ball : ∀ i : Fin n, ch10j_looSampleMean W_fin i ∈ Metric.ball μ δ := by
      intro i
      have hi_sq : ‖ch10j_looSampleMean W_fin i - Wbar‖ ^ 2 < (δ / 2) ^ 2 := by
        have hi_le_sum : ‖ch10j_looSampleMean W_fin i - Wbar‖ ^ 2 ≤
            ∑ j : Fin n, ‖ch10j_looSampleMean W_fin j - Wbar‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖ch10j_looSampleMean W_fin j - Wbar‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hsum_loo_sq] at hi_le_sum
        have hN_lt : M_tr / ((δ / 2) ^ 2) + 1 < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
        have hN_lt1 : M_tr / ((δ / 2) ^ 2) < (n : ℝ) - 1 := by linarith
        have hinv_M : ((n : ℝ) - 1)⁻¹ * M_tr < (δ / 2) ^ 2 := by
          rw [div_lt_iff₀ (by positivity)] at hN_lt1
          rw [inv_mul_lt_iff₀ hn1_pos]
          linarith
        calc ‖ch10j_looSampleMean W_fin i - Wbar‖ ^ 2
            ≤ ((n : ℝ) - 1)⁻¹ * (Hansen_PSE.Ch08.pluginSampleCov id W n ω).trace := hi_le_sum
          _ ≤ ((n : ℝ) - 1)⁻¹ * M_tr := mul_le_mul_of_nonneg_left htr_le.le (inv_nonneg.mpr hn1_pos.le)
          _ < (δ / 2) ^ 2 := hinv_M
      have hi_lt : ‖ch10j_looSampleMean W_fin i - Wbar‖ < δ / 2 := by
        nlinarith [norm_nonneg (ch10j_looSampleMean W_fin i - Wbar)]
      rw [Metric.mem_ball, dist_eq_norm]
      have hWg : ‖Wbar - μ‖ < δ / 2 := by rwa [hWbar_match]
      calc ‖ch10j_looSampleMean W_fin i - μ‖
          ≤ ‖ch10j_looSampleMean W_fin i - Wbar‖ + ‖Wbar - μ‖ := by
            simpa using norm_add_le (ch10j_looSampleMean W_fin i - Wbar) (Wbar - μ)
        _ < δ / 2 + δ / 2 := add_lt_add hi_lt hWg
        _ = δ := add_halves δ
    have hbound := jackknife_linearization_bound hn1 hεD_pos.le hball_diff hball_fderiv
      hhat_ball hloo_ball
    have hmul_n : ‖(n : ℝ) • ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean W_fin i)) -
        J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_looSampleMean W_fin)) * J₀ᵀ‖ ≤
        (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr := by
      have hrew : (n : ℝ) • ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean W_fin i)) -
          J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_looSampleMean W_fin)) * J₀ᵀ =
          (n : ℝ) • (ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean W_fin i)) -
            J₀ * ch10j_jackknifeVar (ch10j_looSampleMean W_fin) * J₀ᵀ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
      calc (n : ℝ) * ‖ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean W_fin i)) -
              J₀ * ch10j_jackknifeVar (ch10j_looSampleMean W_fin) * J₀ᵀ‖
          ≤ (n : ℝ) * ((2 * ‖J₀‖ * ε_D + ε_D ^ 2) *
              ((((n : ℝ) - 1) / (n : ℝ)) * ∑ i : Fin n, ‖ch10j_looSampleMean W_fin i - Wbar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hbound hn_pos.le
        _ = (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * (Hansen_PSE.Ch08.pluginSampleCov id W n ω).trace := by
            rw [hsum_loo_sq]
            field_simp [hn_ne, hn1_ne]
        _ ≤ (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * M_tr :=
            mul_le_mul_of_nonneg_left htr_le.le (by positivity)
    simp only [Set.mem_ofPred_eq, sub_zero] at hω
    linarith
  let congFixed : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin q) (Fin q) ℝ := fun V => J₀ * V * J₀ᵀ
  have hcongFixed_cont : Continuous congFixed := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [congFixed, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have hc : Continuous (fun V : Matrix (Fin d) (Fin d) ℝ => V b a) :=
      (continuous_apply a).comp (continuous_apply b)
    exact (continuous_const.mul hc).mul continuous_const
  have hJ_jack_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => J₀ * ((n : ℝ) • ch10j_jackknifeVar (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω))) * J₀ᵀ)
      atTop (fun _ => J₀ * covMatrix (W 0) P * J₀ᵀ) :=
    tendstoInMeasure_comp_continuousAt_const (h := congFixed)
      hcongFixed_cont.continuousAt hjack_W_inm
  have hjack_g_inm : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        (n : ℝ) • ch10j_jackknifeVar (fun i : Fin n => g (ch10j_looSampleMean (fun j : Fin n => W (j : ℕ) ω) i)))
      atTop (fun _ => J₀ * covMatrix (W 0) P * J₀ᵀ) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hlin_inm hJ_jack_inm)
    exact hm.congr (fun n => Eventually.of_forall fun ω => by simp)
      (Eventually.of_forall fun _ => by simp)
  have hplugin_inm : TendstoInMeasure P (Hansen_PSE.Ch08.pluginAsympCov id g W)
      atTop (fun _ => J₀ * covMatrix (W 0) P * J₀ᵀ) := by
    have hH_inm : TendstoInMeasure P (Hansen_PSE.Ch08.pluginTransposedJacobian id g W)
        atTop (fun _ => J₀ᵀ) := by
      rw [Ch07.tendstoInMeasure_matrix_iff_entry]
      intro a j
      have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ g b) j a) μ :=
        (continuous_clmToMatrix_apply j a).continuousAt.comp hg_cont
      exact tendstoInMeasure_comp_continuousAt_const
        (h := fun b => clmToMatrix (fderiv ℝ g b) j a) hcont hWbar_inm
    let congMap : Matrix (Fin d) (Fin q) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin q) (Fin q) ℝ :=
      fun p => p.1ᵀ * p.2 * p.1
    have hcong_cont : Continuous congMap := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ => ?_
      have hc1 : Continuous (fun p : Matrix (Fin d) (Fin q) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 b i) :=
        (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
      have hc2 : Continuous (fun p : Matrix (Fin d) (Fin q) ℝ × Matrix (Fin d) (Fin d) ℝ => p.2 b a) :=
        (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
      have hc3 : Continuous (fun p : Matrix (Fin d) (Fin q) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 a j) :=
        (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
      exact (hc1.mul hc2).mul hc3
    have hm := tendstoInMeasure_comp_continuousAt_const (h := congMap)
      hcong_cont.continuousAt (tendstoInMeasure_prodMk_const hH_inm hVhat_inm)
    refine hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => ?_)
    simp [congMap, Matrix.transpose_transpose]
  refine ⟨hjack_g_inm, ?_⟩
  have hsub := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ => p.1 - p.2)
    (continuous_fst.sub continuous_snd).continuousAt
    (tendstoInMeasure_prodMk_const hjack_g_inm hplugin_inm)
  exact hsub.congr (fun _ => Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => sub_self _)

/-! ### Shared auxiliary lemmas -/

private lemma tendstoInMeasure_comp_continuousAt_const_cl
    {Ω E F : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {f : ℕ → Ω → E} {a : E} {h : E → F}
    (hh : ContinuousAt h a)
    (hf : TendstoInMeasure P f atTop (fun _ => a)) :
    TendstoInMeasure P (fun n ω => h (f n ω)) atTop (fun _ => h a) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh
    (if htop : ε = ⊤ then 1 else ε.toReal)
    (by
      split_ifs with htop
      · exact one_pos
      · exact ENNReal.toReal_pos hε.ne' htop)
  have hfδ := hf (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfδ
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hdist_lt : dist (f n ω) a < δ := by
    rw [edist_dist] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hlt
  have hh_lt := hδ hdist_lt
  rw [edist_dist] at hω
  split_ifs at hh_lt with htop
  · subst htop
    exact absurd (edist_lt_top (h (f n ω)) (h a)) (not_lt_of_ge (by rwa [← edist_dist] at hω))
  · have hlt2 : ENNReal.ofReal (dist (h (f n ω)) (h a)) < ε := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).mpr hh_lt
    exact not_le.mpr hlt2 hω

private lemma euclideanSpace_sum_apply_cl {ι : Type*} {q : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin q)) (a : Fin q) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih => simp [Finset.sum_insert hj, ih]

private lemma matrix_frobenius_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma matrix_frobenius_norm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hsq : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [matrix_frobenius_norm_sq, matrix_frobenius_norm_sq, Finset.sum_comm]
    rfl
  nlinarith [norm_nonneg Aᵀ, norm_nonneg A]

private lemma ofReal_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : ENNReal.ofReal x ≠ 0 :=
  (ENNReal.ofReal_pos.mpr hx).ne'

private lemma frobenius_norm_vecMulVec_cl {p q : ℕ}
    (u : EuclideanSpace ℝ (Fin p)) (v : EuclideanSpace ℝ (Fin q)) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖Matrix.vecMulVec u.ofLp v.ofLp‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [matrix_frobenius_norm_sq, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Matrix.vecMulVec_apply, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith [norm_nonneg (Matrix.vecMulVec u.ofLp v.ofLp)]

private lemma sum_norm_sub_jackknifeMean_sq_le_shift {G m : ℕ} (hG : 1 ≤ G)
    (z : Fin G → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin G, ‖z i - ch10j_jackknifeMean z‖ ^ 2 ≤ ∑ i : Fin G, ‖z i - c‖ ^ 2 := by
  have hG_pos : 0 < (G : ℝ) := Nat.cast_pos.mpr hG
  have hG_ne : (G : ℝ) ≠ 0 := hG_pos.ne'
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hmean_a : ∑ i : Fin G, z i a = (G : ℝ) * ch10j_jackknifeMean z a := by
    simp only [ch10j_jackknifeMean, PiLp.smul_apply, euclideanSpace_sum_apply_cl, smul_eq_mul]
    field_simp [hG_ne]
  have hid : (∑ i : Fin G, ‖(z i - c) a‖ ^ 2) - ∑ i : Fin G, ‖(z i - ch10j_jackknifeMean z) a‖ ^ 2 =
      (G : ℝ) * (ch10j_jackknifeMean z a - c a) ^ 2 := by
    have hpt : ∀ i : Fin G,
        ‖(z i - c) a‖ ^ 2 - ‖(z i - ch10j_jackknifeMean z) a‖ ^ 2 =
          2 * (ch10j_jackknifeMean z a - c a) * z i a + (c a ^ 2 - ch10j_jackknifeMean z a ^ 2) := by
      intro i
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean_a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ (G : ℝ) * (ch10j_jackknifeMean z a - c a) ^ 2 := mul_nonneg hG_pos.le (sq_nonneg _)
  linarith

private lemma clm_apply_norm_le_frobenius {d q : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖L v‖ ≤ ‖clmToMatrix L‖ * ‖v‖ := by
  have hsq : ‖L v‖ ^ 2 ≤ (‖clmToMatrix L‖ * ‖v‖) ^ 2 := by
    have hv_eq : (L v).ofLp = clmToMatrix L *ᵥ v.ofLp := by
      conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L]
      rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      matrix_frobenius_norm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have ha : (L v) a = ∑ b : Fin d, clmToMatrix L a b * v b := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hv_eq a
    rw [ha, Real.norm_eq_abs, sq_abs]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => clmToMatrix L a b) (fun b => v b)
  have hrhs_nn : 0 ≤ ‖clmToMatrix L‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (L v)]

private lemma jackknife_linearization_bound_cl {G k q : ℕ} (hG : 1 ≤ G)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {θ₀ θ_hat : EuclideanSpace ℝ (Fin k)} {δ ε_D : ℝ}
    (hεD : 0 ≤ ε_D)
    (hhat : θ_hat ∈ Metric.ball θ₀ δ)
    {θ_loo : Fin G → EuclideanSpace ℝ (Fin k)}
    (hloo : ∀ i : Fin G, θ_loo i ∈ Metric.ball θ₀ δ)
    (hdiff : ∀ u ∈ Metric.ball θ₀ δ, DifferentiableAt ℝ r u)
    (hfderiv : ∀ u ∈ Metric.ball θ₀ δ, ‖fderiv ℝ r u - fderiv ℝ r θ₀‖ ≤ ε_D) :
    let J₀ : Matrix (Fin q) (Fin k) ℝ := clmToMatrix (fderiv ℝ r θ₀)
    ‖ch10j_jackknifeVar (fun i => r (θ_loo i)) - J₀ * ch10j_jackknifeVar θ_loo * J₀ᵀ‖ ≤
      (2 * ‖J₀‖ * ε_D + ε_D ^ 2) *
        ((((G : ℝ) - 1) / (G : ℝ)) * ∑ i : Fin G, ‖θ_loo i - θ_hat‖ ^ 2) := by
  intro J₀
  let L₀ := fderiv ℝ r θ₀
  have hG_pos : 0 < (G : ℝ) := Nat.cast_pos.mpr hG
  have hG1_nn : 0 ≤ ((G : ℝ) - 1) / (G : ℝ) := by
    have : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    exact div_nonneg (by linarith) hG_pos.le
  let h_rem : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q) := fun u => r u - L₀ u
  have hh_deriv : ∀ u ∈ Metric.ball θ₀ δ,
      HasFDerivWithinAt h_rem (fderiv ℝ r u - L₀) (Metric.ball θ₀ δ) u := fun u hu =>
    ((hdiff u hu).hasFDerivAt.sub L₀.hasFDerivAt).hasFDerivWithinAt
  let rem : Fin G → EuclideanSpace ℝ (Fin q) := fun i => h_rem (θ_loo i) - h_rem θ_hat
  have hrem_le : ∀ i : Fin G, ‖rem i‖ ≤ ε_D * ‖θ_loo i - θ_hat‖ := fun i =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hh_deriv hfderiv
      (convex_ball θ₀ δ) hhat (hloo i)
  let u_vec : Fin G → EuclideanSpace ℝ (Fin q) := fun i => L₀ (θ_loo i - ch10j_jackknifeMean θ_loo)
  let δ_vec : Fin G → EuclideanSpace ℝ (Fin q) := fun i => rem i - ch10j_jackknifeMean rem
  have h_decomp : ∀ i : Fin G,
      r (θ_loo i) - ch10j_jackknifeMean (fun j => r (θ_loo j)) = u_vec i + δ_vec i := by
    intro i
    have hmean_r : ch10j_jackknifeMean (fun j => r (θ_loo j)) =
        (r θ_hat - L₀ θ_hat) + L₀ (ch10j_jackknifeMean θ_loo) + ch10j_jackknifeMean rem := by
      have hpt : ∀ j : Fin G, r (θ_loo j) = (r θ_hat - L₀ θ_hat) + L₀ (θ_loo j) + rem j := by
        intro j; dsimp only [rem, h_rem]; abel
      dsimp only [ch10j_jackknifeMean]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← map_sum, map_smul]
      ext a
      simp only [PiLp.add_apply, PiLp.smul_apply, nsmul_eq_mul, smul_eq_mul]
      field_simp [hG_pos.ne']
    rw [hmean_r]
    dsimp only [u_vec, δ_vec, rem, h_rem]
    rw [map_sub]
    abel
  have hlin_jack : J₀ * ch10j_jackknifeVar θ_loo * J₀ᵀ =
      (((G : ℝ) - 1) / (G : ℝ)) •
        ∑ i : Fin G, Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp := by
    dsimp only [ch10j_jackknifeVar]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hu_eq : (u_vec i).ofLp = J₀ *ᵥ (θ_loo i - ch10j_jackknifeMean θ_loo).ofLp := by
      dsimp only [u_vec, J₀]
      conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L₀]
      exact ProbabilityTheory.ofLp_matrixToEuclideanCLMRect (clmToMatrix L₀)
        (θ_loo i - ch10j_jackknifeMean θ_loo)
    rw [hu_eq]
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => by ring
  rw [hlin_jack]
  dsimp only [ch10j_jackknifeVar]
  simp_rw [h_decomp]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hG1_nn, ← Finset.sum_sub_distrib]
  set S : ℝ := ∑ i : Fin G, ‖θ_loo i - θ_hat‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_u_sq : ∑ i : Fin G, ‖u_vec i‖ ^ 2 ≤ ‖J₀‖ ^ 2 * S := by
    calc ∑ i : Fin G, ‖u_vec i‖ ^ 2
        ≤ ∑ i : Fin G, (‖J₀‖ * ‖θ_loo i - ch10j_jackknifeMean θ_loo‖) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (clm_apply_norm_le_frobenius L₀ _) 2
      _ = ‖J₀‖ ^ 2 * ∑ i : Fin G, ‖θ_loo i - ch10j_jackknifeMean θ_loo‖ ^ 2 := by
          simp_rw [mul_pow]; rw [← Finset.mul_sum]
      _ ≤ ‖J₀‖ ^ 2 * S :=
          mul_le_mul_of_nonneg_left (sum_norm_sub_jackknifeMean_sq_le_shift hG θ_loo θ_hat)
            (sq_nonneg _)
  have hsum_δ_sq : ∑ i : Fin G, ‖δ_vec i‖ ^ 2 ≤ ε_D ^ 2 * S := by
    calc ∑ i : Fin G, ‖δ_vec i‖ ^ 2
        ≤ ∑ i : Fin G, ‖rem i‖ ^ 2 :=
          (sum_norm_sub_jackknifeMean_sq_le_shift hG rem 0).trans_eq (by simp)
      _ ≤ ∑ i : Fin G, (ε_D * ‖θ_loo i - θ_hat‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrem_le i) 2
      _ = ε_D ^ 2 * S := by simp_rw [mul_pow]; rw [← Finset.mul_sum]
  have hterm_le : ∀ i : Fin G,
      ‖Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
          Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp‖ ≤
        2 * (‖u_vec i‖ * ‖δ_vec i‖) + ‖δ_vec i‖ ^ 2 := by
    intro i
    have hexp : Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
        Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp =
        Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp +
          Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp +
          Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp := by
      ext a b; simp [Matrix.vecMulVec_apply]; ring
    rw [hexp]
    calc ‖Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp +
            Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp +
            Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp‖
        ≤ ‖Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp +
            Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp‖ +
          ‖Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp‖ := norm_add_le _ _
      _ ≤ ‖Matrix.vecMulVec (u_vec i).ofLp (δ_vec i).ofLp‖ +
          ‖Matrix.vecMulVec (δ_vec i).ofLp (u_vec i).ofLp‖ +
          ‖Matrix.vecMulVec (δ_vec i).ofLp (δ_vec i).ofLp‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 2 * (‖u_vec i‖ * ‖δ_vec i‖) + ‖δ_vec i‖ ^ 2 := by
          rw [frobenius_norm_vecMulVec_cl, frobenius_norm_vecMulVec_cl, frobenius_norm_vecMulVec_cl]
          ring
  have hcs_uδ : ∑ i : Fin G, ‖u_vec i‖ * ‖δ_vec i‖ ≤ ‖J₀‖ * ε_D * S := by
    have hsq := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖u_vec i‖) (fun i => ‖δ_vec i‖)).trans
      (mul_le_mul hsum_u_sq hsum_δ_sq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) hS_nn))
    have hrhs_eq : (‖J₀‖ ^ 2 * S) * (ε_D ^ 2 * S) = (‖J₀‖ * ε_D * S) ^ 2 := by ring
    rw [hrhs_eq] at hsq
    have hnn : 0 ≤ ‖J₀‖ * ε_D * S := mul_nonneg (mul_nonneg (norm_nonneg _) hεD) hS_nn
    have hlhs_nn : 0 ≤ ∑ i : Fin G, ‖u_vec i‖ * ‖δ_vec i‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hsum_diff : ‖∑ i : Fin G,
      (Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
        Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp)‖ ≤
      (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * S := by
    calc ‖∑ i : Fin G,
            (Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
              Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp)‖
        ≤ ∑ i : Fin G, (2 * (‖u_vec i‖ * ‖δ_vec i‖) + ‖δ_vec i‖ ^ 2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm_le i)
      _ = 2 * (∑ i : Fin G, ‖u_vec i‖ * ‖δ_vec i‖) + ∑ i : Fin G, ‖δ_vec i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (‖J₀‖ * ε_D * S) + ε_D ^ 2 * S := add_le_add (by linarith) hsum_δ_sq
      _ = (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * S := by ring
  calc (((G : ℝ) - 1) / (G : ℝ)) *
        ‖∑ i : Fin G,
          (Matrix.vecMulVec (u_vec i + δ_vec i).ofLp (u_vec i + δ_vec i).ofLp -
            Matrix.vecMulVec (u_vec i).ofLp (u_vec i).ofLp)‖
      ≤ (((G : ℝ) - 1) / (G : ℝ)) * ((2 * ‖J₀‖ * ε_D + ε_D ^ 2) * S) :=
        mul_le_mul_of_nonneg_left hsum_diff hG1_nn
    _ = (2 * ‖J₀‖ * ε_D + ε_D ^ 2) * ((((G : ℝ) - 1) / (G : ℝ)) * S) := by ring

/-! ### Section 2: Delete-Cluster Jackknife & Hansen-Lee CRVE Consistency (Result 10.5) -/

private lemma jackknife_cr3_identity {G k : ℕ} (hG : 1 ≤ G) {ng : Fin G → ℕ}
    {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
    (hX : (Ch04.ch04b_clusterDesign Xg).rank = k)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ)
    (huH : ∀ g : Fin G, IsUnit (1 - Ch04.ch04b_clusterLevBlock Xg g)) :
    let X := Ch04.ch04b_clusterDesign Xg
    let β_loco : Fin G → EuclideanSpace ℝ (Fin k) :=
      fun g => WithLp.toLp 2 (Ch04.ch04b_locoCoef Xg Yg g)
    let ξ_bar : Fin k → ℝ :=
      (G : ℝ)⁻¹ • ∑ g : Fin G, (Xg g)ᵀ *ᵥ Ch04.ch04b_locoError Xg Yg g
    let v_xi : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ ξ_bar
    ch10j_jackknifeVar β_loco =
        (((G : ℝ) - 1) / (G : ℝ)) • Ch04.ch04b_cr3 Xg Yg -
          ((G : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi ∧
      ch10j_jackknifeVar β_loco ≤ Ch04.ch04b_cr3 Xg Yg := by
  intro X β_loco ξ_bar v_xi
  have hG_pos : 0 < (G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_ne : (G : ℝ) ≠ 0 := hG_pos.ne'
  have hG1_nn : 0 ≤ (G : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hG)
  set Y := Ch04.ch04b_clusterVec Yg
  let u : Fin G → Fin k → ℝ := fun g => (Xᵀ * X)⁻¹ *ᵥ ((Xg g)ᵀ *ᵥ Ch04.ch04b_locoError Xg Yg g)
  have hloco_eq : ∀ g : Fin G, Ch04.ch04b_locoCoef Xg Yg g = Ch03.olsCoef X Y - u g :=
    fun g => ((Ch04.result_4_21_leave_one_cluster_out hX Yg g).2 (huH g)).2.1
  have hsum_u : ∑ g : Fin G, u g = (G : ℝ) • v_xi := by
    dsimp only [u, v_xi, ξ_bar]
    rw [← Matrix.mulVec_sum, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hG_ne, one_smul]
  have hmean : (ch10j_jackknifeMean β_loco).ofLp = Ch03.olsCoef X Y - v_xi := by
    ext a
    have hsum_a : ∑ g : Fin G, u g a = (G : ℝ) * v_xi a := by
      simpa [Finset.sum_apply] using congr_fun hsum_u a
    simp only [ch10j_jackknifeMean, β_loco, hloco_eq, PiLp.smul_apply, euclideanSpace_sum_apply_cl,
      Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, hsum_a]
    field_simp [hG_ne]
  have hdev : ∀ g : Fin G, (β_loco g - ch10j_jackknifeMean β_loco).ofLp = -(u g - v_xi) := by
    intro g
    ext a
    have hm := congr_fun hmean a
    simp only [PiLp.sub_apply, hm, β_loco, hloco_eq g, Pi.sub_apply, Pi.neg_apply]
    ring
  have houter_cr3 : ∑ g : Fin G, Matrix.vecMulVec (u g) (u g) = Ch04.ch04b_cr3 Xg Yg := by
    have hGsym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    dsimp only [Ch04.ch04b_cr3, u]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    set M := (Xᵀ * X)⁻¹ * (Xg g)ᵀ
    set w := Ch04.ch04b_locoError Xg Yg g
    have hMt : Mᵀ = Xg g * (Xᵀ * X)⁻¹ := by
      dsimp only [M]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, hGsym]
    have hmul : (Xᵀ * X)⁻¹ *ᵥ ((Xg g)ᵀ *ᵥ w) = M *ᵥ w := by
      dsimp only [M]; rw [Matrix.mulVec_mulVec]
    rw [hmul]
    calc Matrix.vecMulVec (M *ᵥ w) (M *ᵥ w)
        = M * Matrix.vecMulVec w w * Mᵀ := by
            ext a b
            simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
              Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ = (Xᵀ * X)⁻¹ * ((Xg g)ᵀ * Matrix.vecMulVec w w * Xg g) * (Xᵀ * X)⁻¹ := by
            rw [hMt]; dsimp only [M]; simp only [Matrix.mul_assoc]
  have hid : ch10j_jackknifeVar β_loco =
      (((G : ℝ) - 1) / (G : ℝ)) • Ch04.ch04b_cr3 Xg Yg -
        ((G : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi := by
    dsimp only [ch10j_jackknifeVar]
    have hpt : ∀ g : Fin G,
        Matrix.vecMulVec (β_loco g - ch10j_jackknifeMean β_loco).ofLp
          (β_loco g - ch10j_jackknifeMean β_loco).ofLp =
        Matrix.vecMulVec (u g - v_xi) (u g - v_xi) := by
      intro g
      rw [hdev g]
      ext a b; simp [Matrix.vecMulVec_apply]; ring
    simp_rw [hpt]
    have hexp : (∑ g : Fin G, Matrix.vecMulVec (u g - v_xi) (u g - v_xi)) =
        (∑ g : Fin G, Matrix.vecMulVec (u g) (u g)) - (G : ℝ) • Matrix.vecMulVec v_xi v_xi := by
      ext a b
      have hua : ∑ g : Fin G, u g a = (G : ℝ) * v_xi a := by
        simpa [Finset.sum_apply] using congr_fun hsum_u a
      have hub : ∑ g : Fin G, u g b = (G : ℝ) * v_xi b := by
        simpa [Finset.sum_apply] using congr_fun hsum_u b
      have hexpand : ∀ g : Fin G, (u g a - v_xi a) * (u g b - v_xi b) =
          u g a * u g b - u g a * v_xi b - v_xi a * u g b + v_xi a * v_xi b := fun _ => by ring
      simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.sub_apply, smul_eq_mul, hexpand]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hua, hub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hexp, houter_cr3, smul_sub, smul_smul]
    congr 2
    field_simp [hG_ne]
  refine ⟨hid, ?_⟩
  rw [hid, Matrix.le_iff]
  have hdiff : Ch04.ch04b_cr3 Xg Yg -
      ((((G : ℝ) - 1) / (G : ℝ)) • Ch04.ch04b_cr3 Xg Yg -
        ((G : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi) =
      (G : ℝ)⁻¹ • Ch04.ch04b_cr3 Xg Yg + ((G : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hG_ne]
    ring
  rw [hdiff]
  have hcr3_psd : (Ch04.ch04b_cr3 Xg Yg).PosSemidef := by
    rw [← houter_cr3]
    exact Matrix.posSemidef_sum _ fun g _ => by
      have hp := Matrix.posSemidef_vecMulVec_self_star (u g)
      rwa [star_trivial] at hp
  have hxi_psd : (Matrix.vecMulVec v_xi v_xi).PosSemidef := by
    have hp := Matrix.posSemidef_vecMulVec_self_star v_xi
    rwa [star_trivial] at hp
  exact (hcr3_psd.smul (inv_nonneg.mpr hG_pos.le)).add (hxi_psd.smul hG1_nn)

private lemma rpow_le_one_add_rpow {x p' p : ℝ} (hx : 0 ≤ x) (hp' : 0 ≤ p') (hle : p' ≤ p) :
    x ^ p' ≤ 1 + x ^ p := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ p' ≤ 1 := Real.rpow_le_one hx hx1 hp'
    linarith [Real.rpow_nonneg hx p]
  · have h1 : x ^ p' ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hx1.le hle
    linarith

private lemma sum_rpow_le_card_rpow_mul_sum {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin N, a i) ^ p ≤ (N : ℝ) ^ (p - 1) * ∑ i : Fin N, a i ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Real.zero_rpow hp0.ne']
  · have hN_r : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_ne : (N : ℝ) ≠ 0 := hN_r.ne'
    have hconv := (convexOn_rpow hp).map_sum_le
      (t := Finset.univ) (w := fun _ : Fin N => (N : ℝ)⁻¹) (p := a)
      (fun _ _ => inv_nonneg.mpr hN_r.le)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hN_ne])
      (fun i _ => ha i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    rw [Real.mul_rpow (inv_nonneg.mpr hN_r.le) (Finset.sum_nonneg fun i _ => ha i)] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg hN_r.le p)
    have hlhs : (N : ℝ) ^ p * (((N : ℝ)⁻¹) ^ p * (∑ i : Fin N, a i) ^ p) =
        (∑ i : Fin N, a i) ^ p := by
      rw [← mul_assoc, ← Real.mul_rpow hN_r.le (inv_nonneg.mpr hN_r.le),
        mul_inv_cancel₀ hN_ne, Real.one_rpow, one_mul]
    have hrhs : (N : ℝ) ^ p * ((N : ℝ)⁻¹ * ∑ i : Fin N, a i ^ p) =
        (N : ℝ) ^ (p - 1) * ∑ i : Fin N, a i ^ p := by
      rw [← mul_assoc]
      congr 1
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_r, ← sub_eq_add_neg]
    rwa [hlhs, hrhs] at hmul

/-- ECON Result (10.5 delete-cluster variance equivalence). Integrated Jensen / Minkowski moment bound requiring only `AEStronglyMeasurable` and
integrability of `‖u i ω‖ ^ p` (`1 ≤ p`, `0 ≤ δ`). -/
private lemma integral_norm_sum_rpow_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {p δ : ℝ} (hp : 1 ≤ p) (_hδ : 0 ≤ δ)
    {u : Fin N → Ω → E}
    (hmeas : ∀ i, AEStronglyMeasurable (u i) P)
    (hint_u : ∀ i, Integrable (fun ω => ‖u i ω‖ ^ p) P)
    (hle : ∀ i, ∫ ω, ‖u i ω‖ ^ p ∂P ≤ δ) :
    Integrable (fun ω => ‖∑ i : Fin N, u i ω‖ ^ p) P ∧
      ∫ ω, ‖∑ i : Fin N, u i ω‖ ^ p ∂P ≤ (N : ℝ) ^ p * δ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hrhs_int : Integrable (fun ω => (N : ℝ) ^ (p - 1) * ∑ i : Fin N, ‖u i ω‖ ^ p) P :=
    (integrable_finsetSum Finset.univ fun i _ => hint_u i).const_mul _
  have hpt : ∀ ω, ‖∑ i : Fin N, u i ω‖ ^ p ≤ (N : ℝ) ^ (p - 1) * ∑ i : Fin N, ‖u i ω‖ ^ p := by
    intro ω
    calc ‖∑ i : Fin N, u i ω‖ ^ p
        ≤ (∑ i : Fin N, ‖u i ω‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) hp0.le
      _ ≤ (N : ℝ) ^ (p - 1) * ∑ i : Fin N, ‖u i ω‖ ^ p :=
          sum_rpow_le_card_rpow_mul_sum hp (fun i => ‖u i ω‖) (fun _ => norm_nonneg _)
  have hsum_meas : AEStronglyMeasurable (fun ω => ‖∑ i : Fin N, u i ω‖ ^ p) P := by
    have hs : AEStronglyMeasurable (fun ω => ∑ i : Fin N, u i ω) P :=
      (Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hmeas i).congr
        (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
    exact ((continuous_norm.rpow_const fun _ => Or.inr hp0.le).comp_aestronglyMeasurable hs)
  have hsum_int : Integrable (fun ω => ‖∑ i : Fin N, u i ω‖ ^ p) P :=
    hrhs_int.mono' hsum_meas (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact hpt ω)
  refine ⟨hsum_int, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Real.zero_rpow hp0.ne']
  · have h1 := integral_mono hsum_int hrhs_int hpt
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint_u i] at h1
    have hN_r : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hpow_eq : (N : ℝ) ^ (p - 1) * (N : ℝ) = (N : ℝ) ^ p := by
      calc (N : ℝ) ^ (p - 1) * (N : ℝ)
          = (N : ℝ) ^ (p - 1) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((p - 1) + 1) := (Real.rpow_add hN_r (p - 1) 1).symm
        _ = (N : ℝ) ^ p := by congr 1; ring
    calc ∫ ω, ‖∑ i : Fin N, u i ω‖ ^ p ∂P
        ≤ (N : ℝ) ^ (p - 1) * ∑ _i : Fin N, δ :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hle i)
            (Real.rpow_nonneg hN_r.le _))
      _ = (N : ℝ) ^ p * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hpow_eq]

private lemma frob_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (‖A‖ * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      matrix_frobenius_norm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun b => A a b) (fun b => v b)
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  have hnn : 0 ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v))]

private lemma abs_dotProduct_mulVec_le_frob {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ ‖A‖ * (v ⬝ᵥ v) := by
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hinner : v ⬝ᵥ (A *ᵥ v) = @inner ℝ _ _ (WithLp.toLp 2 v) (WithLp.toLp 2 (A *ᵥ v)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  calc |v ⬝ᵥ (A *ᵥ v)|
      = |@inner ℝ _ _ (WithLp.toLp 2 v) (WithLp.toLp 2 (A *ᵥ v))| := by rw [hinner]
    _ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (A *ᵥ v)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 v‖ * (‖A‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (frob_mulVec_le A v) (norm_nonneg _)
    _ = ‖A‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
    _ = ‖A‖ * (v ⬝ᵥ v) := by rw [hv_sq]

private lemma posDef_and_inv_frob_le_of_lower_quad {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hsymm : Mᵀ = M)
    {c : ℝ} (hc : 0 < c)
    (hquad : ∀ v : Fin k → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    M.PosDef ∧ ‖M⁻¹‖ ≤ Real.sqrt k / c ∧ ‖(CFC.sqrt M)⁻¹‖ ^ 2 ≤ (k : ℝ) / c := by
  have hHerm : M.IsHermitian := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hsymm
  have hPD : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv => ?_
    have hv_pos : 0 < v ⬝ᵥ v := by
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
      have ha_pos : 0 < v a * v a := mul_self_pos.mpr ha
      exact lt_of_lt_of_le ha_pos
        (Finset.single_le_sum (f := fun b => v b * v b) (fun b _ => mul_self_nonneg (v b))
          (Finset.mem_univ a))
    have h1 := hquad v
    simpa [star_trivial] using lt_of_lt_of_le (mul_pos hc hv_pos) h1
  have huM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hPD.isUnit
  have hcol_inv : ∀ b : Fin k, ∑ a : Fin k, (M⁻¹ a b) ^ 2 ≤ 1 / c ^ 2 := by
    intro b
    let u : Fin k → ℝ := M⁻¹ *ᵥ Pi.single b 1
    have hu_eq : ∀ a : Fin k, u a = M⁻¹ a b := fun a => by
      simp [u]
    have hMu : M *ᵥ u = Pi.single b 1 := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M huM, Matrix.one_mulVec]
    have h1 : c * (u ⬝ᵥ u) ≤ u b := by
      have hq := hquad u
      rw [hMu, dotProduct_single, mul_one] at hq
      exact hq
    have hub_sq : (u b) ^ 2 ≤ u ⬝ᵥ u := by
      simpa [dotProduct, sq] using Finset.single_le_sum (f := fun a => u a * u a)
        (fun a _ => mul_self_nonneg (u a)) (Finset.mem_univ b)
    have h2 : (c * (u ⬝ᵥ u)) ^ 2 ≤ u ⬝ᵥ u := by
      rcases le_or_gt (u b) 0 with hle | hgt
      · have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun a _ => mul_self_nonneg (u a)
        have hu0 : u ⬝ᵥ u = 0 := by nlinarith
        simp [hu0]
      · exact (pow_le_pow_left₀ (mul_nonneg hc.le
          (Finset.sum_nonneg fun a _ => mul_self_nonneg (u a))) h1 2).trans hub_sq
    have hu_le : u ⬝ᵥ u ≤ 1 / c ^ 2 := by
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      rw [le_div_iff₀ hc2]
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun a _ => mul_self_nonneg (u a)) with h0 | hpos
      · change (∑ a, u a * u a) * c ^ 2 ≤ 1
        rw [← h0, zero_mul]; exact zero_le_one
      · have hpos' : 0 < u ⬝ᵥ u := hpos
        nlinarith
    calc ∑ a : Fin k, (M⁻¹ a b) ^ 2
        = u ⬝ᵥ u := by simp [dotProduct, hu_eq, sq]
      _ ≤ 1 / c ^ 2 := hu_le
  have hMinv_sq : ‖M⁻¹‖ ^ 2 ≤ (Real.sqrt k / c) ^ 2 := by
    rw [matrix_frobenius_norm_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    rw [Finset.sum_comm]
    calc ∑ b : Fin k, ∑ a : Fin k, ‖M⁻¹ a b‖ ^ 2
        ≤ ∑ _b : Fin k, (1 / c ^ 2) := by
          refine Finset.sum_le_sum fun b _ => ?_
          simpa [Real.norm_eq_abs, sq_abs] using hcol_inv b
      _ = (k : ℝ) / c ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have hMinv : ‖M⁻¹‖ ≤ Real.sqrt k / c := by
    have hrhs_nn : 0 ≤ Real.sqrt k / c := div_nonneg (Real.sqrt_nonneg _) hc.le
    nlinarith [norm_nonneg M⁻¹]
  set S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt M
  have hS_psd : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hS_symm : Sᵀ = S := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian
  have hS_sq : S * S = M := by
    have hM_psd : M.PosSemidef := hPD.posSemidef
    have hM_nn : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ M := Matrix.le_iff.mpr (by simpa using hM_psd)
    simpa [S, sq] using CFC.sq_sqrt M
  have huS : IsUnit S.det := by
    have hdet : IsUnit (S * S).det := by rwa [hS_sq]
    rw [Matrix.det_mul] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  have hcol_Sinv : ∀ b : Fin k, ∑ a : Fin k, (S⁻¹ a b) ^ 2 ≤ 1 / c := by
    intro b
    let w : Fin k → ℝ := S⁻¹ *ᵥ Pi.single b 1
    have hw_eq : ∀ a : Fin k, w a = S⁻¹ a b := fun a => by
      simp [w]
    have hSw : S *ᵥ w = Pi.single b 1 := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S huS, Matrix.one_mulVec]
    have hwMw : w ⬝ᵥ (M *ᵥ w) = 1 := by
      rw [← hS_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      nth_rw 1 [← hS_symm]
      rw [Matrix.vecMul_transpose, hSw, dotProduct_single, mul_one]
      simp
    have hq := hquad w
    rw [hwMw] at hq
    have hw_le : w ⬝ᵥ w ≤ 1 / c := (le_div_iff₀' hc).mpr hq
    calc ∑ a : Fin k, (S⁻¹ a b) ^ 2
        = w ⬝ᵥ w := by simp [dotProduct, hw_eq, sq]
      _ ≤ 1 / c := hw_le
  have hSinv_sq : ‖S⁻¹‖ ^ 2 ≤ (k : ℝ) / c := by
    rw [matrix_frobenius_norm_sq, Finset.sum_comm]
    calc ∑ b : Fin k, ∑ a : Fin k, ‖S⁻¹ a b‖ ^ 2
        ≤ ∑ _b : Fin k, (1 / c) := by
          refine Finset.sum_le_sum fun b _ => ?_
          simpa [Real.norm_eq_abs, sq_abs] using hcol_Sinv b
      _ = (k : ℝ) / c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  exact ⟨hPD, hMinv, hSinv_sq⟩

private lemma indep_sum_centered_frob_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G k : ℕ}
    {W : Fin G → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hind : iIndepFun W P)
    (hL2 : ∀ (g : Fin G) (a b : Fin k), MemLp (fun ω => W g ω a b) 2 P) :
    let W_mean : Fin G → Matrix (Fin k) (Fin k) ℝ :=
      fun g => Matrix.of fun a b => ∫ ω, W g ω a b ∂P
    Integrable (fun ω => ‖∑ g : Fin G, (W g ω - W_mean g)‖ ^ 2) P ∧
      ∫ ω, ‖∑ g : Fin G, (W g ω - W_mean g)‖ ^ 2 ∂P ≤
        ∑ g : Fin G, ∫ ω, ‖W g ω‖ ^ 2 ∂P := by
  intro W_mean
  let Z : Fin G → Fin k → Fin k → Ω → ℝ := fun g a b ω => W g ω a b - W_mean g a b
  have hZ_L2 : ∀ g a b, MemLp (Z g a b) 2 P :=
    fun g a b => (hL2 g a b).sub (memLp_const _)
  have hZ_sum_L2 : ∀ a b, MemLp (fun ω => ∑ g : Fin G, Z g a b ω) 2 P := fun a b => by
    have h := memLp_finsetSum (Finset.univ : Finset (Fin G)) (fun g _ => hZ_L2 g a b)
    exact h.ae_eq (Eventually.of_forall fun ω => by simp)
  have hsq_eq : ∀ ω, ‖∑ g : Fin G, (W g ω - W_mean g)‖ ^ 2 =
      ∑ a : Fin k, ∑ b : Fin k, (∑ g : Fin G, Z g a b ω) ^ 2 := by
    intro ω
    rw [matrix_frobenius_norm_sq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Z, Matrix.sum_apply, Matrix.sub_apply, Real.norm_eq_abs, sq_abs]
  have hint_ab : ∀ a b, Integrable (fun ω => (∑ g : Fin G, Z g a b ω) ^ 2) P :=
    fun a b => (hZ_sum_L2 a b).integrable_sq
  have hint_lhs : Integrable (fun ω => ‖∑ g : Fin G, (W g ω - W_mean g)‖ ^ 2) P := by
    simp_rw [hsq_eq]
    exact integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hint_ab a b
  refine ⟨hint_lhs, ?_⟩
  simp_rw [hsq_eq]
  rw [integral_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => hint_ab a b]
  have hint_W_sq : ∀ g a b, Integrable (fun ω => (W g ω a b) ^ 2) P :=
    fun g a b => (hL2 g a b).integrable_sq
  have hab_le : ∀ a b : Fin k,
      ∫ ω, (∑ g : Fin G, Z g a b ω) ^ 2 ∂P ≤ ∑ g : Fin G, ∫ ω, (W g ω a b) ^ 2 ∂P := by
    intro a b
    have hind_ab : iIndepFun (fun g ω => W g ω a b) P :=
      hind.comp (fun _ M => M a b) (fun _ => (measurable_pi_apply b).comp (measurable_pi_apply a))
    have hsum_mean : ∫ ω, (∑ g : Fin G, Z g a b ω) ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun g _ => (hZ_L2 g a b).integrable one_le_two]
      refine Finset.sum_eq_zero fun g _ => ?_
      dsimp only [Z, W_mean]
      simp only [Matrix.of_apply]
      rw [integral_sub ((hL2 g a b).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    have hW_sum_asm : AEStronglyMeasurable (fun ω => ∑ g : Fin G, W g ω a b) P :=
      ((memLp_finsetSum Finset.univ fun g _ => hL2 g a b).ae_eq
        (Eventually.of_forall fun ω => by simp)).aestronglyMeasurable
    have hvar_sum : ∫ ω, (∑ g : Fin G, Z g a b ω) ^ 2 ∂P =
        variance (fun ω => ∑ g : Fin G, W g ω a b) P := by
      have hv := variance_eq_sub (hZ_sum_L2 a b)
      rw [hsum_mean] at hv
      have hsq_fn : ∫ x, ((fun ω => ∑ g : Fin G, Z g a b ω) ^ 2) x ∂P =
          ∫ ω, (∑ g : Fin G, Z g a b ω) ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω => by simp)
      rw [hsq_fn] at hv
      have hshift : variance (fun ω => ∑ g : Fin G, Z g a b ω) P =
          variance (fun ω => ∑ g : Fin G, W g ω a b) P := by
        have hfn : (fun ω => ∑ g : Fin G, Z g a b ω) =
            fun ω => (∑ g : Fin G, W g ω a b) + (-∑ g : Fin G, W_mean g a b) := by
          ext ω; dsimp only [Z]; rw [Finset.sum_sub_distrib, sub_eq_add_neg]
        rw [hfn, variance_add_const hW_sum_asm]
      linarith
    have hvar_eq_sum : variance (fun ω => ∑ g : Fin G, W g ω a b) P =
        ∑ g : Fin G, variance (fun ω => W g ω a b) P := by
      have hfn : (fun ω => ∑ g : Fin G, W g ω a b) = ∑ g ∈ Finset.univ, fun ω => W g ω a b := by
        ext ω; simp
      rw [hfn]
      exact IndepFun.variance_sum (fun g _ => hL2 g a b)
        (fun g₁ _ g₂ _ hne => hind_ab.indepFun hne)
    rw [hvar_sum, hvar_eq_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have hvg := variance_eq_sub (hL2 g a b)
    have hsq_nn : 0 ≤ (∫ ω, W g ω a b ∂P) ^ 2 := sq_nonneg _
    have hsq_g : ∫ x, ((fun ω => W g ω a b) ^ 2) x ∂P =
        ∫ ω, (W g ω a b) ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp)
    rw [hsq_g] at hvg
    linarith
  have hstep1 : ∑ a : Fin k, ∫ ω, ∑ b : Fin k, (∑ g : Fin G, Z g a b ω) ^ 2 ∂P ≤
      ∑ a : Fin k, ∑ b : Fin k, ∑ g : Fin G, ∫ ω, (W g ω a b) ^ 2 ∂P := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_finsetSum Finset.univ fun b _ => hint_ab a b]
    exact Finset.sum_le_sum fun b _ => hab_le a b
  calc ∑ a : Fin k, ∫ ω, ∑ b : Fin k, (∑ g : Fin G, Z g a b ω) ^ 2 ∂P
      ≤ ∑ a : Fin k, ∑ b : Fin k, ∑ g : Fin G, ∫ ω, (W g ω a b) ^ 2 ∂P := hstep1
    _ = ∑ g : Fin G, ∑ a : Fin k, ∑ b : Fin k, ∫ ω, (W g ω a b) ^ 2 ∂P := by
        have hswap1 : ∑ a : Fin k, ∑ b : Fin k, ∑ g : Fin G, ∫ ω, (W g ω a b) ^ 2 ∂P =
            ∑ a : Fin k, ∑ g : Fin G, ∑ b : Fin k, ∫ ω, (W g ω a b) ^ 2 ∂P :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
    _ = ∑ g : Fin G, ∫ ω, ‖W g ω‖ ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun g _ => ?_
        have h1 : ∑ a : Fin k, ∑ b : Fin k, ∫ ω, (W g ω a b) ^ 2 ∂P =
            ∫ ω, ∑ a : Fin k, ∑ b : Fin k, (W g ω a b) ^ 2 ∂P := by
          rw [integral_finsetSum Finset.univ fun a _ =>
            integrable_finsetSum Finset.univ fun b _ => hint_W_sq g a b]
          exact Finset.sum_congr rfl fun a _ =>
            (integral_finsetSum Finset.univ fun b _ => hint_W_sq g a b).symm
        rw [h1]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [matrix_frobenius_norm_sq]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          simp [Real.norm_eq_abs, sq_abs]

private lemma tendstoInMeasure_zero_of_l1_tendsto_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E}
    (hint : ∀ m, Integrable (fun ω => ‖Z m ω‖) P)
    (hl1 : Tendsto (fun m => ∫ ω, ‖Z m ω‖ ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop (fun _ => (0 : E)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε_ne : ENNReal.ofReal ε ≠ 0 := ofReal_ne_zero_of_pos hε
  have hdiv : Tendsto (fun m => ENNReal.ofReal (∫ ω, ‖Z m ω‖ ∂P) / ENNReal.ofReal ε)
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun m => ENNReal.ofReal (∫ ω, ‖Z m ω‖ ∂P)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hl1
    simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const hnum (Or.inr hε_ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ => zero_le) fun m => ?_
  have hmarkov := meas_ge_le_lintegral_div (hint m).aemeasurable.enorm hε_ne ENNReal.ofReal_ne_top
  have hlint : (∫⁻ ω, ‖‖Z m ω‖‖ₑ ∂P) = ENNReal.ofReal (∫ ω, ‖Z m ω‖ ∂P) := by
    have h := (ofReal_integral_norm_eq_lintegral_enorm (hint m)).symm
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
  rw [hlint] at hmarkov
  refine (measure_mono fun ω hω => ?_).trans hmarkov
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  rw [Real.enorm_of_nonneg (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hω

/-- ECON Result (10.5 delete-cluster variance equivalence). Dominated-convergence tail vanishing for any integrable nonnegative function `f ≥ 0`:
`∫ ω in {ω | A < f ω}, f ω ∂P₀ → 0` as `A → ∞`. -/
private lemma tendsto_setIntegral_gt_zero {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {f : Ω₀ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P₀) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | (n : ℝ) < f ω}, f ω ∂P₀) atTop (𝓝 0) := by
  have heq : ∀ n : ℕ, ∫ ω in {ω | (n : ℝ) < f ω}, f ω ∂P₀ =
      ∫ ω, Set.indicator {ω | (n : ℝ) < f ω} f ω ∂P₀ := fun n =>
    (integral_indicator (measurableSet_lt measurable_const hf_meas)).symm
  simp_rw [heq]
  have hlim : ∀ ω, Tendsto (fun n : ℕ => Set.indicator {ω' | (n : ℝ) < f ω'} f ω) atTop (𝓝 0) := by
    intro ω
    obtain ⟨N, hN⟩ := exists_nat_gt (f ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnot : ω ∉ {ω' : Ω₀ | (n : ℝ) < f ω'} := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hn))
    exact (Set.indicator_of_notMem (f := f) hnot).symm
  simpa [integral_zero] using tendsto_integral_of_dominated_convergence (fun ω => f ω)
    (fun n => hf_int.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hf_meas))
    hf_int
    (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ {a : Ω₀ | (n : ℝ) < f a}
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (hf_nn ω)]
      · rw [Set.indicator_of_notMem (f := f) hω, abs_zero]; exact hf_nn ω)
    (Eventually.of_forall hlim)

private lemma integrable_norm_rpow_of_memLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal q) P) :
    Integrable (fun ω => ‖f ω‖ ^ q) P := by
  have h := hf.integrable_norm_rpow (ofReal_ne_zero_of_pos hq) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hq.le] at h

private lemma matrix_frob_mul_le {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [mul_pow, matrix_frobenius_norm_sq, matrix_frobenius_norm_sq, matrix_frobenius_norm_sq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∑ j : Fin n, ‖(A * B) i j‖ ^ 2 ≤
        ∑ j : Fin n, (∑ c : Fin m, ‖A i c‖ ^ 2) * (∑ c : Fin m, ‖B c j‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun c => A i c) (fun c => B c j)
      simpa [Matrix.mul_apply, Real.norm_eq_abs, sq_abs] using hcs
    refine h1.trans ?_
    rw [← Finset.mul_sum]
  have hnn : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (A * B)]

private lemma measurable_matrix_frob_norm {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : ∀ a b, Measurable (fun ω => M ω a b)) :
    Measurable (fun ω => ‖M ω‖) := by
  have heq : (fun ω => ‖M ω‖) = fun ω => Real.sqrt (∑ a : Fin m, ∑ b : Fin n, (M ω a b) ^ 2) := by
    ext ω
    rw [← Real.sqrt_sq (norm_nonneg (M ω)), matrix_frobenius_norm_sq]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ fun a _ =>
      Finset.measurable_sum Finset.univ fun b _ => (hM a b).pow_const 2)

private lemma frob_matrix_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {W : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hW_int : ∀ a b, Integrable (fun ω => W ω a b) P)
    (hnorm_int : Integrable (fun ω => ‖W ω‖) P) :
    ‖Matrix.of fun a b => ∫ ω, W ω a b ∂P‖ ≤ ∫ ω, ‖W ω‖ ∂P := by
  set M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => ∫ ω, W ω a b ∂P
  rcases eq_or_lt_of_le (norm_nonneg M) with h0 | hpos
  · rw [← h0]; exact integral_nonneg fun _ => norm_nonneg _
  · have hsq_eq : ‖M‖ ^ 2 = ∫ ω, ∑ a : Fin k, ∑ b : Fin k, M a b * W ω a b ∂P := by
      rw [matrix_frobenius_norm_sq, integral_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => (hW_int a b).const_mul (M a b)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum Finset.univ fun b _ => (hW_int a b).const_mul (M a b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]
      have hMab : ∫ ω, W ω a b ∂P = M a b := rfl
      rw [hMab, Real.norm_eq_abs, sq_abs, sq]
    have hpt : ∀ ω, ∑ a : Fin k, ∑ b : Fin k, M a b * W ω a b ≤ ‖M‖ * ‖W ω‖ := fun ω => by
      let u : Fin k × Fin k → ℝ := fun p => M p.1 p.2
      let v : Fin k × Fin k → ℝ := fun p => W ω p.1 p.2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k)) u v
      have hu2 : ∑ p : Fin k × Fin k, (u p) ^ 2 = ‖M‖ ^ 2 := by
        rw [Fintype.sum_prod_type, matrix_frobenius_norm_sq]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          simp [u, Real.norm_eq_abs, sq_abs]
      have hv2 : ∑ p : Fin k × Fin k, (v p) ^ 2 = ‖W ω‖ ^ 2 := by
        rw [Fintype.sum_prod_type, matrix_frobenius_norm_sq]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          simp [v, Real.norm_eq_abs, sq_abs]
      rw [hu2, hv2, ← mul_pow] at hcs
      have hsum_eq : ∑ a : Fin k, ∑ b : Fin k, M a b * W ω a b = ∑ p : Fin k × Fin k, u p * v p :=
        (Fintype.sum_prod_type fun p : Fin k × Fin k => u p * v p).symm
      rw [hsum_eq]
      rcases le_or_gt (∑ p : Fin k × Fin k, u p * v p) 0 with hle | hgt
      · exact hle.trans (mul_nonneg (norm_nonneg M) (norm_nonneg (W ω)))
      · nlinarith [mul_nonneg (norm_nonneg M) (norm_nonneg (W ω))]
    have hint_lhs : Integrable (fun ω => ∑ a : Fin k, ∑ b : Fin k, M a b * W ω a b) P :=
      integrable_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => (hW_int a b).const_mul (M a b)
    have hm := (le_of_eq hsq_eq).trans (integral_mono hint_lhs (hnorm_int.const_mul ‖M‖) hpt)
    rw [integral_const_mul, sq] at hm
    exact le_of_mul_le_mul_left hm hpos

private lemma coe_finset_sup_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, (f i : ℝ) ≤ B) :
    ((s.sup f : ℝ≥0) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | insert a t ha ih =>
    rw [Finset.sup_insert, NNReal.coe_max]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma diag_le_of_le_smul_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (h : M ≤ c • (1 : Matrix (Fin k) (Fin k) ℝ)) (a : Fin k) :
    M a a ≤ c := by
  have hpsd := Matrix.le_iff.mp h
  have hnn := hpsd.dotProduct_mulVec_nonneg (Pi.single a 1)
  have heval : star (Pi.single a (1 : ℝ)) ⬝ᵥ ((c • (1 : Matrix (Fin k) (Fin k) ℝ) - M) *ᵥ Pi.single a 1) =
      c - M a a := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  linarith

private lemma tendstoInMeasure_const_fn {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] (c : E) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hempty : {ω : Ω | ε ≤ ‖c - c‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, Set.mem_empty_iff_false, iff_false, not_le]
    exact hε
  simp only [hempty, measure_empty]
  exact tendsto_const_nhds

private lemma tendstoInMeasure_add_const {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {X Y : ℕ → Ω → E} {c₁ c₂ : E}
    (hX : TendstoInMeasure P X atTop (fun _ => c₁))
    (hY : TendstoInMeasure P Y atTop (fun _ => c₂)) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop (fun _ => c₁ + c₂) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hpX := (tendstoInMeasure_iff_norm.mp hX) (ε / 2) (half_pos hε)
  have hpY := (tendstoInMeasure_iff_norm.mp hY) (ε / 2) (half_pos hε)
  have hsum : Tendsto (fun n => P {ω | ε / 2 ≤ ‖X n ω - c₁‖} + P {ω | ε / 2 ≤ ‖Y n ω - c₂‖})
      atTop (𝓝 0) := by simpa using hpX.add hpY
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  have heq : X n ω + Y n ω - (c₁ + c₂) = (X n ω - c₁) + (Y n ω - c₂) := by abel
  have htri : ‖X n ω + Y n ω - (c₁ + c₂)‖ ≤ ‖X n ω - c₁‖ + ‖Y n ω - c₂‖ := by
    rw [heq]; exact norm_add_le _ _
  linarith [hnot.1, hnot.2]

private lemma tendstoInMeasure_sub_const {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {X Y : ℕ → Ω → E} {c₁ c₂ : E}
    (hX : TendstoInMeasure P X atTop (fun _ => c₁))
    (hY : TendstoInMeasure P Y atTop (fun _ => c₂)) :
    TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop (fun _ => c₁ - c₂) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hpX := (tendstoInMeasure_iff_norm.mp hX) (ε / 2) (half_pos hε)
  have hpY := (tendstoInMeasure_iff_norm.mp hY) (ε / 2) (half_pos hε)
  have hsum : Tendsto (fun n => P {ω | ε / 2 ≤ ‖X n ω - c₁‖} + P {ω | ε / 2 ≤ ‖Y n ω - c₂‖})
      atTop (𝓝 0) := by simpa using hpX.add hpY
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  have heq : X n ω - Y n ω - (c₁ - c₂) = (X n ω - c₁) - (Y n ω - c₂) := by abel
  have htri : ‖X n ω - Y n ω - (c₁ - c₂)‖ ≤ ‖X n ω - c₁‖ + ‖Y n ω - c₂‖ := by
    rw [heq]; exact norm_sub_le _ _
  linarith [hnot.1, hnot.2]

private lemma cluster_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    (hInd : ∀ m : ℕ, Ch04.Assumption4_4 P (ng m) (Yg m) (Xg m))
    {β : Fin k → ℝ} {r s M_mom : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hmom : ∀ (m : ℕ) (g : Fin (G m)) (i : Fin (ng m g)),
      (∀ a : Fin k, MemLp (fun ω => Xg m g ω i a) (ENNReal.ofReal (2 * s)) P) ∧
      MemLp (fun ω => Yg m g ω i - (Xg m g ω *ᵥ β) i) (ENNReal.ofReal (2 * s)) P ∧
      (∫ ω, ‖WithLp.toLp 2 (Xg m g ω i)‖ ^ (2 * s) ∂P ≤ M_mom) ∧
      (∫ ω, |Yg m g ω i - (Xg m g ω *ᵥ β) i| ^ (2 * s) ∂P ≤ M_mom)) :
    let eg : ∀ m (g : Fin (G m)), Ω → Fin (ng m g) → ℝ :=
      fun m g ω i => Yg m g ω i - (Xg m g ω *ᵥ β) i
    let xvec : ∀ m (g : Fin (G m)) (_ : Fin (ng m g)), Ω → EuclideanSpace ℝ (Fin k) :=
      fun m g i ω => WithLp.toLp 2 (Xg m g ω i)
    (∀ m g i, Measurable (xvec m g i)) ∧
    (∀ m g i, Measurable (fun ω => eg m g ω i)) ∧
    (∀ m g i, Integrable (fun ω => ‖xvec m g i ω‖ ^ (2 * s)) P) ∧
    (∀ m g i, MemLp (fun ω => eg m g ω i) (ENNReal.ofReal (2 * s)) P) ∧
    (∀ {p : ℝ}, 0 < p → p ≤ 2 * s → ∀ m g i,
      Integrable (fun ω => ‖xvec m g i ω‖ ^ p) P ∧
        ∫ ω, ‖xvec m g i ω‖ ^ p ∂P ≤ 1 + M_mom) ∧
    (∀ {p : ℝ}, 0 < p → p ≤ 2 * s → ∀ m g i,
      Integrable (fun ω => |eg m g ω i| ^ p) P ∧
        ∫ ω, |eg m g ω i| ^ p ∂P ≤ 1 + M_mom) := by
  intro eg xvec
  have hs2 : 2 ≤ s := hr.trans hrs
  have h2s_pos : 0 < 2 * s := by linarith
  have hxvec_meas : ∀ m g i, Measurable (xvec m g i) := fun m g i =>
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp
      (Measurable.of_eval fun a => (hInd m).measurable_X g i a)
  have heg_m : ∀ m g i, Measurable (fun ω => eg m g ω i) := fun m g i =>
    ((measurable_pi_apply i).comp ((hInd m).measurable_Y g)).sub
      (Finset.measurable_sum Finset.univ fun a _ =>
        ((hInd m).measurable_X g i a).mul measurable_const)
  have hxvec_int2s : ∀ m g i, Integrable (fun ω => ‖xvec m g i ω‖ ^ (2 * s)) P := by
    intro m g i
    have hs1 : 1 ≤ s := by linarith
    have hdom : Integrable (fun ω => (k : ℝ) ^ (s - 1) * ∑ a : Fin k, |Xg m g ω i a| ^ (2 * s)) P :=
      (integrable_finsetSum Finset.univ fun a _ => by
        simpa only [Real.norm_eq_abs] using
          integrable_norm_rpow_of_memLp h2s_pos ((hmom m g i).1 a)).const_mul _
    refine hdom.mono' (((hxvec_meas m g i).norm.pow_const (2 * s)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : ‖xvec m g i ω‖ ^ (2 * s) = (∑ a : Fin k, |Xg m g ω i a| ^ 2) ^ s := by
      have hsq : ‖xvec m g i ω‖ ^ (2 : ℝ) = ∑ a : Fin k, |Xg m g ω i a| ^ 2 := by
        rw [Real.rpow_two, PiLp.norm_sq_eq_of_L2]
        simp [xvec, Real.norm_eq_abs]
      rw [Real.rpow_mul (norm_nonneg _), hsq]
    rw [h1]
    refine (sum_rpow_le_card_rpow_mul_sum hs1 (fun a => |Xg m g ω i a| ^ 2)
      (fun _ => sq_nonneg _)).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  have heg_Lp2s : ∀ m g i, MemLp (fun ω => eg m g ω i) (ENNReal.ofReal (2 * s)) P :=
    fun m g i => (hmom m g i).2.1
  have hx_int_p : ∀ {p : ℝ}, 0 < p → p ≤ 2 * s → ∀ m g i,
      Integrable (fun ω => ‖xvec m g i ω‖ ^ p) P ∧
        ∫ ω, ‖xvec m g i ω‖ ^ p ∂P ≤ 1 + M_mom := by
    intro p hp hple m g i
    have hint2 : Integrable (fun ω => ‖xvec m g i ω‖ ^ (2 * s)) P := hxvec_int2s m g i
    have hint1 : Integrable (fun ω => ‖xvec m g i ω‖ ^ p) P :=
      ((integrable_const 1).add hint2).mono'
        (((hxvec_meas m g i).norm.pow_const p).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          exact rpow_le_one_add_rpow (norm_nonneg _) hp.le hple)
    have hm := integral_mono hint1 ((integrable_const 1).add hint2) fun ω =>
      rpow_le_one_add_rpow (norm_nonneg _) hp.le hple
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const 1) hint2, integral_const, probReal_univ, one_smul] at hm
    dsimp only [xvec] at hm ⊢
    exact ⟨hint1, by linarith [(hmom m g i).2.2.1]⟩
  have he_int_p : ∀ {p : ℝ}, 0 < p → p ≤ 2 * s → ∀ m g i,
      Integrable (fun ω => |eg m g ω i| ^ p) P ∧
        ∫ ω, |eg m g ω i| ^ p ∂P ≤ 1 + M_mom := by
    intro p hp hple m g i
    have hLp : MemLp (fun ω => eg m g ω i) (ENNReal.ofReal p) P :=
      (heg_Lp2s m g i).mono_exponent (ENNReal.ofReal_le_ofReal hple)
    have hint1 : Integrable (fun ω => |eg m g ω i| ^ p) P := by
      simpa only [Real.norm_eq_abs] using integrable_norm_rpow_of_memLp hp hLp
    have hint2 : Integrable (fun ω => |eg m g ω i| ^ (2 * s)) P := by
      simpa only [Real.norm_eq_abs] using integrable_norm_rpow_of_memLp h2s_pos (heg_Lp2s m g i)
    have hm := integral_mono hint1 ((integrable_const 1).add hint2) fun ω =>
      rpow_le_one_add_rpow (abs_nonneg _) hp.le hple
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const 1) hint2, integral_const, probReal_univ, one_smul] at hm
    dsimp only [eg] at hm ⊢
    exact ⟨hint1, by linarith [(hmom m g i).2.2.2]⟩
  exact ⟨hxvec_meas, heg_m, hxvec_int2s, heg_Lp2s, hx_int_p, he_int_p⟩

private lemma cluster_design_and_gram_wlln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    (hInd : ∀ m : ℕ, Ch04.Assumption4_4 P (ng m) (Yg m) (Xg m))
    {β : Fin k → ℝ} {r s M_mom q_lo lam_lo lam_hi : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hM : 0 ≤ M_mom) (hq_lo : 0 < q_lo) (hlam_lo : 0 < lam_lo)
    (hcl_max : Tendsto
      (fun m : ℕ =>
        ((Finset.univ.sup fun g : Fin (G m) => ng m g ^ 2 : ℕ) : ℝ) /
          ((∑ g : Fin (G m), ng m g : ℕ) : ℝ))
      atTop (𝓝 0))
    (hmom : ∀ (m : ℕ) (g : Fin (G m)) (i : Fin (ng m g)),
      (∀ a : Fin k, MemLp (fun ω => Xg m g ω i a) (ENNReal.ofReal (2 * s)) P) ∧
      MemLp (fun ω => Yg m g ω i - (Xg m g ω *ᵥ β) i) (ENNReal.ofReal (2 * s)) P ∧
      (∫ ω, ‖WithLp.toLp 2 (Xg m g ω i)‖ ^ (2 * s) ∂P ≤ M_mom) ∧
      (∫ ω, |Yg m g ω i - (Xg m g ω *ᵥ β) i| ^ (2 * s) ∂P ≤ M_mom)) :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    (∀ m : ℕ, q_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Q_pop m) →
    (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
      Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
    let V_n : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ((Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹)
    let V_inv_sqrt : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m => (CFC.sqrt (V_n m))⁻¹
    let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
      fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
    let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
    let sum_Acl2 : ℕ → Ω → ℝ := fun m ω =>
      ((n_tot m : ℝ)⁻¹) ^ 2 * ∑ g : Fin (G m), (‖Xg m g ω‖ ^ 2) ^ 2
    let max_Acl_div_n : ℕ → Ω → ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ * ((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ)
    let c_V : ℝ := lam_lo / (1 + M_mom) ^ 2
    Tendsto n_tot atTop atTop ∧
    TendstoInMeasure P sum_Acl2 atTop (fun _ => (0 : ℝ)) ∧
    TendstoInMeasure P max_Acl_div_n atTop (fun _ => (0 : ℝ)) ∧
    TendstoInMeasure P (fun (m : ℕ) ω => Q_hat m ω - Q_pop m) atTop (fun _ => 0) ∧
    (∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v)) ∧
    (∀ m, (Q_pop m).PosDef ∧ ‖(Q_pop m)⁻¹‖ ≤ Real.sqrt k / q_lo) ∧
    (∀ m, (V_n m)ᵀ = V_n m) ∧
    (∀ m (v : Fin k → ℝ), ((n_tot m : ℝ)⁻¹ * c_V) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (V_n m *ᵥ v)) ∧
    (∀ m, (V_n m).PosDef ∧ ‖V_inv_sqrt m‖ ^ 2 ≤ ((k : ℝ) / c_V) * (n_tot m : ℝ)) ∧
    TendstoInMeasure P
      (fun (m : ℕ) ω =>
        ((Finset.univ.sup fun g : Fin (G m) =>
          ‖Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
  intro n_tot Q_pop Ω_pop hQ_lo hΩ_lu V_n V_inv_sqrt X_st Q_hat_out sum_Acl2_out max_Acl_div_n_out c_V_out
  have hs2 : 2 ≤ s := hr.trans hrs
  have h2s_ge4 : (4 : ℝ) ≤ 2 * s := by linarith
  let xvec : ∀ m (g : Fin (G m)) (_ : Fin (ng m g)), Ω → EuclideanSpace ℝ (Fin k) :=
    fun m g i ω => WithLp.toLp 2 (Xg m g ω i)
  obtain ⟨hxvec_meas, _, _, _, hx_int_p, _⟩ := cluster_moment_integrable hInd hr hrs hmom
  -- Total sample size `n_tot m → ∞` as `m → ∞` (since `max_g ng^2 / n → 0` and `∑ ng ≥ 1`)
  have hn_top : Tendsto n_tot atTop atTop := by
    rw [tendsto_atTop]
    intro B
    rcases le_or_gt B 1 with hB1 | hB1
    · exact Eventually.of_forall fun m => le_trans (by omega) (hn_pos m)
    · have hpos : 0 < (1 : ℝ) / (B : ℝ) := by positivity
      have hev := (Metric.tendsto_nhds.mp hcl_max) (1 / (B : ℝ)) hpos
      filter_upwards [hev] with m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hm
      -- At least one cluster `g₀` has `ng m g₀ ≥ 1` since `1 ≤ ∑ g, ng m g`
      obtain ⟨g₀, _, hg₀⟩ : ∃ g₀ ∈ Finset.univ, 1 ≤ ng m g₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ g : Fin (G m), ng m g = 0 :=
          Finset.sum_eq_zero fun g hg => Nat.lt_one_iff.mp (hall g hg)
        exact absurd (hn_pos m) (by rw [h0]; omega)
      have hsup_ge1 : (1 : ℝ) ≤ (Finset.univ.sup fun g : Fin (G m) => ng m g ^ 2 : ℕ) := by
        have h1 : 1 ≤ ng m g₀ ^ 2 := by nlinarith
        exact_mod_cast h1.trans (Finset.le_sup (f := fun g : Fin (G m) => ng m g ^ 2) (Finset.mem_univ g₀))
      have hn_r_pos : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
      have hdiv_lt : (1 : ℝ) / (n_tot m : ℝ) < 1 / (B : ℝ) :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right hsup_ge1 hn_r_pos.le) hm
      have hBr : (B : ℝ) < (n_tot m : ℝ) := by
        have hB_pos : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_div_iff₀ hn_r_pos hB_pos] at hdiv_lt
        linarith
      exact le_of_lt (Nat.cast_lt.mp hBr)
  -- Cluster size ratio `∑_g n_g^2 / n^2 → 0`
  have hsum_ng2_div_n2 : Tendsto
      (fun m : ℕ => (∑ g : Fin (G m), (ng m g : ℝ) ^ 2) / (n_tot m : ℝ) ^ 2) atTop (𝓝 0) := by
    let max_ratio : ℕ → ℝ := fun m =>
      ((Finset.univ.sup fun g : Fin (G m) => ng m g ^ 2 : ℕ) : ℝ) / (n_tot m : ℝ)
    have hsqrt : Tendsto (fun m => Real.sqrt (max_ratio m)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hcl_max
      rw [Real.sqrt_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)) fun m => ?_
    have hn1 : 1 ≤ (n_tot m : ℝ) := Nat.one_le_cast.mpr (hn_pos m)
    have hn0 : 0 < (n_tot m : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    set M_nat : ℕ := Finset.univ.sup fun g : Fin (G m) => ng m g ^ 2
    have hng_le : ∀ g : Fin (G m), (ng m g : ℝ) ≤ Real.sqrt (M_nat : ℝ) := fun g => by
      have hsq_le : ng m g ^ 2 ≤ M_nat :=
        Finset.le_sup (f := fun h : Fin (G m) => ng m h ^ 2) (Finset.mem_univ g)
      have hsq_r : (ng m g : ℝ) ^ 2 ≤ (M_nat : ℝ) := by exact_mod_cast hsq_le
      rw [← Real.sqrt_sq (Nat.cast_nonneg (ng m g))]
      exact Real.sqrt_le_sqrt hsq_r
    have hsum_le : ∑ g : Fin (G m), (ng m g : ℝ) ^ 2 ≤
        Real.sqrt (M_nat : ℝ) * (n_tot m : ℝ) := by
      calc ∑ g : Fin (G m), (ng m g : ℝ) ^ 2
          = ∑ g : Fin (G m), (ng m g : ℝ) * (ng m g : ℝ) :=
            Finset.sum_congr rfl fun _ _ => sq _
        _ ≤ ∑ g : Fin (G m), Real.sqrt (M_nat : ℝ) * (ng m g : ℝ) :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hng_le g) (Nat.cast_nonneg _)
        _ = Real.sqrt (M_nat : ℝ) * (n_tot m : ℝ) := by
            rw [← Finset.mul_sum]; dsimp only [n_tot]; push_cast; rfl
    calc (∑ g : Fin (G m), (ng m g : ℝ) ^ 2) / (n_tot m : ℝ) ^ 2
        ≤ (Real.sqrt (M_nat : ℝ) * (n_tot m : ℝ)) / (n_tot m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
      _ = Real.sqrt (M_nat : ℝ) / (n_tot m : ℝ) := by field_simp [hn0.ne']
      _ ≤ Real.sqrt (M_nat : ℝ) / Real.sqrt (n_tot m : ℝ) := by
          refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hn0) ?_
          have hsq : Real.sqrt (n_tot m : ℝ) ^ 2 ≤ (n_tot m : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hn0.le]
            nlinarith
          nlinarith [Real.sqrt_nonneg (n_tot m : ℝ)]
      _ = Real.sqrt (max_ratio m) := (Real.sqrt_div (Nat.cast_nonneg M_nat) _).symm
  -- Cluster squared Frobenius norm `A_cl m g ω := ‖Xg m g ω‖ ^ 2 = ∑_i ‖xvec m g i ω‖ ^ 2`
  let A_cl : ∀ m, Fin (G m) → Ω → ℝ := fun m g ω => ‖Xg m g ω‖ ^ 2
  have hAcl_eq : ∀ m g ω, A_cl m g ω = ∑ i : Fin (ng m g), ‖xvec m g i ω‖ ^ 2 := by
    intro m g ω
    dsimp only [A_cl, xvec]
    rw [matrix_frobenius_norm_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
  -- Step A: `sum_Acl2 m ω := n_tot⁻¹ ^ 2 * ∑_g (A_cl m g ω)^2 →p 0`
  let sum_Acl2 : ℕ → Ω → ℝ := fun m ω =>
    (n_tot m : ℝ)⁻¹ ^ 2 * ∑ g : Fin (G m), (A_cl m g ω) ^ 2
  have hAcl_L2 : ∀ m g, Integrable (fun ω => (A_cl m g ω) ^ 2) P ∧
      ∫ ω, (A_cl m g ω) ^ 2 ∂P ≤ (ng m g : ℝ) ^ 2 * (1 + M_mom) := by
    intro m g
    have hu_int : ∀ i : Fin (ng m g),
        Integrable (fun ω => ‖‖xvec m g i ω‖ ^ 2‖ ^ (2 : ℝ)) P ∧
          ∫ ω, ‖‖xvec m g i ω‖ ^ 2‖ ^ (2 : ℝ) ∂P ≤ 1 + M_mom := by
      intro i
      obtain ⟨hi1, hi2⟩ := hx_int_p (by norm_num : (0 : ℝ) < 4) h2s_ge4 m g i
      have hpt : ∀ ω, ‖‖xvec m g i ω‖ ^ 2‖ ^ (2 : ℝ) = ‖xvec m g i ω‖ ^ (4 : ℝ) := fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, ← pow_mul]
        exact (Real.rpow_natCast ‖xvec m g i ω‖ 4).symm
      simp_rw [hpt]
      exact ⟨hi1, hi2⟩
    have hj := integral_norm_sum_rpow_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      (u := fun i ω => ‖xvec m g i ω‖ ^ 2)
      (fun i => ((continuous_norm.pow 2).measurable.comp (hxvec_meas m g i)).aestronglyMeasurable)
      (fun i => (hu_int i).1) (fun i => (hu_int i).2)
    have hpt : ∀ ω, (A_cl m g ω) ^ 2 = ‖∑ i : Fin (ng m g), ‖xvec m g i ω‖ ^ 2‖ ^ (2 : ℝ) := by
      intro ω
      rw [hAcl_eq m g ω, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.rpow_two]
    simp_rw [← hpt, Real.rpow_two] at hj
    exact hj
  have hsum_Acl2_inm : TendstoInMeasure P sum_Acl2 atTop (fun _ => (0 : ℝ)) := by
    have hnn : ∀ m ω, 0 ≤ sum_Acl2 m ω := fun m ω =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hint : ∀ m, Integrable (fun ω => ‖sum_Acl2 m ω‖) P := fun m => by
      have h := (integrable_finsetSum Finset.univ fun g _ => (hAcl_L2 m g).1).const_mul
        ((n_tot m : ℝ)⁻¹ ^ 2)
      exact h.congr (Eventually.of_forall fun ω => (Real.norm_of_nonneg (hnn m ω)).symm)
    refine tendstoInMeasure_zero_of_l1_tendsto_zero hint ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using hsum_ng2_div_n2.const_mul (1 + M_mom))
      (fun m => integral_nonneg fun _ => norm_nonneg _) fun m => ?_
    have heq : ∫ ω, ‖sum_Acl2 m ω‖ ∂P =
        (n_tot m : ℝ)⁻¹ ^ 2 * ∑ g : Fin (G m), ∫ ω, (A_cl m g ω) ^ 2 ∂P := by
      have h1 : ∀ ω, ‖sum_Acl2 m ω‖ = sum_Acl2 m ω := fun ω => Real.norm_of_nonneg (hnn m ω)
      simp_rw [h1]
      dsimp only [sum_Acl2]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun g _ => (hAcl_L2 m g).1]
    rw [heq]
    calc (n_tot m : ℝ)⁻¹ ^ 2 * ∑ g : Fin (G m), ∫ ω, (A_cl m g ω) ^ 2 ∂P
        ≤ (n_tot m : ℝ)⁻¹ ^ 2 * ∑ g : Fin (G m), (ng m g : ℝ) ^ 2 * (1 + M_mom) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => (hAcl_L2 m g).2) (sq_nonneg _)
      _ = (1 + M_mom) * ((∑ g : Fin (G m), (ng m g : ℝ) ^ 2) / (n_tot m : ℝ) ^ 2) := by
          rw [← Finset.sum_mul, inv_pow, div_eq_mul_inv]; ring
  -- Consequence A1: `max_Acl_div_n m ω := max_g (A_cl m g ω / n_tot m) →p 0`
  let max_Acl_div_n : ℕ → Ω → ℝ := fun m ω =>
    (n_tot m : ℝ)⁻¹ * ((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ)
  have hmax_Acl_inm : TendstoInMeasure P max_Acl_div_n atTop (fun _ => (0 : ℝ)) := by
    have hsqrt_sum : TendstoInMeasure P (fun m ω => Real.sqrt (sum_Acl2 m ω)) atTop
        (fun _ => (0 : ℝ)) := by
      simpa using Ch06.theorem_6_6 Real.continuous_sqrt.continuousAt hsum_Acl2_inm
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hp := (tendstoInMeasure_iff_norm.mp hsqrt_sum) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => zero_le) fun m => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    have hnn_lhs : 0 ≤ max_Acl_div_n m ω :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (NNReal.coe_nonneg _)
    rw [abs_of_nonneg hnn_lhs] at hω
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq_le : (max_Acl_div_n m ω) ^ 2 ≤ sum_Acl2 m ω := by
      dsimp only [max_Acl_div_n, sum_Acl2]
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsup_sqrt : ((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ) ≤
          Real.sqrt (∑ g : Fin (G m), (A_cl m g ω) ^ 2) := by
        refine coe_finset_sup_le Finset.univ (fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2)
          (Real.sqrt_nonneg _) fun g _ => ?_
        dsimp only [A_cl]
        have hg_sq : (‖Xg m g ω‖ ^ 2) ^ 2 ≤ ∑ h : Fin (G m), (‖Xg m h ω‖ ^ 2) ^ 2 :=
          Finset.single_le_sum (f := fun h => (‖Xg m h ω‖ ^ 2) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ g)
        simpa [Real.sqrt_sq (sq_nonneg ‖Xg m g ω‖)] using Real.sqrt_le_sqrt hg_sq
      calc (((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ)) ^ 2
          ≤ (Real.sqrt (∑ g : Fin (G m), (A_cl m g ω) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (NNReal.coe_nonneg _) hsup_sqrt 2
        _ = ∑ g : Fin (G m), (A_cl m g ω) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact hω.trans (by simpa [Real.sqrt_sq hnn_lhs] using Real.sqrt_le_sqrt hsq_le)
  -- Step B: Sample Gram consistency `Q_hat m ω - Q_pop m →p 0`
  let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
    (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
  have hQhat_sum : ∀ m ω, Q_hat m ω = (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ * Xg m g ω := by
    intro m ω
    dsimp only [Q_hat, X_st]
    congr 1
    ext a b
    simp only [Ch04.ch04b_clusterDesign, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.sum_apply]
    exact Fintype.sum_sigma (f := fun p : Σ g : Fin (G m), Fin (ng m g) =>
      Xg m p.1 ω p.2 a * Xg m p.1 ω p.2 b)
  have hQhat_diff_inm : TendstoInMeasure P (fun (m : ℕ) ω => Q_hat m ω - Q_pop m)
      atTop (fun _ => 0) := by
    let W_Q : ∀ m, Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ :=
      fun m g ω => (Xg m g ω)ᵀ * Xg m g ω
    have hWQ_ind : ∀ m, iIndepFun (W_Q m) P := fun m => by
      refine (hInd m).indep_clusters.comp
        (fun g (p : (Fin (ng m g) → ℝ) × (Fin (ng m g) → Fin k → ℝ)) =>
          (Matrix.of p.2)ᵀ * Matrix.of p.2) (fun g => ?_)
      refine Continuous.measurable ?_
      have hc : Continuous (fun p : (Fin (ng m g) → ℝ) × (Fin (ng m g) → Fin k → ℝ) =>
          Matrix.of p.2) := continuous_snd
      exact (hc.matrix_transpose).matrix_mul hc
    have hWQ_frob : ∀ m g ω, ‖W_Q m g ω‖ ≤ A_cl m g ω := fun m g ω => by
      dsimp only [W_Q, A_cl]
      calc ‖(Xg m g ω)ᵀ * Xg m g ω‖ ≤ ‖(Xg m g ω)ᵀ‖ * ‖Xg m g ω‖ := matrix_frob_mul_le _ _
        _ = ‖Xg m g ω‖ ^ 2 := by
            have ht : ‖(Xg m g ω)ᵀ‖ = ‖Xg m g ω‖ := matrix_frobenius_norm_transpose _
            rw [ht, sq]
    have hWQ_L2 : ∀ m g a b, MemLp (fun ω => W_Q m g ω a b) 2 P := fun m g a b => by
      have hm : Measurable (fun ω => W_Q m g ω a b) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          ((hInd m).measurable_X g i a).mul ((hInd m).measurable_X g i b)
      have hab_sq : ∀ ω, |W_Q m g ω a b| ^ 2 ≤ (A_cl m g ω) ^ 2 := fun ω => by
        have h1 : |W_Q m g ω a b| ≤ ‖W_Q m g ω‖ := by
          have hsq : |W_Q m g ω a b| ^ 2 ≤ ‖W_Q m g ω‖ ^ 2 := by
            rw [matrix_frobenius_norm_sq]
            have ha := Finset.single_le_sum
              (f := fun a' : Fin k => ∑ b' : Fin k, ‖W_Q m g ω a' b'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
            have hb := Finset.single_le_sum (f := fun b' : Fin k => ‖W_Q m g ω a b'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
            simpa [Real.norm_eq_abs] using hb.trans ha
          nlinarith [norm_nonneg (W_Q m g ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (hWQ_frob m g ω)) 2
      have hint_sq : Integrable (fun ω => |W_Q m g ω a b| ^ 2) P :=
        (hAcl_L2 m g).1.mono' (hm.abs.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hab_sq ω)
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
        (hint_sq.congr (Eventually.of_forall fun ω => sq_abs _))
    -- Use `indep_sum_centered_frob_sq_le` + AM-GM to get `L¹` convergence to `0`.
    have hdiff_eq : ∀ m ω, Q_hat m ω - Q_pop m =
        (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
          (W_Q m g ω - Matrix.of fun a b => ∫ ω', W_Q m g ω' a b ∂P) := by
      intro m ω
      rw [hQhat_sum m ω]
      dsimp only [Q_pop, W_Q]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    have hint_norm : ∀ m, Integrable (fun ω => ‖Q_hat m ω - Q_pop m‖) P := fun m => by
      have hsq_int := (indep_sum_centered_frob_sq_le (hWQ_ind m) (hWQ_L2 m)).1
      have hdom : Integrable (fun ω => (1 : ℝ) + ((n_tot m : ℝ)⁻¹) ^ 2 *
          ‖∑ g : Fin (G m), (W_Q m g ω - Matrix.of fun a b => ∫ ω', W_Q m g ω' a b ∂P)‖ ^ 2) P :=
        (integrable_const 1).add (hsq_int.const_mul _)
      have hm : Measurable (fun ω => ‖Q_hat m ω - Q_pop m‖) := by
        refine measurable_matrix_frob_norm fun a b => ?_
        have hfn : (fun ω => (Q_hat m ω - Q_pop m) a b) =
            fun ω => (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
              ∑ i : Fin (ng m g), Xg m g ω i a * Xg m g ω i b - Q_pop m a b := by
          ext ω; rw [Matrix.sub_apply, hQhat_sum m ω]
          simp [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply]
        rw [hfn]
        exact ((Finset.measurable_sum Finset.univ fun g _ =>
          Finset.measurable_sum Finset.univ fun i _ =>
            ((hInd m).measurable_X g i a).mul ((hInd m).measurable_X g i b)).const_mul _).sub
          measurable_const
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), hdiff_eq m ω, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      set t := (n_tot m : ℝ)⁻¹ *
        ‖∑ g : Fin (G m), (W_Q m g ω - Matrix.of fun a b => ∫ ω', W_Q m g ω' a b ∂P)‖
      have ht : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
      simpa [t, mul_pow] using ht
    refine tendstoInMeasure_zero_of_l1_tendsto_zero hint_norm ?_
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hα : 0 < δ / 2 := half_pos hδ
    have hlim2 : Tendsto (fun m =>
        ((1 + M_mom) * ((∑ g : Fin (G m), (ng m g : ℝ) ^ 2) / (n_tot m : ℝ) ^ 2)) / δ)
        atTop (𝓝 0) := by
      simpa [mul_zero, zero_div] using (hsum_ng2_div_n2.const_mul (1 + M_mom)).div_const δ
    filter_upwards [(Metric.tendsto_nhds.mp hlim2) (δ / 2) hα] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (mul_nonneg (by linarith) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _))) hδ.le)] at hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hortho := indep_sum_centered_frob_sq_le (hWQ_ind m) (hWQ_L2 m)
    have hsq_le_sum : ∫ ω, ‖Q_hat m ω - Q_pop m‖ ^ 2 ∂P ≤
        (1 + M_mom) * ((∑ g : Fin (G m), (ng m g : ℝ) ^ 2) / (n_tot m : ℝ) ^ 2) := by
      have h1 : ∀ ω, ‖Q_hat m ω - Q_pop m‖ ^ 2 = ((n_tot m : ℝ)⁻¹) ^ 2 *
          ‖∑ g : Fin (G m), (W_Q m g ω - Matrix.of fun a b => ∫ ω', W_Q m g ω' a b ∂P)‖ ^ 2 := by
        intro ω
        rw [hdiff_eq m ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
      simp_rw [h1]
      rw [integral_const_mul]
      calc ((n_tot m : ℝ)⁻¹) ^ 2 *
            ∫ ω, ‖∑ g : Fin (G m), (W_Q m g ω - Matrix.of fun a b => ∫ ω', W_Q m g ω' a b ∂P)‖ ^ 2 ∂P
          ≤ ((n_tot m : ℝ)⁻¹) ^ 2 * ∑ g : Fin (G m), ∫ ω, ‖W_Q m g ω‖ ^ 2 ∂P :=
            mul_le_mul_of_nonneg_left hortho.2 (sq_nonneg _)
        _ ≤ ((n_tot m : ℝ)⁻¹) ^ 2 * ∑ g : Fin (G m), (ng m g : ℝ) ^ 2 * (1 + M_mom) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) (sq_nonneg _)
            have hW_int : Integrable (fun ω => ‖W_Q m g ω‖ ^ 2) P := by
              refine (hAcl_L2 m g).1.mono' ?_ (Eventually.of_forall fun ω => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (norm_nonneg _) (hWQ_frob m g ω) 2)
              exact ((measurable_matrix_frob_norm fun a b =>
                Finset.measurable_sum Finset.univ fun i _ =>
                  ((hInd m).measurable_X g i a).mul ((hInd m).measurable_X g i b)).pow_const 2).aestronglyMeasurable
            exact (integral_mono hW_int (hAcl_L2 m g).1 fun ω =>
              pow_le_pow_left₀ (norm_nonneg _) (hWQ_frob m g ω) 2).trans (hAcl_L2 m g).2
        _ = (1 + M_mom) * ((∑ g : Fin (G m), (ng m g : ℝ) ^ 2) / (n_tot m : ℝ) ^ 2) := by
            rw [← Finset.sum_mul, inv_pow, div_eq_mul_inv]; ring
    have hnorm_sq_int : Integrable (fun ω => ‖Q_hat m ω - Q_pop m‖ ^ 2) P := by
      have h1 : ∀ ω, ‖Q_hat m ω - Q_pop m‖ ^ 2 = ((n_tot m : ℝ)⁻¹) ^ 2 *
          ‖∑ g : Fin (G m), (W_Q m g ω - Matrix.of fun a b => ∫ ω', W_Q m g ω' a b ∂P)‖ ^ 2 := by
        intro ω
        rw [hdiff_eq m ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
      simp_rw [h1]
      exact hortho.1.const_mul _
    have hamgm : ∫ ω, ‖Q_hat m ω - Q_pop m‖ ∂P ≤
        δ / 4 + (∫ ω, ‖Q_hat m ω - Q_pop m‖ ^ 2 ∂P) / δ := by
      have hpt : ∀ ω, ‖Q_hat m ω - Q_pop m‖ ≤ δ / 4 + ‖Q_hat m ω - Q_pop m‖ ^ 2 / δ := fun ω => by
        have hpos : 0 < δ := hδ
        rw [← sub_nonneg]
        have : δ / 4 + ‖Q_hat m ω - Q_pop m‖ ^ 2 / δ - ‖Q_hat m ω - Q_pop m‖ =
            (‖Q_hat m ω - Q_pop m‖ - δ / 2) ^ 2 / δ := by field_simp [hpos.ne']; ring
        rw [this]
        exact div_nonneg (sq_nonneg _) hpos.le
      have hrhs_int := (integrable_const (δ / 4)).add (hnorm_sq_int.div_const δ)
      have hm_int := integral_mono (hint_norm m) hrhs_int hpt
      dsimp only [Pi.add_apply] at hm_int
      rw [integral_add (integrable_const _) (hnorm_sq_int.div_const δ),
        integral_const, probReal_univ, one_smul, integral_div] at hm_int
      exact hm_int
    have hdiv_le : (∫ ω, ‖Q_hat m ω - Q_pop m‖ ^ 2 ∂P) / δ ≤
        ((1 + M_mom) * ((∑ g : Fin (G m), (ng m g : ℝ) ^ 2) / (n_tot m : ℝ) ^ 2)) / δ :=
      div_le_div_of_nonneg_right hsq_le_sum hδ.le
    linarith
  -- Step C: Uniform bounds on `Q_pop m`, `(Q_pop m)⁻¹`, `V_n m`, and `V_inv_sqrt m`.
  have hQpop_symm : ∀ m, (Q_pop m)ᵀ = Q_pop m := fun m => by
    ext a b
    dsimp only [Q_pop]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun g _ => integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQpop_quad_lo : ∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v) := by
    intro m v
    have hpsd := Matrix.le_iff.mp (hQ_lo m)
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hnn
    exact hnn
  have hQpop_frob_le : ∀ m, ‖Q_pop m‖ ≤ 1 + M_mom := by
    intro m
    have hn1 : 1 ≤ (n_tot m : ℝ) := Nat.one_le_cast.mpr (hn_pos m)
    have hn0 : 0 < (n_tot m : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    -- Bound trace of `Q_pop m` and note `‖Q_pop m‖ ≤ tr(Q_pop m)`? Even simpler:
    -- `‖Q_pop m‖ ≤ n_tot⁻¹ * ∑_g ∑_i ∫ ‖vecMulVec x x‖ = n_tot⁻¹ * ∑_g ∑_i ∫ ‖x‖^2 ≤ 1 + M_mom`.
    have hQ_eq : Q_pop m = (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), ∑ i : Fin (ng m g),
        Matrix.of fun a b => ∫ ω, (xvec m g i ω).ofLp a * (xvec m g i ω).ofLp b ∂P := by
      dsimp only [Q_pop, xvec]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      ext a b
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [integral_finsetSum Finset.univ fun i _ => ?_]
      have hdom : Integrable (fun ω => ‖xvec m g i ω‖ ^ (2 : ℝ)) P :=
        (hx_int_p (by norm_num) (by linarith) m g i).1
      refine hdom.mono' (((hInd m).measurable_X g i a).mul
        ((hInd m).measurable_X g i b)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      have ha_sq : (Xg m g ω i a) ^ 2 ≤ ‖xvec m g i ω‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [xvec, Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun c : Fin k => (Xg m g ω i c) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have hb_sq : (Xg m g ω i b) ^ 2 ≤ ‖xvec m g i ω‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [xvec, Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun c : Fin k => (Xg m g ω i c) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      rw [Real.rpow_two, Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|Xg m g ω i a| - |Xg m g ω i b|), sq_abs (Xg m g ω i a),
        sq_abs (Xg m g ω i b)]
    rw [hQ_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
    have hterm_norm : ∀ (g : Fin (G m)) (i : Fin (ng m g)),
        ‖Matrix.of fun a b => ∫ ω, (xvec m g i ω).ofLp a * (xvec m g i ω).ofLp b ∂P‖ ≤
          1 + M_mom := by
      intro g i
      let Wx : Ω → Matrix (Fin k) (Fin k) ℝ := fun ω =>
        Matrix.vecMulVec (xvec m g i ω).ofLp (xvec m g i ω).ofLp
      have hWx_norm : ∀ ω, ‖Wx ω‖ = ‖xvec m g i ω‖ ^ (2 : ℝ) := fun ω => by
        dsimp only [Wx]
        rw [frobenius_norm_vecMulVec_cl, ← sq, Real.rpow_two]
      have hWx_int : ∀ a b, Integrable (fun ω => Wx ω a b) P := fun a b => by
        have hdom := (hx_int_p (by norm_num : (0 : ℝ) < 2) (by linarith) m g i).1
        refine hdom.mono' (((hInd m).measurable_X g i a).mul
          ((hInd m).measurable_X g i b)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
        have h1 : |Wx ω a b| ≤ ‖Wx ω‖ := by
          have hsq : |Wx ω a b| ^ 2 ≤ ‖Wx ω‖ ^ 2 := by
            rw [matrix_frobenius_norm_sq]
            have ha := Finset.single_le_sum (f := fun a' : Fin k => ∑ b' : Fin k, ‖Wx ω a' b'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
            have hb := Finset.single_le_sum (f := fun b' : Fin k => ‖Wx ω a b'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
            simpa [Real.norm_eq_abs] using hb.trans ha
          nlinarith [norm_nonneg (Wx ω)]
        rw [Real.norm_eq_abs]
        exact h1.trans_eq (hWx_norm ω)
      have hnorm_int : Integrable (fun ω => ‖Wx ω‖) P := by
        simp_rw [hWx_norm]
        exact (hx_int_p (by norm_num : (0 : ℝ) < 2) (by linarith) m g i).1
      have hfrob := frob_matrix_of_integral_le hWx_int hnorm_int
      simp_rw [hWx_norm] at hfrob
      exact hfrob.trans (hx_int_p (by norm_num : (0 : ℝ) < 2) (by linarith) m g i).2
    calc (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m), ∑ i : Fin (ng m g),
          Matrix.of fun a b => ∫ ω, (xvec m g i ω).ofLp a * (xvec m g i ω).ofLp b ∂P‖
        ≤ (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∑ i : Fin (ng m g), (1 + M_mom) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm_norm g i))
      _ = 1 + M_mom := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul]
          have hsum_ng : (∑ g : Fin (G m), (ng m g : ℝ)) = (n_tot m : ℝ) := by
            dsimp only [n_tot]; push_cast; rfl
          rw [hsum_ng, inv_mul_cancel_left₀ hn0.ne']
  have hQpop_inv_le : ∀ m, (Q_pop m).PosDef ∧ ‖(Q_pop m)⁻¹‖ ≤ Real.sqrt k / q_lo := fun m => by
    obtain ⟨h1, h2, _⟩ := posDef_and_inv_frob_le_of_lower_quad (hQpop_symm m) hq_lo (hQpop_quad_lo m)
    exact ⟨h1, h2⟩
  -- Lower quadratic bound on `V_n m`, hence `‖V_inv_sqrt m‖ ^ 2 ≤ C_V * n_tot m`.
  let q_hi : ℝ := 1 + M_mom
  have hq_hi_pos : 0 < q_hi := by dsimp only [q_hi]; linarith
  let c_V : ℝ := lam_lo / q_hi ^ 2
  have hc_V_pos : 0 < c_V := div_pos hlam_lo (sq_pos_of_pos hq_hi_pos)
  have hVn_symm : ∀ m, (V_n m)ᵀ = V_n m := fun m => by
    have hΩ_symm : (Ω_pop m)ᵀ = Ω_pop m := by
      ext a b
      dsimp only [Ω_pop]
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply]
      congr 1
      exact Finset.sum_congr rfl fun g _ => integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    have hQinv_symm : ((Q_pop m)⁻¹)ᵀ = (Q_pop m)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hQpop_symm m]
    dsimp only [V_n]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, hQinv_symm, hΩ_symm,
      Matrix.mul_assoc]
  have hVn_quad_lo : ∀ m (v : Fin k → ℝ),
      ((n_tot m : ℝ)⁻¹ * c_V) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (V_n m *ᵥ v) := by
    intro m v
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    let w : Fin k → ℝ := (Q_pop m)⁻¹ *ᵥ v
    have hQw : Q_pop m *ᵥ w = v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (hQpop_inv_le m).1.isUnit), Matrix.one_mulVec]
    have hv_le : v ⬝ᵥ v ≤ q_hi ^ 2 * (w ⬝ᵥ w) := by
      have h1 : ‖WithLp.toLp 2 v‖ ≤ q_hi * ‖WithLp.toLp 2 w‖ := by
        rw [← hQw]
        exact (frob_mulVec_le (Q_pop m) w).trans
          (mul_le_mul_of_nonneg_right (hQpop_frob_le m) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    have hwΩw : lam_lo * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Ω_pop m *ᵥ w) := by
      have hpsd := Matrix.le_iff.mp (hΩ_lu m).1
      have hnn := hpsd.dotProduct_mulVec_nonneg w
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hnn
      exact hnn
    have hQinv_symm : ((Q_pop m)⁻¹)ᵀ = (Q_pop m)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hQpop_symm m]
    have hvVw : v ⬝ᵥ (V_n m *ᵥ v) = (n_tot m : ℝ)⁻¹ * (w ⬝ᵥ (Ω_pop m *ᵥ w)) := by
      dsimp only [V_n, w]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      nth_rw 1 [← hQinv_symm]
      rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [hvVw, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
    calc c_V * (v ⬝ᵥ v)
        ≤ c_V * (q_hi ^ 2 * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hv_le hc_V_pos.le
      _ = lam_lo * (w ⬝ᵥ w) := by dsimp only [c_V]; field_simp [hq_hi_pos.ne']
      _ ≤ w ⬝ᵥ (Ω_pop m *ᵥ w) := hwΩw
  have hVinv_sqrt_le : ∀ m, (V_n m).PosDef ∧
      ‖V_inv_sqrt m‖ ^ 2 ≤ ((k : ℝ) / c_V) * (n_tot m : ℝ) := by
    intro m
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    obtain ⟨hPD, _, hS⟩ := posDef_and_inv_frob_le_of_lower_quad (hVn_symm m)
      (mul_pos (inv_pos.mpr hn0) hc_V_pos) (hVn_quad_lo m)
    refine ⟨hPD, hS.trans_eq ?_⟩
    field_simp [hn0.ne', hc_V_pos.ne']
  -- Step D: Cluster leverage vanishing `max_g ‖H_{gg}‖ →p 0` AND `(Q_hat m ω)⁻¹ - (Q_pop m)⁻¹ →p 0`.
  have hlev_inm : TendstoInMeasure P
      (fun (m : ℕ) ω =>
        ((Finset.univ.sup fun g : Fin (G m) =>
          ‖Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
    let bound_lev : ℕ → Ω → ℝ := fun m ω => (2 * Real.sqrt k / q_lo) * max_Acl_div_n m ω
    have hb_inm : TendstoInMeasure P bound_lev atTop (fun _ => (0 : ℝ)) := by
      simpa [mul_zero] using Ch06.theorem_6_6
        (continuous_const.mul continuous_id).continuousAt hmax_Acl_inm
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hpQ := (tendstoInMeasure_iff_norm.mp hQhat_diff_inm) (q_lo / 2) (half_pos hq_lo)
    have hpb := (tendstoInMeasure_iff_norm.mp hb_inm) ε hε
    have hsum2 : Tendsto (fun m =>
        P {ω | q_lo / 2 ≤ ‖Q_hat m ω - Q_pop m - 0‖} +
        P {ω | ε ≤ ‖bound_lev m ω - 0‖}) atTop (𝓝 0) := by
      simpa using hpQ.add hpb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum2
      (fun _ => zero_le) fun m => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨hQ_good, hb_good⟩ := hnot
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    have hQhat_symm : (Q_hat m ω)ᵀ = Q_hat m ω := by
      dsimp only [Q_hat]
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hQhat_quad : ∀ v : Fin k → ℝ, (q_lo / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_hat m ω *ᵥ v) := by
      intro v
      have h1 := hQpop_quad_lo m v
      have h2 := abs_dotProduct_mulVec_le_frob (Q_hat m ω - Q_pop m) v
      have hdiff_v : v ⬝ᵥ ((Q_hat m ω - Q_pop m) *ᵥ v) =
          v ⬝ᵥ (Q_hat m ω *ᵥ v) - v ⬝ᵥ (Q_pop m *ᵥ v) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      rw [hdiff_v] at h2
      have hnorm_le : ‖Q_hat m ω - Q_pop m‖ * (v ⬝ᵥ v) ≤ (q_lo / 2) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hQ_good.le
          (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
      linarith [(abs_le.mp h2).1]
    obtain ⟨_, hQhat_inv_le, _⟩ := posDef_and_inv_frob_le_of_lower_quad hQhat_symm
      (half_pos hq_lo) hQhat_quad
    have hQhat_inv_bound : ‖(Q_hat m ω)⁻¹‖ ≤ 2 * Real.sqrt k / q_lo := by
      refine hQhat_inv_le.trans_eq ?_; ring
    -- Bound each `‖H_{gg}‖` by `‖(Q_hat m ω)⁻¹‖ * (‖Xg m g ω‖ ^ 2 / n_tot m)`
    have hH_le : ∀ g : Fin (G m),
        ‖Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g‖ ≤ bound_lev m ω := by
      intro g
      have hXtX : (X_st m ω)ᵀ * X_st m ω = (n_tot m : ℝ) • Q_hat m ω := by
        dsimp only [Q_hat]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      have hH_eq : Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g =
          (n_tot m : ℝ)⁻¹ • (Xg m g ω * (Q_hat m ω)⁻¹ * (Xg m g ω)ᵀ) := by
        dsimp only [Ch04.ch04b_clusterLevBlock, X_st]
        rw [hXtX, Ch07.matrix_smul_inv hn0.ne', Matrix.mul_smul, Matrix.smul_mul]
      rw [hH_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
      have ht : ‖(Xg m g ω)ᵀ‖ = ‖Xg m g ω‖ := by
        exact matrix_frobenius_norm_transpose _
      have hmul : ‖Xg m g ω * (Q_hat m ω)⁻¹ * (Xg m g ω)ᵀ‖ ≤
          ‖(Q_hat m ω)⁻¹‖ * ‖Xg m g ω‖ ^ 2 := by
        calc ‖Xg m g ω * (Q_hat m ω)⁻¹ * (Xg m g ω)ᵀ‖
            ≤ ‖Xg m g ω * (Q_hat m ω)⁻¹‖ * ‖(Xg m g ω)ᵀ‖ := matrix_frob_mul_le _ _
          _ ≤ (‖Xg m g ω‖ * ‖(Q_hat m ω)⁻¹‖) * ‖(Xg m g ω)ᵀ‖ :=
              mul_le_mul_of_nonneg_right (matrix_frob_mul_le _ _) (norm_nonneg _)
          _ = ‖(Q_hat m ω)⁻¹‖ * ‖Xg m g ω‖ ^ 2 := by rw [ht]; ring
      have hg_max : ‖Xg m g ω‖ ^ 2 ≤
          ((Finset.univ.sup fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ 2 : ℝ≥0) : ℝ) := by
        have h1 : ‖Xg m g ω‖₊ ^ 2 ≤ Finset.univ.sup (fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ 2) :=
          Finset.le_sup (f := fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ 2) (Finset.mem_univ g)
        exact_mod_cast h1
      calc (n_tot m : ℝ)⁻¹ * ‖Xg m g ω * (Q_hat m ω)⁻¹ * (Xg m g ω)ᵀ‖
          ≤ (n_tot m : ℝ)⁻¹ * ((2 * Real.sqrt k / q_lo) *
              ((Finset.univ.sup fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
            exact hmul.trans (mul_le_mul hQhat_inv_bound hg_max (sq_nonneg _)
              (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hq_lo.le))
        _ = bound_lev m ω := by dsimp only [bound_lev, max_Acl_div_n]; ring
    have hsup_le : ((Finset.univ.sup fun g : Fin (G m) =>
        ‖Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g‖₊ : ℝ≥0) : ℝ) ≤ bound_lev m ω := by
      have hnn_b : 0 ≤ bound_lev m ω :=
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hq_lo.le)
          (mul_nonneg (inv_nonneg.mpr hn0.le) (NNReal.coe_nonneg _))
      exact coe_finset_sup_le Finset.univ
        (fun g : Fin (G m) => ‖Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g‖₊)
        hnn_b fun g _ => hH_le g
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)] at hω
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      hq_lo.le) (mul_nonneg (inv_nonneg.mpr hn0.le) (NNReal.coe_nonneg _)))] at hb_good
    linarith
  exact ⟨hn_top, hsum_Acl2_inm, hmax_Acl_inm, hQhat_diff_inm, hQpop_quad_lo, hQpop_inv_le,
    hVn_symm, hVn_quad_lo, hVinv_sqrt_le, hlev_inm⟩

private lemma cluster_infeasible_score_wlln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    (hInd : ∀ m : ℕ, Ch04.Assumption4_4 P (ng m) (Yg m) (Xg m))
    {β : Fin k → ℝ} {r s C_cl M_mom lam_lo lam_hi : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hC : 0 ≤ C_cl) (hM : 0 ≤ M_mom)
    (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi)
    (hcl_r : ∀ m : ℕ,
      ((∑ g : Fin (G m), (ng m g : ℝ) ^ r) ^ (2 / r)) /
        ((∑ g : Fin (G m), ng m g : ℕ) : ℝ) ≤ C_cl)
    (hcl_max : Tendsto
      (fun m : ℕ =>
        ((Finset.univ.sup fun g : Fin (G m) => ng m g ^ 2 : ℕ) : ℝ) /
          ((∑ g : Fin (G m), ng m g : ℕ) : ℝ))
      atTop (𝓝 0))
    (hmom : ∀ (m : ℕ) (g : Fin (G m)) (i : Fin (ng m g)),
      (∀ a : Fin k, MemLp (fun ω => Xg m g ω i a) (ENNReal.ofReal (2 * s)) P) ∧
      MemLp (fun ω => Yg m g ω i - (Xg m g ω *ᵥ β) i) (ENNReal.ofReal (2 * s)) P ∧
      (∫ ω, ‖WithLp.toLp 2 (Xg m g ω i)‖ ^ (2 * s) ∂P ≤ M_mom) ∧
      (∫ ω, |Yg m g ω i - (Xg m g ω *ᵥ β) i| ^ (2 * s) ∂P ≤ M_mom))
    (hUI_cond : r < s ∨
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (X₀ : Ω₀ → EuclideanSpace ℝ (Fin k)) (e₀ : Ω₀ → ℝ),
        MemLp X₀ (ENNReal.ofReal (2 * r)) P₀ ∧
        MemLp e₀ (ENNReal.ofReal (2 * r)) P₀ ∧
        ∀ (m : ℕ) (g : Fin (G m)) (i : Fin (ng m g)),
          IdentDistrib (fun ω => WithLp.toLp 2 (Xg m g ω i)) X₀ P P₀ ∧
          IdentDistrib (fun ω => Yg m g ω i - (Xg m g ω *ᵥ β) i) e₀ P P₀) :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
      Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
    let eg : ∀ m (g : Fin (G m)), Ω → Fin (ng m g) → ℝ :=
      fun m g ω i => Yg m g ω i - (Xg m g ω *ᵥ β) i
    let S_cl : ∀ m, Fin (G m) → Ω → EuclideanSpace ℝ (Fin k) := fun m g ω =>
      WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ eg m g ω)
    let W_S : ∀ m, Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ := fun m g ω =>
      Matrix.vecMulVec (S_cl m g ω).ofLp (S_cl m g ω).ofLp
    let Ω_tilde : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), W_S m g ω
    TendstoInMeasure P (fun (m : ℕ) ω => Ω_tilde m ω - Ω_pop m) atTop (fun _ => 0) ∧
    (∀ m g, Measurable (S_cl m g)) ∧
    (∀ m g, Integrable (fun ω => ‖S_cl m g ω‖ ^ 2) P) ∧
    (∀ m g ω, ‖W_S m g ω‖ = ‖S_cl m g ω‖ ^ 2) ∧
    (∀ m g a b, Integrable (fun ω => W_S m g ω a b) P) ∧
    (∀ m, (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P ≤ (k : ℝ) * lam_hi) := by
  intro n_tot Ω_pop hΩ_lu eg S_cl_out W_S_out Ω_tilde_out
  have hs2 : 2 ≤ s := hr.trans hrs
  have h2s_pos : 0 < 2 * s := by linarith
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 * r := by linarith
  let xvec : ∀ m (g : Fin (G m)) (_ : Fin (ng m g)), Ω → EuclideanSpace ℝ (Fin k) :=
    fun m g i ω => WithLp.toLp 2 (Xg m g ω i)
  obtain ⟨hxvec_meas, heg_m, hxvec_int2s, heg_Lp2s, hx_int_p, he_int_p⟩ :=
    cluster_moment_integrable hInd hr hrs hmom
  -- Step E: Infeasible cluster score covariance WLLN (Hansen-Lee Theorem 9 core):
  -- Let `S_cl m g ω : EuclideanSpace ℝ (Fin k)` be `WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ eg m g ω)`.
  -- Prove `n_tot⁻¹ • ∑_g vecMulVec (S_cl m g ω) (S_cl m g ω) - Ω_pop m →p 0`.
  let S_cl : ∀ m, Fin (G m) → Ω → EuclideanSpace ℝ (Fin k) := fun m g ω =>
    WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ eg m g ω)
  let z_obs : ∀ m (g : Fin (G m)), Fin (ng m g) → Ω → EuclideanSpace ℝ (Fin k) :=
    fun m g i ω => eg m g ω i • xvec m g i ω
  have hScl_eq : ∀ m g ω, S_cl m g ω = ∑ i : Fin (ng m g), z_obs m g i ω := by
    intro m g ω
    ext a
    simp [S_cl, z_obs, xvec, Matrix.mulVec, dotProduct, mul_comm]
  have hz_meas : ∀ m g i, Measurable (z_obs m g i) := fun m g i =>
    (heg_m m g i).smul (hxvec_meas m g i)
  have hz_amgm : ∀ {p : ℝ}, 0 ≤ p → ∀ m g i ω,
      ‖z_obs m g i ω‖ ^ p ≤ (|eg m g ω i| ^ (2 * p) + ‖xvec m g i ω‖ ^ (2 * p)) / 2 := by
    intro p hp m g i ω
    have hnorm : ‖z_obs m g i ω‖ = |eg m g ω i| * ‖xvec m g i ω‖ := by
      dsimp only [z_obs]; rw [norm_smul, Real.norm_eq_abs]
    rw [hnorm, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    have h1 : |eg m g ω i| ^ (2 * p) = (|eg m g ω i| ^ p) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
    have h2 : ‖xvec m g i ω‖ ^ (2 * p) = (‖xvec m g i ω‖ ^ p) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
    rw [h1, h2]
    nlinarith [sq_nonneg (|eg m g ω i| ^ p - ‖xvec m g i ω‖ ^ p)]
  have hz_int_r : ∀ m g i, Integrable (fun ω => ‖z_obs m g i ω‖ ^ r) P ∧
      ∫ ω, ‖z_obs m g i ω‖ ^ r ∂P ≤ 1 + M_mom := by
    intro m g i
    have h2r_le : 2 * r ≤ 2 * s := by linarith
    obtain ⟨he1, he2⟩ := he_int_p h2r_pos h2r_le m g i
    obtain ⟨hx1, hx2⟩ := hx_int_p h2r_pos h2r_le m g i
    have hdom := (he1.add hx1).div_const 2
    have hint : Integrable (fun ω => ‖z_obs m g i ω‖ ^ r) P :=
      hdom.mono' (((continuous_norm.rpow_const fun _ => Or.inr hr_pos.le).measurable.comp
        (hz_meas m g i)).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
          exact hz_amgm hr_pos.le m g i ω)
    have hm := integral_mono hint hdom (hz_amgm hr_pos.le m g i)
    dsimp only [Pi.add_apply] at hm
    rw [integral_div, integral_add he1 hx1] at hm
    exact ⟨hint, by linarith⟩
  -- Uniform `L^r` tail vanishing across all `(m, g, i)` under both moment conditions
  -- (`r < s`, or identical marginals).
  have hz_tail_unif : ∀ δ_t : ℝ, 0 < δ_t → ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ) (g : Fin (G m)) (i : Fin (ng m g)),
        ∫ ω in {ω | K < ‖z_obs m g i ω‖}, ‖z_obs m g i ω‖ ^ r ∂P ≤ δ_t := by
    intro δ_t hδ_t
    rcases hUI_cond with hrs_lt | ⟨Ω₀, mΩ₀, P₀, hP₀, X₀, e₀, hX₀_Lp, he₀_Lp, hident⟩
    · -- Branch 1: `r < s`
      have hsr_pos : 0 < s - r := sub_pos.mpr hrs_lt
      have hs_pos : 0 < s := by linarith
      -- Pick `K ≥ 1` such that `K ^ (-(s - r)) * M_mom ≤ δ_t`
      let K_cand : ℝ := max 1 (((M_mom + 1) / δ_t) ^ (1 / (s - r)))
      refine ⟨K_cand, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m g i => ?_⟩
      have hK1 : 1 ≤ K_cand := le_max_left _ _
      have hK_pos : 0 < K_cand := lt_of_lt_of_le zero_lt_one hK1
      have hzs_int : Integrable (fun ω => ‖z_obs m g i ω‖ ^ s) P ∧
          ∫ ω, ‖z_obs m g i ω‖ ^ s ∂P ≤ M_mom := by
        have he_2s : Integrable (fun ω => |eg m g ω i| ^ (2 * s)) P := by
          simpa only [Real.norm_eq_abs] using integrable_norm_rpow_of_memLp h2s_pos (heg_Lp2s m g i)
        have hx_2s : Integrable (fun ω => ‖xvec m g i ω‖ ^ (2 * s)) P :=
          hxvec_int2s m g i
        have hdom := (he_2s.add hx_2s).div_const 2
        have hint : Integrable (fun ω => ‖z_obs m g i ω‖ ^ s) P :=
          hdom.mono' (((continuous_norm.rpow_const fun _ => Or.inr hs_pos.le).measurable.comp
            (hz_meas m g i)).aestronglyMeasurable)
            (Eventually.of_forall fun ω => by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
              exact hz_amgm hs_pos.le m g i ω)
        have hm := integral_mono hint hdom (hz_amgm hs_pos.le m g i)
        dsimp only [Pi.add_apply] at hm
        rw [integral_div, integral_add he_2s hx_2s] at hm
        dsimp only [eg, xvec] at hm
        exact ⟨hint, by linarith [(hmom m g i).2.2.1, (hmom m g i).2.2.2]⟩
      have hEv : MeasurableSet {ω | K_cand < ‖z_obs m g i ω‖} :=
        measurableSet_lt measurable_const (continuous_norm.measurable.comp (hz_meas m g i))
      have hset_le : ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖z_obs m g i ω‖ ^ r ∂P ≤
          K_cand ^ (-(s - r)) * ∫ ω, ‖z_obs m g i ω‖ ^ s ∂P := by
        calc ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖z_obs m g i ω‖ ^ r ∂P
            ≤ ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖},
                K_cand ^ (-(s - r)) * ‖z_obs m g i ω‖ ^ s ∂P := by
              refine setIntegral_mono_on (hz_int_r m g i).1.integrableOn
                (hzs_int.1.const_mul _).integrableOn hEv fun ω hω => ?_
              simp only [Set.mem_ofPred_eq] at hω
              have hz_pos : 0 < ‖z_obs m g i ω‖ := lt_trans hK_pos hω
              have h1 : K_cand ^ (s - r) ≤ ‖z_obs m g i ω‖ ^ (s - r) :=
                Real.rpow_le_rpow hK_pos.le hω.le hsr_pos.le
              have h2 : K_cand ^ (-(s - r)) * K_cand ^ (s - r) = 1 := by
                rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero]
              have h3 : ‖z_obs m g i ω‖ ^ s = ‖z_obs m g i ω‖ ^ (s - r) * ‖z_obs m g i ω‖ ^ r := by
                rw [← Real.rpow_add hz_pos]; congr 1; ring
              rw [h3, ← mul_assoc]
              have h4 : 1 ≤ K_cand ^ (-(s - r)) * ‖z_obs m g i ω‖ ^ (s - r) := by
                rw [← h2]
                exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK_pos.le _)
              simpa using mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hz_pos.le r)
          _ = K_cand ^ (-(s - r)) * ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖z_obs m g i ω‖ ^ s ∂P :=
              integral_const_mul _ _
          _ ≤ K_cand ^ (-(s - r)) * ∫ ω, ‖z_obs m g i ω‖ ^ s ∂P := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK_pos.le _)
              exact setIntegral_le_integral hzs_int.1
                (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) s)
      have hK_pow : K_cand ^ (s - r) ≥ (M_mom + 1) / δ_t := by
        have hge : ((M_mom + 1) / δ_t) ^ (1 / (s - r)) ≤ K_cand := le_max_right _ _
        have hbase_nn : 0 ≤ (M_mom + 1) / δ_t := div_nonneg (by linarith) hδ_t.le
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hge hsr_pos.le
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hsr_pos.ne', Real.rpow_one] at h1
        exact h1
      have hK_inv : K_cand ^ (-(s - r)) ≤ δ_t / (M_mom + 1) := by
        rw [Real.rpow_neg hK_pos.le]
        have hpos_m : 0 < M_mom + 1 := by linarith
        have hpos_div : 0 < (M_mom + 1) / δ_t := div_pos hpos_m hδ_t
        have hinv := inv_anti₀ hpos_div hK_pow
        simpa [inv_div] using hinv
      calc ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖z_obs m g i ω‖ ^ r ∂P
          ≤ (δ_t / (M_mom + 1)) * M_mom :=
            hset_le.trans (mul_le_mul hK_inv hzs_int.2
              (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) s)
              (div_nonneg hδ_t.le (by linarith)))
        _ ≤ δ_t := by
            have h1 : M_mom / (M_mom + 1) ≤ 1 :=
              (div_le_one (by linarith)).mpr (by linarith)
            calc (δ_t / (M_mom + 1)) * M_mom = δ_t * (M_mom / (M_mom + 1)) := by ring
              _ ≤ δ_t * 1 := mul_le_mul_of_nonneg_left h1 hδ_t.le
              _ = δ_t := mul_one _
    · -- Branch 2: Identical marginals `X₀, e₀ ∈ L^{2r}(P₀)`.
      -- Replace `X₀, e₀` by measurable representatives `X₀', e₀'` so `tendsto_setIntegral_gt_zero` applies cleanly:
      let X₀' : Ω₀ → EuclideanSpace ℝ (Fin k) := hX₀_Lp.aestronglyMeasurable.mk X₀
      let e₀' : Ω₀ → ℝ := he₀_Lp.aestronglyMeasurable.mk e₀
      have hX₀'_ae : X₀ =ᵐ[P₀] X₀' := hX₀_Lp.aestronglyMeasurable.ae_eq_mk
      have he₀'_ae : e₀ =ᵐ[P₀] e₀' := he₀_Lp.aestronglyMeasurable.ae_eq_mk
      have hX₀'_m : Measurable X₀' := hX₀_Lp.aestronglyMeasurable.measurable_mk
      have he₀'_m : Measurable e₀' := he₀_Lp.aestronglyMeasurable.measurable_mk
      have hX₀'_int : Integrable (fun ω₀ => ‖X₀' ω₀‖ ^ (2 * r)) P₀ :=
        integrable_norm_rpow_of_memLp h2r_pos (hX₀_Lp.ae_eq hX₀'_ae)
      have he₀'_int : Integrable (fun ω₀ => |e₀' ω₀| ^ (2 * r)) P₀ := by
        simpa only [Real.norm_eq_abs] using
          integrable_norm_rpow_of_memLp h2r_pos (he₀_Lp.ae_eq he₀'_ae)
      have hlim_X₀ := tendsto_setIntegral_gt_zero
        ((continuous_norm.rpow_const fun _ => Or.inr h2r_pos.le).measurable.comp hX₀'_m)
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hX₀'_int
      have hlim_e₀ := tendsto_setIntegral_gt_zero
        ((continuous_abs.rpow_const fun _ => Or.inr h2r_pos.le).measurable.comp he₀'_m)
        (fun _ => Real.rpow_nonneg (abs_nonneg _) _) he₀'_int
      have hsum_lim : Tendsto (fun N_A : ℕ =>
          (∫ ω₀ in {ω₀ | (N_A : ℝ) < |e₀' ω₀| ^ (2 * r)}, |e₀' ω₀| ^ (2 * r) ∂P₀ +
            ∫ ω₀ in {ω₀ | (N_A : ℝ) < ‖X₀' ω₀‖ ^ (2 * r)}, ‖X₀' ω₀‖ ^ (2 * r) ∂P₀) / 2)
          atTop (𝓝 0) := by
        simpa using (hlim_e₀.add hlim_X₀).div_const 2
      obtain ⟨N₀_A, hN₀_A⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp hsum_lim) (δ_t / 2) (half_pos hδ_t))
      set N_A : ℕ := max N₀_A 1
      have hNA := hN₀_A N_A (le_max_left N₀_A 1)
      rw [Real.dist_eq, sub_zero] at hNA
      set A_cut : ℝ := (N_A : ℝ)
      have hA_pos : 0 < A_cut := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right N₀_A 1))
      have htail0_lt : (∫ ω₀ in {ω₀ | A_cut < |e₀' ω₀| ^ (2 * r)}, |e₀' ω₀| ^ (2 * r) ∂P₀ +
          ∫ ω₀ in {ω₀ | A_cut < ‖X₀' ω₀‖ ^ (2 * r)}, ‖X₀' ω₀‖ ^ (2 * r) ∂P₀) / 2 < δ_t / 2 :=
        (abs_lt.mp hNA).2
      -- Now choose `K > 0` such that `A_cut * ((1 + M_mom) / K ^ r) ≤ δ_t / 2`.
      let K_cand : ℝ := max 1 ((2 * A_cut * (1 + M_mom) / δ_t) ^ (1 / r))
      refine ⟨K_cand, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m g i => ?_⟩
      have hK_pos : 0 < K_cand := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hEv : MeasurableSet {ω | K_cand < ‖z_obs m g i ω‖} :=
        measurableSet_lt measurable_const (continuous_norm.measurable.comp (hz_meas m g i))
      -- Bound `P.real {K_cand < ‖z_obs m g i‖} ≤ (1 + M_mom) / K_cand ^ r`
      have hprob_le : P.real {ω | K_cand < ‖z_obs m g i ω‖} ≤ (1 + M_mom) / K_cand ^ r := by
        have hKr_pos : 0 < K_cand ^ r := Real.rpow_pos_of_pos hK_pos r
        rw [le_div_iff₀' hKr_pos]
        calc K_cand ^ r * P.real {ω | K_cand < ‖z_obs m g i ω‖}
            = ∫ _ω in {ω | K_cand < ‖z_obs m g i ω‖}, K_cand ^ r ∂P := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖z_obs m g i ω‖ ^ r ∂P :=
              setIntegral_mono_on integrableOn_const (hz_int_r m g i).1.integrableOn hEv
                fun ω hω => Real.rpow_le_rpow hK_pos.le (le_of_lt hω) hr_pos.le
          _ ≤ ∫ ω, ‖z_obs m g i ω‖ ^ r ∂P :=
              setIntegral_le_integral (hz_int_r m g i).1
                (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) r)
          _ ≤ 1 + M_mom := (hz_int_r m g i).2
      -- Transfer tail integrals of `|eg|^{2r}` and `‖xvec‖^{2r}` via `IdentDistrib`.
      have hid_X : IdentDistrib (xvec m g i) X₀' P P₀ :=
        (hident m g i).1.trans (IdentDistrib.of_ae_eq hX₀_Lp.aestronglyMeasurable.aemeasurable hX₀'_ae)
      have hid_e : IdentDistrib (fun ω => eg m g ω i) e₀' P P₀ :=
        (hident m g i).2.trans (IdentDistrib.of_ae_eq he₀_Lp.aestronglyMeasurable.aemeasurable he₀'_ae)
      let φ_e : ℝ → ℝ := fun u => Set.indicator {t : ℝ | A_cut < |t| ^ (2 * r)} (fun t => |t| ^ (2 * r)) u
      let φ_X : EuclideanSpace ℝ (Fin k) → ℝ :=
        fun u => Set.indicator {v : EuclideanSpace ℝ (Fin k) | A_cut < ‖v‖ ^ (2 * r)}
          (fun v => ‖v‖ ^ (2 * r)) u
      have hφe_m : Measurable φ_e :=
        ((continuous_abs.rpow_const fun _ => Or.inr h2r_pos.le).measurable).indicator
          (measurableSet_lt measurable_const (continuous_abs.rpow_const fun _ => Or.inr h2r_pos.le).measurable)
      have hφX_m : Measurable φ_X :=
        ((continuous_norm.rpow_const fun _ => Or.inr h2r_pos.le).measurable).indicator
          (measurableSet_lt measurable_const (continuous_norm.rpow_const fun _ => Or.inr h2r_pos.le).measurable)
      have hEv_eg : MeasurableSet {ω | A_cut < |eg m g ω i| ^ (2 * r)} :=
        measurableSet_lt measurable_const ((heg_m m g i).abs.pow_const (2 * r))
      have hEv_e0 : MeasurableSet {ω₀ | A_cut < |e₀' ω₀| ^ (2 * r)} :=
        measurableSet_lt measurable_const (he₀'_m.abs.pow_const (2 * r))
      have hEv_Xg : MeasurableSet {ω | A_cut < ‖xvec m g i ω‖ ^ (2 * r)} :=
        measurableSet_lt measurable_const ((hxvec_meas m g i).norm.pow_const (2 * r))
      have hEv_X0 : MeasurableSet {ω₀ | A_cut < ‖X₀' ω₀‖ ^ (2 * r)} :=
        measurableSet_lt measurable_const (hX₀'_m.norm.pow_const (2 * r))
      have he_eq : ∫ ω in {ω | A_cut < |eg m g ω i| ^ (2 * r)}, |eg m g ω i| ^ (2 * r) ∂P =
          ∫ ω₀ in {ω₀ | A_cut < |e₀' ω₀| ^ (2 * r)}, |e₀' ω₀| ^ (2 * r) ∂P₀ := by
        rw [← integral_indicator hEv_eg, ← integral_indicator hEv_e0]
        exact (hid_e.comp hφe_m).integral_eq
      have hX_eq : ∫ ω in {ω | A_cut < ‖xvec m g i ω‖ ^ (2 * r)}, ‖xvec m g i ω‖ ^ (2 * r) ∂P =
          ∫ ω₀ in {ω₀ | A_cut < ‖X₀' ω₀‖ ^ (2 * r)}, ‖X₀' ω₀‖ ^ (2 * r) ∂P₀ := by
        rw [← integral_indicator hEv_Xg, ← integral_indicator hEv_X0]
        exact (hid_X.comp hφX_m).integral_eq
      -- Pointwise split `u * 1_Ev ≤ A_cut * 1_Ev + u * 1_{A_cut < u}`
      have he2r_int := (he_int_p h2r_pos (by linarith) m g i).1
      have hx2r_int := (hx_int_p h2r_pos (by linarith) m g i).1
      have hsplit_e : ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, |eg m g ω i| ^ (2 * r) ∂P ≤
          A_cut * P.real {ω | K_cand < ‖z_obs m g i ω‖} +
            ∫ ω₀ in {ω₀ | A_cut < |e₀' ω₀| ^ (2 * r)}, |e₀' ω₀| ^ (2 * r) ∂P₀ := by
        rw [← he_eq, ← integral_indicator hEv, ← integral_indicator hEv_eg]
        have h1 : A_cut * P.real {ω | K_cand < ‖z_obs m g i ω‖} =
            ∫ ω, Set.indicator {ω' | K_cand < ‖z_obs m g i ω'‖} (fun _ => A_cut) ω ∂P := by
          rw [integral_indicator hEv, setIntegral_const, smul_eq_mul, mul_comm]
        rw [h1, ← integral_add ((integrable_const A_cut).indicator hEv) (he2r_int.indicator hEv_eg)]
        refine integral_mono (he2r_int.indicator hEv)
          (((integrable_const A_cut).indicator hEv).add (he2r_int.indicator hEv_eg))
          fun ω => ?_
        dsimp only [Pi.add_apply]
        by_cases hω : ω ∈ {ω' | K_cand < ‖z_obs m g i ω'‖}
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          by_cases hA : ω ∈ {ω' | A_cut < |eg m g ω' i| ^ (2 * r)}
          · rw [Set.indicator_of_mem hA]; linarith [hA_pos]
          · rw [Set.indicator_of_notMem hA, add_zero]
            exact not_lt.mp hA
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_add]
          by_cases hA : ω ∈ {ω' | A_cut < |eg m g ω' i| ^ (2 * r)}
          · rw [Set.indicator_of_mem hA]; exact Real.rpow_nonneg (abs_nonneg _) (2 * r)
          · rw [Set.indicator_of_notMem hA]
      have hsplit_X : ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖xvec m g i ω‖ ^ (2 * r) ∂P ≤
          A_cut * P.real {ω | K_cand < ‖z_obs m g i ω‖} +
            ∫ ω₀ in {ω₀ | A_cut < ‖X₀' ω₀‖ ^ (2 * r)}, ‖X₀' ω₀‖ ^ (2 * r) ∂P₀ := by
        rw [← hX_eq, ← integral_indicator hEv, ← integral_indicator hEv_Xg]
        have h1 : A_cut * P.real {ω | K_cand < ‖z_obs m g i ω‖} =
            ∫ ω, Set.indicator {ω' | K_cand < ‖z_obs m g i ω'‖} (fun _ => A_cut) ω ∂P := by
          rw [integral_indicator hEv, setIntegral_const, smul_eq_mul, mul_comm]
        rw [h1, ← integral_add ((integrable_const A_cut).indicator hEv) (hx2r_int.indicator hEv_Xg)]
        refine integral_mono (hx2r_int.indicator hEv)
          (((integrable_const A_cut).indicator hEv).add (hx2r_int.indicator hEv_Xg))
          fun ω => ?_
        dsimp only [Pi.add_apply]
        by_cases hω : ω ∈ {ω' | K_cand < ‖z_obs m g i ω'‖}
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          by_cases hA : ω ∈ {ω' | A_cut < ‖xvec m g i ω'‖ ^ (2 * r)}
          · rw [Set.indicator_of_mem hA]; linarith [hA_pos]
          · rw [Set.indicator_of_notMem hA, add_zero]
            exact not_lt.mp hA
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_add]
          by_cases hA : ω ∈ {ω' | A_cut < ‖xvec m g i ω'‖ ^ (2 * r)}
          · rw [Set.indicator_of_mem hA]; exact Real.rpow_nonneg (norm_nonneg _) (2 * r)
          · rw [Set.indicator_of_notMem hA]
      have hAK_le : A_cut * P.real {ω | K_cand < ‖z_obs m g i ω‖} ≤ δ_t / 2 := by
        have hK_ge : (2 * A_cut * (1 + M_mom) / δ_t) ^ (1 / r) ≤ K_cand := le_max_right _ _
        have hbase_pos : 0 < 2 * A_cut * (1 + M_mom) / δ_t :=
          div_pos (mul_pos (mul_pos zero_lt_two hA_pos) (by linarith)) hδ_t
        have hKr_ge : 2 * A_cut * (1 + M_mom) / δ_t ≤ K_cand ^ r := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hK_ge hr_pos.le
          rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at h1
          exact h1
        have hKr_pos : 0 < K_cand ^ r := Real.rpow_pos_of_pos hK_pos r
        calc A_cut * P.real {ω | K_cand < ‖z_obs m g i ω‖}
            ≤ A_cut * ((1 + M_mom) / K_cand ^ r) :=
              mul_le_mul_of_nonneg_left hprob_le hA_pos.le
          _ ≤ A_cut * ((1 + M_mom) / (2 * A_cut * (1 + M_mom) / δ_t)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by linarith) hbase_pos hKr_ge) hA_pos.le
          _ = δ_t / 2 := by
              have hm1_ne : 1 + M_mom ≠ 0 := by linarith
              field_simp [hA_pos.ne', hm1_ne, hδ_t.ne']
      have ham_set : ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖z_obs m g i ω‖ ^ r ∂P ≤
          (∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, |eg m g ω i| ^ (2 * r) ∂P +
            ∫ ω in {ω | K_cand < ‖z_obs m g i ω‖}, ‖xvec m g i ω‖ ^ (2 * r) ∂P) / 2 := by
        have hm := setIntegral_mono_on (hz_int_r m g i).1.integrableOn
          (((he2r_int.add hx2r_int).div_const 2).integrableOn) hEv
          fun ω _ => hz_amgm hr_pos.le m g i ω
        dsimp only [Pi.add_apply] at hm
        rwa [integral_div, integral_add he2r_int.integrableOn hx2r_int.integrableOn] at hm
      linarith
  -- Cluster score outer-product WLLN:
  -- `Ω_tilde m ω := (n_tot m : ℝ)⁻¹ • ∑_g vecMulVec (S_cl m g ω) (S_cl m g ω)`
  -- satisfies `Ω_tilde m ω - Ω_pop m →p 0`.
  let W_S : ∀ m, Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ := fun m g ω =>
    Matrix.vecMulVec (S_cl m g ω).ofLp (S_cl m g ω).ofLp
  let Ω_tilde : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
    (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), W_S m g ω
  have hScl_meas : ∀ m g, Measurable (S_cl m g) := fun m g => by
    rw [funext (hScl_eq m g)]
    exact Finset.measurable_sum Finset.univ fun i _ => hz_meas m g i
  have hScl_r : ∀ m g, Integrable (fun ω => ‖S_cl m g ω‖ ^ r) P ∧
      ∫ ω, ‖S_cl m g ω‖ ^ r ∂P ≤ (ng m g : ℝ) ^ r * (1 + M_mom) := by
    intro m g
    have hj := integral_norm_sum_rpow_le (by linarith : 1 ≤ r) (by linarith)
      (fun i => (hz_meas m g i).aestronglyMeasurable)
      (fun i => (hz_int_r m g i).1) (fun i => (hz_int_r m g i).2)
    simp_rw [← hScl_eq m g] at hj
    exact hj
  have hScl_sq_int : ∀ m g, Integrable (fun ω => ‖S_cl m g ω‖ ^ 2) P := fun m g => by
    have hdom := (integrable_const (1 : ℝ)).add (hScl_r m g).1
    refine hdom.mono' ((continuous_norm.pow 2).measurable.comp (hScl_meas m g)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two]
    exact rpow_le_one_add_rpow (norm_nonneg _) (by norm_num) hr
  have hWS_frob : ∀ m g ω, ‖W_S m g ω‖ = ‖S_cl m g ω‖ ^ 2 := fun m g ω => by
    dsimp only [W_S]
    rw [frobenius_norm_vecMulVec_cl, sq]
  have hWS_int : ∀ m g a b, Integrable (fun ω => W_S m g ω a b) P := fun m g a b => by
    have hm : Measurable (fun ω => W_S m g ω a b) :=
      (((measurable_pi_apply a).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp
        (hScl_meas m g))).mul
        ((measurable_pi_apply b).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp
          (hScl_meas m g))))
    refine (hScl_sq_int m g).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [W_S]
    simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, abs_mul]
    rw [PiLp.norm_sq_eq_of_L2]
    have ha : ((S_cl m g ω).ofLp a) ^ 2 ≤ ∑ c : Fin k, ‖(S_cl m g ω).ofLp c‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (f := fun c : Fin k => ‖(S_cl m g ω).ofLp c‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hb : ((S_cl m g ω).ofLp b) ^ 2 ≤ ∑ c : Fin k, ‖(S_cl m g ω).ofLp c‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (f := fun c : Fin k => ‖(S_cl m g ω).ofLp c‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    nlinarith [sq_nonneg (|(S_cl m g ω).ofLp a| - |(S_cl m g ω).ofLp b|),
      sq_abs ((S_cl m g ω).ofLp a), sq_abs ((S_cl m g ω).ofLp b)]
  -- Sum of `∫ ‖S_cl m g ω‖^2 = n_tot m * (Ω_pop m).trace ≤ n_tot m * (k * lam_hi)`.
  have hsum_ES2_le : ∀ m, (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P ≤
      (k : ℝ) * lam_hi := by
    intro m
    have htr_eq : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P =
        (Ω_pop m).trace := by
      dsimp only [Ω_pop]
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      have h1 : ∀ ω, ‖S_cl m g ω‖ ^ 2 =
          ∑ a : Fin k, (((Xg m g ω)ᵀ *ᵥ eg m g ω) a) * (((Xg m g ω)ᵀ *ᵥ eg m g ω) a) := by
        intro ω
        rw [PiLp.norm_sq_eq_of_L2]
        simp [S_cl, Real.norm_eq_abs, sq]
      simp_rw [h1]
      exact integral_finsetSum Finset.univ fun a _ => hWS_int m g a a
    rw [htr_eq]
    have hdiag_le : ∀ a : Fin k, Ω_pop m a a ≤ lam_hi :=
      fun a => diag_le_of_le_smul_one (hΩ_lu m).2 a
    calc (Ω_pop m).trace = ∑ a : Fin k, Ω_pop m a a := rfl
      _ ≤ ∑ _a : Fin k, lam_hi := Finset.sum_le_sum fun a _ => hdiag_le a
      _ = (k : ℝ) * lam_hi := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Cluster Lindeberg Lemma: for every `η > 0`,
  -- `(n_tot m : ℝ)⁻¹ * ∑_g ∫_{‖S_cl m g‖ > η √(n_tot m)} ‖S_cl m g‖^2 → 0` as `m → ∞`.
  have hcluster_lindeberg : ∀ η : ℝ, 0 < η →
      Tendsto (fun m : ℕ =>
        (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
          ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P)
        atTop (𝓝 0) := by
    intro η hη
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Choose `δ_t > 0` small enough that `4 * (η / 2) ^ (-(r - 2)) * (C_cl + 1) ^ (r / 2) * δ_t < ε`.
    let C_fac : ℝ := 4 * (η / 2) ^ (-(r - 2)) * (C_cl + 1) ^ (r / 2)
    have hCfac_pos : 0 < C_fac := by
      dsimp only [C_fac]
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (half_pos hη) _))
        (Real.rpow_pos_of_pos (by linarith) _)
    obtain ⟨K, hK_pos, hK_tail⟩ := hz_tail_unif (ε / (2 * C_fac))
      (div_pos hε (mul_pos zero_lt_two hCfac_pos))
    -- Use `hcl_max` so eventually `K ^ 2 * max_g (ng^2 / n_tot) < (η / 2) ^ 2`.
    have hthresh_pos : 0 < (η / 2) ^ 2 / K ^ 2 :=
      div_pos (sq_pos_of_pos (half_pos hη)) (sq_pos_of_pos hK_pos)
    filter_upwards [(Metric.tendsto_nhds.mp hcl_max) ((η / 2) ^ 2 / K ^ 2) hthresh_pos] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hm
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    have hnn_lhs : 0 ≤ (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
        ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P :=
      mul_nonneg (inv_nonneg.mpr hn0.le)
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_lhs]
    -- Split `z_obs m g i = z_lo + z_hi` at level `K`.
    have hg_bound : ∀ g : Fin (G m),
        ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P ≤
          4 * ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
            ((ng m g : ℝ) ^ r * (ε / (2 * C_fac))) := by
      intro g
      let z_lo : Fin (ng m g) → Ω → EuclideanSpace ℝ (Fin k) :=
        fun i ω => Set.indicator {ω' | ‖z_obs m g i ω'‖ ≤ K} (z_obs m g i) ω
      let z_hi : Fin (ng m g) → Ω → EuclideanSpace ℝ (Fin k) :=
        fun i ω => Set.indicator {ω' | K < ‖z_obs m g i ω'‖} (z_obs m g i) ω
      let S_lo : Ω → EuclideanSpace ℝ (Fin k) := fun ω => ∑ i : Fin (ng m g), z_lo i ω
      let S_hi : Ω → EuclideanSpace ℝ (Fin k) := fun ω => ∑ i : Fin (ng m g), z_hi i ω
      have hS_split : ∀ ω, S_cl m g ω = S_lo ω + S_hi ω := fun ω => by
        rw [hScl_eq m g ω, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [z_lo, z_hi]
        by_cases hle : ω ∈ {ω' | ‖z_obs m g i ω'‖ ≤ K}
        · have hnot : ω ∉ {ω' | K < ‖z_obs m g i ω'‖} :=
            show ¬ K < ‖z_obs m g i ω‖ from not_lt.mpr hle
          rw [Set.indicator_of_mem hle, Set.indicator_of_notMem hnot, add_zero]
        · have hgt : ω ∈ {ω' | K < ‖z_obs m g i ω'‖} :=
            show K < ‖z_obs m g i ω‖ from not_le.mp hle
          rw [Set.indicator_of_notMem hle, Set.indicator_of_mem hgt, zero_add]
      -- Deterministic bound `‖S_lo ω‖ ≤ K * ng ≤ (η / 2) * √(n_tot m)`.
      have hKng_le : K * (ng m g : ℝ) ≤ (η / 2) * Real.sqrt (n_tot m : ℝ) := by
        have hng2_le : (ng m g : ℝ) ^ 2 ≤
            (Finset.univ.sup fun h : Fin (G m) => ng m h ^ 2 : ℕ) := by
          exact_mod_cast Finset.le_sup (f := fun h : Fin (G m) => ng m h ^ 2) (Finset.mem_univ g)
        have h1 : (K * (ng m g : ℝ)) ^ 2 ≤ ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hn0.le]
          have h2 : (ng m g : ℝ) ^ 2 / (n_tot m : ℝ) ≤ (η / 2) ^ 2 / K ^ 2 :=
            (div_le_div_of_nonneg_right hng2_le hn0.le).trans hm.le
          rw [div_le_div_iff₀ hn0 (sq_pos_of_pos hK_pos)] at h2
          linarith
        have hrhs_nn : 0 ≤ (η / 2) * Real.sqrt (n_tot m : ℝ) :=
          mul_nonneg (half_pos hη).le (Real.sqrt_nonneg _)
        nlinarith [mul_nonneg hK_pos.le (Nat.cast_nonneg (ng m g))]
      have hSlo_le : ∀ ω, ‖S_lo ω‖ ≤ (η / 2) * Real.sqrt (n_tot m : ℝ) := fun ω => by
        calc ‖S_lo ω‖ ≤ ∑ i : Fin (ng m g), ‖z_lo i ω‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin (ng m g), K := by
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [z_lo]
              by_cases hle : ω ∈ {ω' | ‖z_obs m g i ω'‖ ≤ K}
              · rw [Set.indicator_of_mem hle]; exact hle
              · rw [Set.indicator_of_notMem hle, norm_zero]; exact hK_pos.le
          _ = K * (ng m g : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          _ ≤ (η / 2) * Real.sqrt (n_tot m : ℝ) := hKng_le
      -- Integrate `‖S_hi ω‖ ^ r` via `integral_norm_sum_rpow_le`.
      have hzhi_meas : ∀ i, AEStronglyMeasurable (z_hi i) P := fun i =>
        (hz_meas m g i).aestronglyMeasurable.indicator
          (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hz_meas m g i)))
      have hzhi_int : ∀ i, Integrable (fun ω => ‖z_hi i ω‖ ^ r) P ∧
          ∫ ω, ‖z_hi i ω‖ ^ r ∂P ≤ ε / (2 * C_fac) := by
        intro i
        have hEv_i : MeasurableSet {ω' | K < ‖z_obs m g i ω'‖} :=
          measurableSet_lt measurable_const (continuous_norm.measurable.comp (hz_meas m g i))
        have hpt : ∀ ω, ‖z_hi i ω‖ ^ r =
            Set.indicator {ω' | K < ‖z_obs m g i ω'‖} (fun ω' => ‖z_obs m g i ω'‖ ^ r) ω := by
          intro ω
          dsimp only [z_hi]
          by_cases hgt : ω ∈ {ω' | K < ‖z_obs m g i ω'‖}
          · rw [Set.indicator_of_mem hgt, Set.indicator_of_mem hgt]
          · rw [Set.indicator_of_notMem hgt, Set.indicator_of_notMem hgt, norm_zero,
              Real.zero_rpow hr_pos.ne']
        simp_rw [hpt]
        refine ⟨(hz_int_r m g i).1.indicator hEv_i, ?_⟩
        rw [integral_indicator hEv_i]
        exact hK_tail m g i
      obtain ⟨hShi_r_int, hShi_r_le⟩ := integral_norm_sum_rpow_le (by linarith : 1 ≤ r)
        (div_nonneg hε.le (mul_nonneg zero_le_two hCfac_pos.le))
        hzhi_meas (fun i => (hzhi_int i).1) (fun i => (hzhi_int i).2)
      -- Pointwise domination on `{η √n < ‖S_cl‖}`:
      have hEv_S : MeasurableSet {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖} :=
        measurableSet_lt measurable_const (continuous_norm.measurable.comp (hScl_meas m g))
      have htau_pos : 0 < (η / 2) * Real.sqrt (n_tot m : ℝ) :=
        mul_pos (half_pos hη) (Real.sqrt_pos.mpr hn0)
      calc ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P
          ≤ ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖},
              4 * ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) * ‖S_hi ω‖ ^ r ∂P := by
            refine setIntegral_mono_on (hScl_sq_int m g).integrableOn
              (hShi_r_int.const_mul _).integrableOn hEv_S fun ω hω => ?_
            simp only [Set.mem_ofPred_eq] at hω
            have htri : ‖S_cl m g ω‖ ≤ ‖S_lo ω‖ + ‖S_hi ω‖ := by
              rw [hS_split ω]; exact norm_add_le _ _
            have hShi_gt : (η / 2) * Real.sqrt (n_tot m : ℝ) < ‖S_hi ω‖ := by
              linarith [hSlo_le ω]
            have hShi_pos : 0 < ‖S_hi ω‖ := lt_trans htau_pos hShi_gt
            have hScl_le_2Shi : ‖S_cl m g ω‖ ≤ 2 * ‖S_hi ω‖ := by linarith [hSlo_le ω]
            have hsq_le : ‖S_cl m g ω‖ ^ 2 ≤ 4 * ‖S_hi ω‖ ^ 2 := by
              have h1 := pow_le_pow_left₀ (norm_nonneg _) hScl_le_2Shi 2
              linarith [mul_pow (2 : ℝ) ‖S_hi ω‖ 2]
            have hr2_nn : 0 ≤ r - 2 := sub_nonneg.mpr hr
            have hpow_ge : ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (r - 2) ≤ ‖S_hi ω‖ ^ (r - 2) :=
              Real.rpow_le_rpow htau_pos.le hShi_gt.le hr2_nn
            have hmul1 : 1 ≤ ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
                ‖S_hi ω‖ ^ (r - 2) := by
              have hinv : ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
                  ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (r - 2) = 1 := by
                rw [← Real.rpow_add htau_pos, neg_add_cancel, Real.rpow_zero]
              rw [← hinv]
              exact mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg htau_pos.le _)
            have hr_split : ‖S_hi ω‖ ^ r = ‖S_hi ω‖ ^ (r - 2) * ‖S_hi ω‖ ^ 2 := by
              rw [← Real.rpow_two, ← Real.rpow_add hShi_pos]; congr 1; ring
            rw [hr_split]
            calc ‖S_cl m g ω‖ ^ 2 ≤ 4 * ‖S_hi ω‖ ^ 2 := hsq_le
              _ ≤ 4 * (((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
                    ‖S_hi ω‖ ^ (r - 2)) * ‖S_hi ω‖ ^ 2 := by
                  have h4 := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg ‖S_hi ω‖)
                  linarith
              _ = 4 * ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
                    (‖S_hi ω‖ ^ (r - 2) * ‖S_hi ω‖ ^ 2) := by ring
        _ = 4 * ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
              ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_hi ω‖ ^ r ∂P :=
            integral_const_mul _ _
        _ ≤ 4 * ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
              ((ng m g : ℝ) ^ r * (ε / (2 * C_fac))) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (by norm_num) (Real.rpow_nonneg htau_pos.le _))
            exact (setIntegral_le_integral hShi_r_int
              (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) r)).trans hShi_r_le
    -- Sum over `g : Fin (G m)` and use `(∑_g ng^r) / n_tot^(r/2) ≤ (C_cl + 1)^(r/2)`.
    have hsum_ngr_le : (n_tot m : ℝ)⁻¹ *
        ((Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) * ∑ g : Fin (G m), (ng m g : ℝ) ^ r) ≤
        (C_cl + 1) ^ (r / 2) := by
      have hsqrt_pow : (Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) =
          (n_tot m : ℝ) ^ (-(r - 2) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
        congr 1; ring
      have hn_comb : (n_tot m : ℝ)⁻¹ * (Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) =
          ((n_tot m : ℝ) ^ (r / 2))⁻¹ := by
        rw [hsqrt_pow, ← Real.rpow_neg_one (n_tot m : ℝ), ← Real.rpow_add hn0,
          ← Real.rpow_neg hn0.le]
        congr 1; ring
      rw [← mul_assoc, hn_comb]
      have h1 : ((∑ g : Fin (G m), (ng m g : ℝ) ^ r) ^ (2 / r)) / (n_tot m : ℝ) ≤ C_cl + 1 :=
        (hcl_r m).trans (by linarith)
      have h2 := Real.rpow_le_rpow
        (div_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _) hn0.le)
        h1 (div_nonneg hr_pos.le zero_le_two)
      have hexp_one : (2 / r) * (r / 2) = 1 := by field_simp [hr_pos.ne']
      rw [Real.div_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _) hn0.le,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _),
        hexp_one, Real.rpow_one, div_eq_inv_mul] at h2
      exact h2
    have htau_split : ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) =
        (η / 2) ^ (-(r - 2)) * (Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) :=
      Real.mul_rpow (half_pos hη).le (Real.sqrt_nonneg _)
    have htotal_le : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
        ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P ≤ ε / 2 := by
      calc (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
            ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P
          ≤ (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
              4 * ((η / 2) * Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
                ((ng m g : ℝ) ^ r * (ε / (2 * C_fac))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hg_bound g)
              (inv_nonneg.mpr hn0.le)
        _ = (4 * (η / 2) ^ (-(r - 2)) * (ε / (2 * C_fac))) *
              ((n_tot m : ℝ)⁻¹ * ((Real.sqrt (n_tot m : ℝ)) ^ (-(r - 2)) *
                ∑ g : Fin (G m), (ng m g : ℝ) ^ r)) := by
            simp_rw [htau_split]
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            ring
        _ ≤ (4 * (η / 2) ^ (-(r - 2)) * (ε / (2 * C_fac))) * (C_cl + 1) ^ (r / 2) :=
            mul_le_mul_of_nonneg_left hsum_ngr_le
              (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (half_pos hη).le _))
                (div_nonneg hε.le (mul_nonneg zero_le_two hCfac_pos.le)))
        _ = ε / 2 := by
            have hprod_C : (4 * (η / 2) ^ (-(r - 2)) * (ε / (2 * C_fac))) * (C_cl + 1) ^ (r / 2) =
                C_fac * (ε / (2 * C_fac)) := by
              dsimp only [C_fac]; ring
            rw [hprod_C]
            field_simp [hCfac_pos.ne']
    linarith
  -- Deduce `Ω_tilde m ω - Ω_pop m →p 0` by truncating `W_S m g` at `‖S_cl m g‖ ≤ η √(n_tot m)`.
  have hΩtilde_diff_inm : TendstoInMeasure P (fun (m : ℕ) ω => Ω_tilde m ω - Ω_pop m)
      atTop (fun _ => 0) := by
    have hint_diff : ∀ m, Integrable (fun ω => ‖Ω_tilde m ω - Ω_pop m‖) P := fun m => by
      have hdom : Integrable (fun ω => (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2 +
          ‖Ω_pop m‖) P :=
        ((integrable_finsetSum Finset.univ fun g _ => hScl_sq_int m g).const_mul _).add
          (integrable_const _)
      have hm : Measurable (fun ω => ‖Ω_tilde m ω - Ω_pop m‖) := by
        refine measurable_matrix_frob_norm fun a b => ?_
        have hfn : (fun ω => (Ω_tilde m ω - Ω_pop m) a b) =
            fun ω => (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), W_S m g ω a b - Ω_pop m a b := by
          ext ω; simp [Ω_tilde, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
        rw [hfn]
        exact ((Finset.measurable_sum Finset.univ fun g _ =>
          (((measurable_pi_apply a).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp
            (hScl_meas m g))).mul
            ((measurable_pi_apply b).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp
              (hScl_meas m g))))).const_mul _).sub measurable_const
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 : ‖Ω_tilde m ω - Ω_pop m‖ ≤ ‖Ω_tilde m ω‖ + ‖Ω_pop m‖ := norm_sub_le _ _
      have h2 : ‖Ω_tilde m ω‖ ≤ (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2 := by
        dsimp only [Ω_tilde]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => (hWS_frob m g ω).le)
      linarith
    refine tendstoInMeasure_zero_of_l1_tendsto_zero hint_diff ?_
    rw [Metric.tendsto_nhds]
    intro δ hδ
    -- Choose `η > 0` so `δ / 4 + (η^2 * (k * lam_hi + 1)) / δ < δ / 2`.
    let η : ℝ := Real.sqrt ((δ ^ 2 / 8) / ((k : ℝ) * lam_hi + 1))
    have hdenom_pos : 0 < (k : ℝ) * lam_hi + 1 := by
      have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
      linarith
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos (div_pos (sq_pos_of_pos hδ) (by norm_num)) hdenom_pos)
    have hη_sq : η ^ 2 = (δ ^ 2 / 8) / ((k : ℝ) * lam_hi + 1) :=
      Real.sq_sqrt (div_nonneg (div_nonneg (sq_nonneg δ) (by norm_num)) hdenom_pos.le)
    filter_upwards [(Metric.tendsto_nhds.mp (hcluster_lindeberg η hη_pos)) (δ / 8)
      (div_pos hδ (by norm_num))] with m hm
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hn0.le)
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))] at hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    -- Decompose `W_S m g = W_le g + W_gt g` at `{‖S_cl m g‖ ≤ η √(n_tot m)}`.
    let W_le : Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ := fun g ω =>
      Set.indicator {ω' | ‖S_cl m g ω'‖ ≤ η * Real.sqrt (n_tot m : ℝ)} (W_S m g) ω
    let W_gt : Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ := fun g ω =>
      Set.indicator {ω' | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω'‖} (W_S m g) ω
    have hW_ind_le : iIndepFun W_le P := by
      refine (hInd m).indep_clusters.comp
        (fun g (p : (Fin (ng m g) → ℝ) × (Fin (ng m g) → Fin k → ℝ)) =>
          let s_v := WithLp.toLp 2 ((Matrix.of p.2)ᵀ *ᵥ fun i => p.1 i - (Matrix.of p.2 *ᵥ β) i)
          if ‖s_v‖ ≤ η * Real.sqrt (n_tot m : ℝ) then Matrix.vecMulVec s_v.ofLp s_v.ofLp else 0)
        (fun g => ?_)
      have hs_m : Measurable (fun p : (Fin (ng m g) → ℝ) × (Fin (ng m g) → Fin k → ℝ) =>
          WithLp.toLp 2 ((Matrix.of p.2)ᵀ *ᵥ fun i => p.1 i - (Matrix.of p.2 *ᵥ β) i)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp ?_
        refine Measurable.of_eval fun a => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
        fun_prop
      have hmat_m : Measurable (fun p : (Fin (ng m g) → ℝ) × (Fin (ng m g) → Fin k → ℝ) =>
          Matrix.vecMulVec (WithLp.toLp 2 ((Matrix.of p.2)ᵀ *ᵥ fun i => p.1 i - (Matrix.of p.2 *ᵥ β) i)).ofLp
            (WithLp.toLp 2 ((Matrix.of p.2)ᵀ *ᵥ fun i => p.1 i - (Matrix.of p.2 *ᵥ β) i)).ofLp) := by
        refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
        exact (((measurable_pi_apply a).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp hs_m)).mul
          ((measurable_pi_apply b).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp hs_m)))
      exact Measurable.ite (measurableSet_le (continuous_norm.measurable.comp hs_m) measurable_const)
        hmat_m measurable_const
    have hWle_frob_le : ∀ g ω, ‖W_le g ω‖ ≤ η ^ 2 * (n_tot m : ℝ) := fun g ω => by
      dsimp only [W_le]
      by_cases hle : ω ∈ {ω' | ‖S_cl m g ω'‖ ≤ η * Real.sqrt (n_tot m : ℝ)}
      · rw [Set.indicator_of_mem hle, hWS_frob]
        calc ‖S_cl m g ω‖ ^ 2 ≤ (η * Real.sqrt (n_tot m : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = η ^ 2 * (n_tot m : ℝ) := by rw [mul_pow, Real.sq_sqrt hn0.le]
      · rw [Set.indicator_of_notMem hle, norm_zero]
        exact mul_nonneg (sq_nonneg η) hn0.le
    have hWle_L2 : ∀ g a b, MemLp (fun ω => W_le g ω a b) 2 P := fun g a b => by
      have hEv_le : MeasurableSet {ω' | ‖S_cl m g ω'‖ ≤ η * Real.sqrt (n_tot m : ℝ)} :=
        measurableSet_le (continuous_norm.measurable.comp (hScl_meas m g)) measurable_const
      have hm : Measurable (fun ω => W_le g ω a b) := by
        have hfn : (fun ω => W_le g ω a b) = Set.indicator
            {ω' | ‖S_cl m g ω'‖ ≤ η * Real.sqrt (n_tot m : ℝ)} (fun ω => W_S m g ω a b) := by
          ext ω; dsimp only [W_le]
          by_cases h : ω ∈ {ω' | ‖S_cl m g ω'‖ ≤ η * Real.sqrt (n_tot m : ℝ)}
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Matrix.zero_apply]
        rw [hfn]
        exact ((((measurable_pi_apply a).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp
          (hScl_meas m g))).mul
          ((measurable_pi_apply b).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp
            (hScl_meas m g))))).indicator hEv_le
      refine MemLp.of_bound hm.aestronglyMeasurable (η ^ 2 * (n_tot m : ℝ))
        (Eventually.of_forall fun ω => ?_)
      have hab : |W_le g ω a b| ≤ ‖W_le g ω‖ := by
        have hsq : |W_le g ω a b| ^ 2 ≤ ‖W_le g ω‖ ^ 2 := by
          rw [matrix_frobenius_norm_sq]
          have ha := Finset.single_le_sum (f := fun a' : Fin k => ∑ b' : Fin k, ‖W_le g ω a' b'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
          have hb := Finset.single_le_sum (f := fun b' : Fin k => ‖W_le g ω a b'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
          simpa [Real.norm_eq_abs] using hb.trans ha
        nlinarith [norm_nonneg (W_le g ω)]
      rw [Real.norm_eq_abs]
      exact hab.trans (hWle_frob_le g ω)
    -- Apply `indep_sum_centered_frob_sq_le` to `W_le`.
    let W_le_mean : Fin (G m) → Matrix (Fin k) (Fin k) ℝ :=
      fun g => Matrix.of fun a b => ∫ ω, W_le g ω a b ∂P
    let W_gt_mean : Fin (G m) → Matrix (Fin k) (Fin k) ℝ :=
      fun g => Matrix.of fun a b => ∫ ω, W_gt g ω a b ∂P
    have hsplit_WS : ∀ g ω, W_S m g ω = W_le g ω + W_gt g ω := fun g ω => by
      dsimp only [W_le, W_gt]
      by_cases hle : ω ∈ {ω' | ‖S_cl m g ω'‖ ≤ η * Real.sqrt (n_tot m : ℝ)}
      · have hnot : ω ∉ {ω' | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω'‖} :=
          show ¬ η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖ from not_lt.mpr hle
        rw [Set.indicator_of_mem hle, Set.indicator_of_notMem hnot, add_zero]
      · have hgt : ω ∈ {ω' | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω'‖} :=
          show η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖ from not_le.mp hle
        rw [Set.indicator_of_notMem hle, Set.indicator_of_mem hgt, zero_add]
    have hWgt_int : ∀ g a b, Integrable (fun ω => W_gt g ω a b) P := fun g a b => by
      have hfn : (fun ω => W_gt g ω a b) = fun ω => W_S m g ω a b - W_le g ω a b := by
        ext ω; have h := congr_fun (congr_fun (hsplit_WS g ω) a) b; simp [Matrix.add_apply] at h; linarith
      rw [hfn]; exact (hWS_int m g a b).sub ((hWle_L2 g a b).integrable one_le_two)
    have hΩpop_split : Ω_pop m = (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (W_le_mean g + W_gt_mean g) := by
      dsimp only [Ω_pop, W_le_mean, W_gt_mean]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      ext a b
      simp only [Matrix.add_apply, Matrix.of_apply]
      rw [← integral_add ((hWle_L2 g a b).integrable one_le_two) (hWgt_int g a b)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have h := congr_fun (congr_fun (hsplit_WS g ω) a) b
      simpa [W_S, S_cl, Matrix.vecMulVec_apply, Matrix.add_apply] using h
    let Z_le : Ω → Matrix (Fin k) (Fin k) ℝ := fun ω =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (W_le g ω - W_le_mean g)
    let Z_gt : Ω → Matrix (Fin k) (Fin k) ℝ := fun ω =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (W_gt g ω - W_gt_mean g)
    have hdiff_Z : ∀ ω, Ω_tilde m ω - Ω_pop m = Z_le ω + Z_gt ω := fun ω => by
      rw [hΩpop_split]
      dsimp only [Ω_tilde, Z_le, Z_gt]
      simp_rw [hsplit_WS]
      rw [← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      ext a b; simp; ring
    -- Bound `∫ ‖Z_le‖` using `indep_sum_centered_frob_sq_le` + AM-GM.
    have hortho_le := indep_sum_centered_frob_sq_le hW_ind_le hWle_L2
    have hZle_sq_int : Integrable (fun ω => ‖Z_le ω‖ ^ 2) P := by
      have hpt : ∀ ω, ‖Z_le ω‖ ^ 2 = ((n_tot m : ℝ)⁻¹) ^ 2 *
          ‖∑ g : Fin (G m), (W_le g ω - W_le_mean g)‖ ^ 2 := fun ω => by
        dsimp only [Z_le]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le), mul_pow]
      simp_rw [hpt]
      exact hortho_le.1.const_mul _
    have hZle_sq_le : ∫ ω, ‖Z_le ω‖ ^ 2 ∂P ≤ η ^ 2 * ((k : ℝ) * lam_hi) := by
      have hpt : ∀ ω, ‖Z_le ω‖ ^ 2 = ((n_tot m : ℝ)⁻¹) ^ 2 *
          ‖∑ g : Fin (G m), (W_le g ω - W_le_mean g)‖ ^ 2 := fun ω => by
        dsimp only [Z_le]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le), mul_pow]
      simp_rw [hpt]
      rw [integral_const_mul]
      have hWle_sq_le_g : ∀ g : Fin (G m),
          ∫ ω, ‖W_le g ω‖ ^ 2 ∂P ≤ (η ^ 2 * (n_tot m : ℝ)) * ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P := by
        intro g
        have hWle_sq_int : Integrable (fun ω => ‖W_le g ω‖ ^ 2) P := by
          have hfn : (fun ω => ‖W_le g ω‖ ^ 2) = fun ω => ∑ a : Fin k, ∑ b : Fin k, (W_le g ω a b) ^ 2 := by
            ext ω; rw [matrix_frobenius_norm_sq]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [Real.norm_eq_abs, sq_abs]
          rw [hfn]
          exact integrable_finsetSum Finset.univ fun a _ =>
            integrable_finsetSum Finset.univ fun b _ => (hWle_L2 g a b).integrable_sq
        rw [← integral_const_mul]
        refine integral_mono hWle_sq_int ((hScl_sq_int m g).const_mul _) fun ω => ?_
        have h1 : ‖W_le g ω‖ ≤ ‖S_cl m g ω‖ ^ 2 := by
          dsimp only [W_le]
          by_cases hle : ω ∈ {ω' | ‖S_cl m g ω'‖ ≤ η * Real.sqrt (n_tot m : ℝ)}
          · rw [Set.indicator_of_mem hle, hWS_frob]
          · rw [Set.indicator_of_notMem hle, norm_zero]; exact sq_nonneg _
        calc ‖W_le g ω‖ ^ 2 = ‖W_le g ω‖ * ‖W_le g ω‖ := sq _
          _ ≤ (η ^ 2 * (n_tot m : ℝ)) * ‖S_cl m g ω‖ ^ 2 :=
              mul_le_mul (hWle_frob_le g ω) h1 (norm_nonneg _) (mul_nonneg (sq_nonneg η) hn0.le)
      calc ((n_tot m : ℝ)⁻¹) ^ 2 * ∫ ω, ‖∑ g : Fin (G m), (W_le g ω - W_le_mean g)‖ ^ 2 ∂P
          ≤ ((n_tot m : ℝ)⁻¹) ^ 2 * ∑ g : Fin (G m), ∫ ω, ‖W_le g ω‖ ^ 2 ∂P :=
            mul_le_mul_of_nonneg_left hortho_le.2 (sq_nonneg _)
        _ ≤ ((n_tot m : ℝ)⁻¹) ^ 2 * ∑ g : Fin (G m),
              (η ^ 2 * (n_tot m : ℝ)) * ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hWle_sq_le_g g) (sq_nonneg _)
        _ = η ^ 2 * ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P) := by
            rw [← Finset.mul_sum]; field_simp [hn0.ne']
        _ ≤ η ^ 2 * ((k : ℝ) * lam_hi) :=
            mul_le_mul_of_nonneg_left (hsum_ES2_le m) (sq_nonneg η)
    -- Bound `‖Z_gt ω‖` by `(n_tot m : ℝ)⁻¹ * ∑_g (‖W_gt g ω‖ + ∫ ‖W_gt g‖)`.
    have hWgt_norm_eq : ∀ g ω, ‖W_gt g ω‖ =
        Set.indicator {ω' | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω'‖}
          (fun ω' => ‖S_cl m g ω'‖ ^ 2) ω := by
      intro g ω
      dsimp only [W_gt]
      by_cases hgt : ω ∈ {ω' | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω'‖}
      · rw [Set.indicator_of_mem hgt, Set.indicator_of_mem hgt, hWS_frob]
      · rw [Set.indicator_of_notMem hgt, Set.indicator_of_notMem hgt, norm_zero]
    have hWgt_norm_int : ∀ g, Integrable (fun ω => ‖W_gt g ω‖) P := fun g => by
      simp_rw [hWgt_norm_eq g]
      exact (hScl_sq_int m g).indicator
        (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hScl_meas m g)))
    have hWgt_mean_frob : ∀ g, ‖W_gt_mean g‖ ≤ ∫ ω, ‖W_gt g ω‖ ∂P :=
      fun g => frob_matrix_of_integral_le (hWgt_int g) (hWgt_norm_int g)
    -- Combine `Z_le` and `Z_gt` pointwise.
    have hpt_comb : ∀ ω, ‖Ω_tilde m ω - Ω_pop m‖ ≤
        (δ / 4 + ‖Z_le ω‖ ^ 2 / δ) +
          (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), (‖W_gt g ω‖ + ∫ ω', ‖W_gt g ω'‖ ∂P) := by
      intro ω
      rw [hdiff_Z ω]
      have h1 : ‖Z_le ω + Z_gt ω‖ ≤ ‖Z_le ω‖ + ‖Z_gt ω‖ := norm_add_le _ _
      have h2 : ‖Z_le ω‖ ≤ δ / 4 + ‖Z_le ω‖ ^ 2 / δ := by
        rw [← sub_nonneg]
        have : δ / 4 + ‖Z_le ω‖ ^ 2 / δ - ‖Z_le ω‖ = (‖Z_le ω‖ - δ / 2) ^ 2 / δ := by
          field_simp [hδ.ne']; ring
        rw [this]
        exact div_nonneg (sq_nonneg _) hδ.le
      have h3 : ‖Z_gt ω‖ ≤ (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), (‖W_gt g ω‖ + ∫ ω', ‖W_gt g ω'‖ ∂P) := by
        dsimp only [Z_gt]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ =>
          (norm_sub_le _ _).trans (add_le_add le_rfl (hWgt_mean_frob g)))
      linarith
    have hint_g : ∀ g ∈ (Finset.univ : Finset (Fin (G m))),
        Integrable (fun ω => ‖W_gt g ω‖ + ∫ ω', ‖W_gt g ω'‖ ∂P) P :=
      fun g _ => (hWgt_norm_int g).add (integrable_const _)
    have hint1 : Integrable (fun ω => δ / 4 + ‖Z_le ω‖ ^ 2 / δ) P :=
      (integrable_const (δ / 4)).add (hZle_sq_int.div_const δ)
    have hint2 : Integrable (fun ω =>
        (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), (‖W_gt g ω‖ + ∫ ω', ‖W_gt g ω'‖ ∂P)) P :=
      (integrable_finsetSum Finset.univ hint_g).const_mul _
    have hrhs_int : Integrable (fun ω =>
        (δ / 4 + ‖Z_le ω‖ ^ 2 / δ) +
          (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), (‖W_gt g ω‖ + ∫ ω', ‖W_gt g ω'‖ ∂P)) P :=
      hint1.add hint2
    have hm_int := integral_mono (hint_diff m) hrhs_int hpt_comb
    rw [integral_add hint1 hint2,
      integral_add (integrable_const (δ / 4)) (hZle_sq_int.div_const δ),
      integral_const, probReal_univ, one_smul, integral_div, integral_const_mul,
      integral_finsetSum Finset.univ hint_g] at hm_int
    have hsum_Wgt : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
        ∫ ω, (‖W_gt g ω‖ + ∫ ω', ‖W_gt g ω'‖ ∂P) ∂P < δ / 4 := by
      have hterm_eq : ∀ g : Fin (G m),
          ∫ ω, (‖W_gt g ω‖ + ∫ ω', ‖W_gt g ω'‖ ∂P) ∂P =
            2 * ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P := by
        intro g
        rw [integral_add (hWgt_norm_int g) (integrable_const _), integral_const, probReal_univ,
          one_smul]
        have hi : ∫ ω, ‖W_gt g ω‖ ∂P =
            ∫ ω in {ω | η * Real.sqrt (n_tot m : ℝ) < ‖S_cl m g ω‖}, ‖S_cl m g ω‖ ^ 2 ∂P := by
          simp_rw [hWgt_norm_eq g]
          exact integral_indicator
            (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hScl_meas m g)))
        linarith
      simp_rw [hterm_eq, ← Finset.mul_sum]
      linarith
    have hZle_part : (∫ ω, ‖Z_le ω‖ ^ 2 ∂P) / δ ≤ δ / 8 := by
      calc (∫ ω, ‖Z_le ω‖ ^ 2 ∂P) / δ
          ≤ (η ^ 2 * ((k : ℝ) * lam_hi)) / δ := div_le_div_of_nonneg_right hZle_sq_le hδ.le
        _ ≤ (η ^ 2 * ((k : ℝ) * lam_hi + 1)) / δ := by
            refine div_le_div_of_nonneg_right ?_ hδ.le
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η)
        _ = δ / 8 := by
            rw [hη_sq, div_mul_cancel₀ _ hdenom_pos.ne']
            field_simp [hδ.ne']
    linarith
  exact ⟨hΩtilde_diff_inm, hScl_meas, hScl_sq_int, hWS_frob, hWS_int, hsum_ES2_le⟩

private lemma cluster_feasible_cr0_wlln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    (hInd : ∀ m : ℕ, Ch04.Assumption4_4 P (ng m) (Yg m) (Xg m))
    {β : Fin k → ℝ} {q_lo lam_lo lam_hi : ℝ}
    (hq_lo : 0 < q_lo) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi)
    (horth : ∀ (m : ℕ) (g : Fin (G m)) (a : Fin k),
      ∫ ω, ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a ∂P = 0) :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
      fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
    let Y_st : ∀ m : ℕ, Ω → (Σ g : Fin (G m), Fin (ng m g)) → ℝ :=
      fun m ω => Ch04.ch04b_clusterVec (fun g => Yg m g ω)
    let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
    let sum_Acl2 : ℕ → Ω → ℝ := fun m ω =>
      ((n_tot m : ℝ)⁻¹) ^ 2 * ∑ g : Fin (G m), (‖Xg m g ω‖ ^ 2) ^ 2
    let eg : ∀ m (g : Fin (G m)), Ω → Fin (ng m g) → ℝ :=
      fun m g ω i => Yg m g ω i - (Xg m g ω *ᵥ β) i
    let S_cl : ∀ m, Fin (G m) → Ω → EuclideanSpace ℝ (Fin k) := fun m g ω =>
      WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ eg m g ω)
    let W_S : ∀ m, Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ := fun m g ω =>
      Matrix.vecMulVec (S_cl m g ω).ofLp (S_cl m g ω).ofLp
    let Ω_tilde : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), W_S m g ω
    Tendsto n_tot atTop atTop →
    TendstoInMeasure P sum_Acl2 atTop (fun _ => (0 : ℝ)) →
    TendstoInMeasure P (fun (m : ℕ) ω => Q_hat m ω - Q_pop m) atTop (fun _ => 0) →
    (∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v)) →
    (∀ m, (Q_pop m).PosDef ∧ ‖(Q_pop m)⁻¹‖ ≤ Real.sqrt k / q_lo) →
    (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
      Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
    TendstoInMeasure P (fun (m : ℕ) ω => Ω_tilde m ω - Ω_pop m) atTop (fun _ => 0) →
    (∀ m g, Measurable (S_cl m g)) →
    (∀ m g, Integrable (fun ω => ‖S_cl m g ω‖ ^ 2) P) →
    (∀ m g ω, ‖W_S m g ω‖ = ‖S_cl m g ω‖ ^ 2) →
    (∀ m g a b, Integrable (fun ω => W_S m g ω a b) P) →
    (∀ m, (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P ≤ (k : ℝ) * lam_hi) →
    let Ω_hat_norm : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)
    TendstoInMeasure P
      (fun (m : ℕ) ω => WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β)
      atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun (m : ℕ) ω => Ω_hat_norm m ω - Ω_pop m) atTop (fun _ => 0) := by
  intro n_tot Q_pop Ω_pop X_st Y_st Q_hat sum_Acl2 eg S_cl W_S Ω_tilde
    hn_top hsum_Acl2_inm hQhat_diff_inm hQpop_quad_lo hQpop_inv_le hΩ_lu hΩtilde_diff_inm
    hScl_meas hScl_sq_int hWS_frob hWS_int hsum_ES2_le Ω_hat_norm_out
  let A_cl : ∀ m, Fin (G m) → Ω → ℝ := fun m g ω => ‖Xg m g ω‖ ^ 2
  -- Step F: Total score `S_tot m ω := (n_tot m : ℝ)^(-1/2) • ∑_g S_cl m g ω` is `O_p(1)`,
  -- i.e. for `n^{-1/4}`-rescaled or better: `n_tot⁻¹ * ‖∑_g S_cl m g ω‖^2` has `L¹` norm `≤ k * lam_hi`.
  -- by cluster orthogonality + independence,
  -- `∫ ‖(n_tot m : ℝ)^(-1/2) • ∑_g S_cl m g ω‖^2 = (n_tot m : ℝ)⁻¹ * ∑_g ∫ ‖S_cl m g ω‖^2 ≤ k * lam_hi`.
  -- Even cleaner: let `U_score m ω := (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m), S_cl m g ω‖ ^ 2`.
  -- Then `∫ U_score m ω ∂P ≤ k * lam_hi`, AND multiplying `U_score m ω` by ANY `o_p(1)` random variable
  -- `R_o m ω →p 0` gives `R_o m ω * U_score m ω →p 0`.
  let U_score : ℕ → Ω → ℝ := fun m ω => (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m), S_cl m g ω‖ ^ 2
  have hUscore_bound : ∀ m, Integrable (U_score m) P ∧ ∫ ω, U_score m ω ∂P ≤ (k : ℝ) * lam_hi := by
    intro m
    have hS_L2 : ∀ (g : Fin (G m)) (a : Fin k), MemLp (fun ω => (S_cl m g ω).ofLp a) 2 P := by
      intro g a
      have hm : Measurable (fun ω => (S_cl m g ω).ofLp a) :=
        (measurable_pi_apply a).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable.comp (hScl_meas m g))
      refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
      have heq : (fun ω => ((S_cl m g ω).ofLp a) ^ 2) = fun ω => W_S m g ω a a := by
        ext ω; simp [W_S, Matrix.vecMulVec_apply, sq]
      rw [heq]; exact hWS_int m g a a
    have hS_ind : ∀ a : Fin k, iIndepFun (fun g ω => (S_cl m g ω).ofLp a) P := fun a => by
      refine (hInd m).indep_clusters.comp
        (fun g (p : (Fin (ng m g) → ℝ) × (Fin (ng m g) → Fin k → ℝ)) =>
          ((Matrix.of p.2)ᵀ *ᵥ fun i => p.1 i - (Matrix.of p.2 *ᵥ β) i) a)
        (fun g => ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      fun_prop
    have hnorm_eq : ∀ ω, ‖∑ g : Fin (G m), S_cl m g ω‖ ^ 2 =
        ∑ a : Fin k, (∑ g : Fin (G m), (S_cl m g ω).ofLp a) ^ 2 := by
      intro ω
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hsum_a_L2 : ∀ a : Fin k, MemLp (fun ω => ∑ g : Fin (G m), (S_cl m g ω).ofLp a) 2 P :=
      fun a => (memLp_finsetSum Finset.univ fun g _ => hS_L2 g a).ae_eq
        (Eventually.of_forall fun ω => by simp)
    have hint_U : Integrable (U_score m) P := by
      dsimp only [U_score]
      simp_rw [hnorm_eq]
      exact (integrable_finsetSum Finset.univ fun a _ => (hsum_a_L2 a).integrable_sq).const_mul _
    refine ⟨hint_U, ?_⟩
    dsimp only [U_score]
    simp_rw [hnorm_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ => (hsum_a_L2 a).integrable_sq]
    have ha_eq : ∀ a : Fin k,
        ∫ ω, (∑ g : Fin (G m), (S_cl m g ω).ofLp a) ^ 2 ∂P =
          ∑ g : Fin (G m), ∫ ω, ((S_cl m g ω).ofLp a) ^ 2 ∂P := by
      intro a
      have hmean_sum : ∫ ω, (∑ g : Fin (G m), (S_cl m g ω).ofLp a) ∂P = 0 := by
        rw [integral_finsetSum Finset.univ fun g _ => (hS_L2 g a).integrable one_le_two]
        exact Finset.sum_eq_zero fun g _ => horth m g a
      have hv_sum := variance_eq_sub (hsum_a_L2 a)
      dsimp only [Pi.pow_apply] at hv_sum
      rw [hmean_sum, sq, mul_zero, sub_zero] at hv_sum
      have hfn : (fun ω => ∑ g : Fin (G m), (S_cl m g ω).ofLp a) =
          ∑ g ∈ Finset.univ, fun ω => (S_cl m g ω).ofLp a := by
        ext ω; simp [Finset.sum_apply]
      have hvar_add : variance (fun ω => ∑ g : Fin (G m), (S_cl m g ω).ofLp a) P =
          ∑ g : Fin (G m), variance (fun ω => (S_cl m g ω).ofLp a) P := by
        rw [hfn]
        exact IndepFun.variance_sum (fun g _ => hS_L2 g a)
          (fun g₁ _ g₂ _ hne => (hS_ind a).indepFun hne)
      rw [← hv_sum, hvar_add]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hv_g := variance_eq_sub (hS_L2 g a)
      dsimp only [Pi.pow_apply] at hv_g
      rw [horth m g a, sq, mul_zero, sub_zero] at hv_g
      exact hv_g
    simp_rw [ha_eq]
    rw [Finset.sum_comm]
    have hswap : ∑ g : Fin (G m), ∑ a : Fin k, ∫ ω, ((S_cl m g ω).ofLp a) ^ 2 ∂P =
        ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← integral_finsetSum Finset.univ fun a _ => (hS_L2 g a).integrable_sq]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hswap]
    exact hsum_ES2_le m
  -- Helper: `R_o →p 0 ⟹ R_o * U_score →p 0` (since `∫ |U_score| ≤ k * lam_hi`)
  have hmul_Uscore_inm : ∀ {R_o : ℕ → Ω → ℝ},
      TendstoInMeasure P R_o atTop (fun _ => (0 : ℝ)) →
      TendstoInMeasure P (fun (m : ℕ) ω => R_o m ω * U_score m ω) atTop (fun _ => (0 : ℝ)) := by
    intro R_o hRo
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    -- Choose `M_U > 0` so `ENNReal.ofReal ((k * lam_hi) / M_U) ≤ δ / 2`.
    let M_U : ℝ := (2 * ((k : ℝ) * lam_hi + 1)) / (if htop : δ = ⊤ then 1 else δ.toReal)
    have hδ_real_pos : 0 < (if htop : δ = ⊤ then 1 else δ.toReal) := by
      split_ifs with htop
      · exact one_pos
      · exact ENNReal.toReal_pos hδ.ne' htop
    have hMU_pos : 0 < M_U := div_pos (by
      have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
      linarith) hδ_real_pos
    have hRo_lim := (tendstoInMeasure_iff_norm.mp hRo) (ε / M_U) (div_pos hε hMU_pos)
    obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.mp hRo_lim (δ / 2)
      (ENNReal.half_pos hδ.ne')
    refine ⟨N₀, fun m hm => ?_⟩
    have htail_U : P {ω | M_U ≤ U_score m ω} ≤ δ / 2 := by
      rcases eq_or_ne δ ⊤ with rfl | htop
      · rw [ENNReal.top_div_of_ne_top (by norm_num)]
        exact le_top
      have hMU_ne : ENNReal.ofReal M_U ≠ 0 := ofReal_ne_zero_of_pos hMU_pos
      have hmarkov := meas_ge_le_lintegral_div (hUscore_bound m).1.aemeasurable.enorm
        hMU_ne ENNReal.ofReal_ne_top
      have hnn_U : ∀ ω, 0 ≤ U_score m ω := fun ω =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
      have hlint : (∫⁻ ω, ‖U_score m ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, U_score m ω ∂P) := by
        have h := (ofReal_integral_norm_eq_lintegral_enorm (hUscore_bound m).1).symm
        simpa [Real.norm_of_nonneg (hnn_U _)] using h
      rw [hlint] at hmarkov
      have hsub_meas : P {ω | M_U ≤ U_score m ω} ≤
          ENNReal.ofReal (∫ ω, U_score m ω ∂P) / ENNReal.ofReal M_U := by
        refine (measure_mono fun ω hω => ?_).trans hmarkov
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [Real.enorm_of_nonneg (hnn_U ω)]
        exact ENNReal.ofReal_le_ofReal hω
      refine hsub_meas.trans ?_
      rw [← ENNReal.ofReal_div_of_pos hMU_pos]
      have hdiv_le : (∫ ω, U_score m ω ∂P) / M_U ≤ δ.toReal / 2 := by
        dsimp only [M_U]
        simp only [htop, ↓reduceDIte]
        have h1 : ∫ ω, U_score m ω ∂P ≤ (k : ℝ) * lam_hi + 1 :=
          (hUscore_bound m).2.trans (by linarith)
        have hpos2 : 0 < 2 * ((k : ℝ) * lam_hi + 1) := by
          have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
          linarith
        have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
        calc (∫ ω, U_score m ω ∂P) / (2 * ((k : ℝ) * lam_hi + 1) / δ.toReal)
            = ((∫ ω, U_score m ω ∂P) / ((k : ℝ) * lam_hi + 1)) * (δ.toReal / 2) := by
              field_simp [hpos2.ne', hδpos.ne']
          _ ≤ 1 * (δ.toReal / 2) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr h1) (half_pos hδpos).le
          _ = δ.toReal / 2 := one_mul _
      refine (ENNReal.ofReal_le_ofReal hdiv_le).trans ?_
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htop]
    have hunion : P {ω | ε ≤ ‖R_o m ω * U_score m ω - 0‖} ≤
        P {ω | ε / M_U ≤ ‖R_o m ω - 0‖} + P {ω | M_U ≤ U_score m ω} := by
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
      by_contra hnot
      push Not at hnot
      obtain ⟨hR_lt, hU_lt⟩ := hnot
      have hnn_U : 0 ≤ U_score m ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
      have hprod_lt : ‖R_o m ω * U_score m ω‖ < ε := by
        rw [norm_mul, Real.norm_of_nonneg hnn_U]
        calc ‖R_o m ω‖ * U_score m ω
            ≤ (ε / M_U) * U_score m ω := mul_le_mul_of_nonneg_right hR_lt.le hnn_U
          _ < (ε / M_U) * M_U := by
              rcases eq_or_lt_of_le (div_nonneg hε.le hMU_pos.le) with h0 | hpos
              · exfalso; exact (div_pos hε hMU_pos).ne' h0.symm
              · exact mul_lt_mul_of_pos_left hU_lt hpos
          _ = ε := div_mul_cancel₀ ε hMU_pos.ne'
      linarith
    calc P {ω | ε ≤ ‖R_o m ω * U_score m ω - 0‖}
        ≤ δ / 2 + δ / 2 := hunion.trans (add_le_add (hN₀ m hm) htail_U)
      _ = δ := ENNReal.add_halves δ
  -- Consequence F1: `β_hat m ω - β →p 0`, AND `n_tot m * ‖β_hat m ω - β‖^2` is bounded by `O_p(1)`.
  -- Specifically, on `{‖Q_hat - Q_pop‖ < q_lo / 2}`, `Q_hat` is `PosDef` with `‖Q_hat⁻¹‖ ≤ 2 √k / q_lo`,
  -- and `olsCoef (X_st m ω) (Y_st m ω) - β = (Q_hat m ω)⁻¹ *ᵥ ((n_tot m : ℝ)⁻¹ • ∑_g S_cl m g ω)`.
  have hβhat_diff_inm : TendstoInMeasure P
      (fun (m : ℕ) ω => WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β)
      atTop (fun _ => 0) := by
    let bnd_β2 : ℕ → Ω → ℝ := fun m ω =>
      ((2 * Real.sqrt k / q_lo) ^ 2 * (n_tot m : ℝ)⁻¹) * U_score m ω
    have hcoeff_inm : TendstoInMeasure P
        (fun (m : ℕ) (_ : Ω) => (2 * Real.sqrt k / q_lo) ^ 2 * (n_tot m : ℝ)⁻¹)
        atTop (fun _ => (0 : ℝ)) := by
      have hlim : Tendsto (fun m : ℕ => (2 * Real.sqrt k / q_lo) ^ 2 * (n_tot m : ℝ)⁻¹)
          atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp hn_top)).const_mul ((2 * Real.sqrt k / q_lo) ^ 2)
        rwa [mul_zero] at h0
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with m hm
      rw [Real.dist_eq, sub_zero] at hm
      have hempty : {ω : Ω | ε ≤ ‖(2 * Real.sqrt k / q_lo) ^ 2 * (n_tot m : ℝ)⁻¹ - 0‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_empty_iff_false, iff_false, not_le]
        rwa [Real.norm_eq_abs]
      rw [hempty, measure_empty]
    have hbnd_inm : TendstoInMeasure P bnd_β2 atTop (fun _ => (0 : ℝ)) :=
      hmul_Uscore_inm hcoeff_inm
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hpQ := (tendstoInMeasure_iff_norm.mp hQhat_diff_inm) (q_lo / 2) (half_pos hq_lo)
    have hpb := (tendstoInMeasure_iff_norm.mp hbnd_inm) (ε ^ 2) (sq_pos_of_pos hε)
    have hsum2 : Tendsto (fun m =>
        P {ω | q_lo / 2 ≤ ‖Q_hat m ω - Q_pop m - 0‖} +
        P {ω | ε ^ 2 ≤ ‖bnd_β2 m ω - 0‖}) atTop (𝓝 0) := by simpa using hpQ.add hpb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum2
      (fun _ => zero_le) fun m => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨hQ_good, hb_good⟩ := hnot
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    have hQhat_symm : (Q_hat m ω)ᵀ = Q_hat m ω := by
      dsimp only [Q_hat]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hQhat_quad : ∀ v : Fin k → ℝ, (q_lo / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_hat m ω *ᵥ v) := by
      intro v
      have h1 := hQpop_quad_lo m v
      have h2 := abs_dotProduct_mulVec_le_frob (Q_hat m ω - Q_pop m) v
      rw [Matrix.sub_mulVec, dotProduct_sub] at h2
      have hnorm_le : ‖Q_hat m ω - Q_pop m‖ * (v ⬝ᵥ v) ≤ (q_lo / 2) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hQ_good.le (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
      linarith [(abs_le.mp h2).1]
    obtain ⟨hQhat_pd, hQhat_inv_le, _⟩ := posDef_and_inv_frob_le_of_lower_quad hQhat_symm
      (half_pos hq_lo) hQhat_quad
    have hXtX : (X_st m ω)ᵀ * X_st m ω = (n_tot m : ℝ) • Q_hat m ω := by
      dsimp only [Q_hat]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
    have hXpd : ((X_st m ω)ᵀ * X_st m ω).PosDef := by
      rw [hXtX]; exact hQhat_pd.smul hn0
    -- Linear model decomposition `olsCoef (X_st m ω) (Y_st m ω) - β = (XᵀX)⁻¹ *ᵥ (Xᵀ *ᵥ e_st)`.
    let e_st : (Σ g : Fin (G m), Fin (ng m g)) → ℝ := fun p => eg m p.1 ω p.2
    have hY_eq : Y_st m ω = X_st m ω *ᵥ β + e_st := by
      ext ⟨g, i⟩
      dsimp only [Y_st, X_st, e_st, eg, Ch04.ch04b_clusterVec, Ch04.ch04b_clusterDesign]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
    have hols_diff : Ch03.olsCoef (X_st m ω) (Y_st m ω) - β =
        (Q_hat m ω)⁻¹ *ᵥ ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω) := by
      have huXtX : IsUnit ((X_st m ω)ᵀ * X_st m ω).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
      have h34 : Ch03.olsCoef (X_st m ω) (Y_st m ω) =
          β + ((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ ((X_st m ω)ᵀ *ᵥ e_st) := by
        rw [hY_eq]
        unfold Ch03.olsCoef
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huXtX, Matrix.one_mulVec]
      have hscore_sum : (X_st m ω)ᵀ *ᵥ e_st = ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω := by
        ext a
        simp only [X_st, e_st, Ch04.ch04b_clusterDesign, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply]
        exact Fintype.sum_sigma (f := fun p : Σ g : Fin (G m), Fin (ng m g) =>
          Xg m p.1 ω p.2 a * eg m p.1 ω p.2)
      rw [h34, add_sub_cancel_left, hscore_sum, hXtX, Ch07.matrix_smul_inv hn0.ne',
        Matrix.smul_mulVec, ← Matrix.mulVec_smul]
    have hnorm_β : ‖WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β‖ ^ 2 ≤
        bnd_β2 m ω := by
      have hsub_lp : WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β =
          WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω) - β) := rfl
      rw [hsub_lp, hols_diff]
      have h1 := frob_mulVec_le (Q_hat m ω)⁻¹
        ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω)
      have h2 : ‖WithLp.toLp 2 ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω)‖ =
          (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m), S_cl m g ω‖ := by
        have hv : WithLp.toLp 2 ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω) =
            (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), S_cl m g ω := by
          ext a; simp [S_cl]
        rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
      rw [h2] at h1
      have hQinv_b : ‖(Q_hat m ω)⁻¹‖ ≤ 2 * Real.sqrt k / q_lo := by
        refine hQhat_inv_le.trans_eq ?_; ring
      have h3 : ‖WithLp.toLp 2 ((Q_hat m ω)⁻¹ *ᵥ
          ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω))‖ ≤
          (2 * Real.sqrt k / q_lo) * ((n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m), S_cl m g ω‖) :=
        h1.trans (mul_le_mul_of_nonneg_right hQinv_b
          (mul_nonneg (inv_nonneg.mpr hn0.le) (norm_nonneg _)))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
      refine hsq.trans_eq ?_
      dsimp only [bnd_β2, U_score]
      field_simp [hn0.ne']
    have hb_nn : 0 ≤ bnd_β2 m ω := by
      dsimp only [bnd_β2, U_score]
      positivity
    rw [Real.norm_of_nonneg hb_nn] at hb_good
    have hsq_ge : ε ^ 2 ≤ ‖WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β‖ ^ 2 :=
      pow_le_pow_left₀ hε.le hω 2
    linarith
  -- Step G: Feasible cluster score covariance consistency:
  -- `Ω_hat_norm m ω := (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)`
  -- satisfies `Ω_hat_norm m ω - Ω_pop m →p 0`, hence `(n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m) →p 0`.
  let Ω_hat_norm : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
    (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)
  have hΩhat_diff_inm : TendstoInMeasure P (fun (m : ℕ) ω => Ω_hat_norm m ω - Ω_pop m)
      atTop (fun _ => 0) := by
    -- Suffices `Ω_hat_norm m ω - Ω_tilde m ω →p 0`, since `Ω_tilde m ω - Ω_pop m →p 0`.
    suffices hrem : TendstoInMeasure P (fun (m : ℕ) ω => Ω_hat_norm m ω - Ω_tilde m ω)
        atTop (fun _ => 0) by
      have hadd := tendstoInMeasure_add_const hrem hΩtilde_diff_inm
      exact hadd.congr (fun m => Eventually.of_forall fun ω => by simp)
        (Eventually.of_forall fun _ => by simp)
    -- Bound `‖Ω_hat_norm m ω - Ω_tilde m ω‖` on `{‖Q_hat - Q_pop‖ < q_lo / 2} ∧ {‖Ω_tilde - Ω_pop‖ < 1}`.
    let C_inv : ℝ := 2 * Real.sqrt k / q_lo
    let tr_bound : ℝ := (k : ℝ) * (lam_hi + 1) + 1
    let rem_bound : ℕ → Ω → ℝ := fun m ω =>
      (2 * Real.sqrt tr_bound * C_inv * Real.sqrt (sum_Acl2 m ω) * Real.sqrt (U_score m ω)) +
        (C_inv ^ 2 * sum_Acl2 m ω * U_score m ω)
    -- `(Real.sqrt (sum_Acl2) * Real.sqrt U_score)^2 = sum_Acl2 * U_score →p 0`.
    have hprod_inm : TendstoInMeasure P (fun (m : ℕ) ω => sum_Acl2 m ω * U_score m ω)
        atTop (fun _ => (0 : ℝ)) := hmul_Uscore_inm hsum_Acl2_inm
    have hsqrt_prod_inm : TendstoInMeasure P
        (fun (m : ℕ) ω => Real.sqrt (sum_Acl2 m ω * U_score m ω)) atTop (fun _ => (0 : ℝ)) := by
      simpa using Ch06.theorem_6_6 Real.continuous_sqrt.continuousAt hprod_inm
    have hrem_b_inm : TendstoInMeasure P rem_bound atTop (fun _ => (0 : ℝ)) := by
      let φ : ℝ × ℝ → ℝ := fun p =>
        2 * Real.sqrt tr_bound * C_inv * p.1 + C_inv ^ 2 * p.2
      have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
      have hp := Ch06.theorem_6_6 hφ_cont.continuousAt
        (tendstoInMeasure_prodMk_const hsqrt_prod_inm hprod_inm)
      have h0 : φ (0, 0) = 0 := by simp [φ]
      rw [h0] at hp
      refine hp.congr (fun m => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
      dsimp only [φ, rem_bound]
      have hnn1 : 0 ≤ sum_Acl2 m ω :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Real.sqrt_mul hnn1]; ring
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hpQ := (tendstoInMeasure_iff_norm.mp hQhat_diff_inm) (q_lo / 2) (half_pos hq_lo)
    have hpΩ := (tendstoInMeasure_iff_norm.mp hΩtilde_diff_inm) 1 zero_lt_one
    have hpR := (tendstoInMeasure_iff_norm.mp hrem_b_inm) ε hε
    have hsum3 : Tendsto (fun m =>
        P {ω | q_lo / 2 ≤ ‖Q_hat m ω - Q_pop m - 0‖} +
        P {ω | (1 : ℝ) ≤ ‖Ω_tilde m ω - Ω_pop m - 0‖} +
        P {ω | ε ≤ ‖rem_bound m ω - 0‖}) atTop (𝓝 0) := by
      simpa using (hpQ.add hpΩ).add hpR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum3
      (fun _ => zero_le) fun m => ?_
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨hQ_good, hΩ_good⟩, hR_good⟩ := hnot
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    -- Bound `‖Δ_β‖` where `Δ_β := olsCoef - β`.
    have hQhat_symm : (Q_hat m ω)ᵀ = Q_hat m ω := by
      dsimp only [Q_hat]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hQhat_quad : ∀ v : Fin k → ℝ, (q_lo / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_hat m ω *ᵥ v) := by
      intro v
      have h1 := hQpop_quad_lo m v
      have h2 := abs_dotProduct_mulVec_le_frob (Q_hat m ω - Q_pop m) v
      rw [Matrix.sub_mulVec, dotProduct_sub] at h2
      have hnorm_le : ‖Q_hat m ω - Q_pop m‖ * (v ⬝ᵥ v) ≤ (q_lo / 2) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hQ_good.le (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
      linarith [(abs_le.mp h2).1]
    obtain ⟨hQhat_pd, hQhat_inv_le, _⟩ := posDef_and_inv_frob_le_of_lower_quad hQhat_symm
      (half_pos hq_lo) hQhat_quad
    have hXtX : (X_st m ω)ᵀ * X_st m ω = (n_tot m : ℝ) • Q_hat m ω := by
      dsimp only [Q_hat]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
    have hXpd : ((X_st m ω)ᵀ * X_st m ω).PosDef := by
      rw [hXtX]; exact hQhat_pd.smul hn0
    let Δ_β : Fin k → ℝ := Ch03.olsCoef (X_st m ω) (Y_st m ω) - β
    have hΔβ_norm : ‖WithLp.toLp 2 Δ_β‖ ≤
        C_inv * (Real.sqrt (U_score m ω) / Real.sqrt (n_tot m : ℝ)) := by
      let e_st : (Σ g : Fin (G m), Fin (ng m g)) → ℝ := fun p => eg m p.1 ω p.2
      have hY_eq : Y_st m ω = X_st m ω *ᵥ β + e_st := by
        ext ⟨g, i⟩
        dsimp only [Y_st, X_st, e_st, eg, Ch04.ch04b_clusterVec, Ch04.ch04b_clusterDesign]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]; ring
      have huXtX : IsUnit ((X_st m ω)ᵀ * X_st m ω).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
      have h34 : Ch03.olsCoef (X_st m ω) (Y_st m ω) =
          β + ((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ ((X_st m ω)ᵀ *ᵥ e_st) := by
        rw [hY_eq]
        unfold Ch03.olsCoef
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huXtX, Matrix.one_mulVec]
      have hscore_sum : (X_st m ω)ᵀ *ᵥ e_st = ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω := by
        ext a
        simp only [X_st, e_st, Ch04.ch04b_clusterDesign, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply]
        exact Fintype.sum_sigma (f := fun p : Σ g : Fin (G m), Fin (ng m g) =>
          Xg m p.1 ω p.2 a * eg m p.1 ω p.2)
      have hΔ_eq : Δ_β = (Q_hat m ω)⁻¹ *ᵥ
          ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω) := by
        dsimp only [Δ_β]
        rw [h34, add_sub_cancel_left, hscore_sum, hXtX, Ch07.matrix_smul_inv hn0.ne',
          Matrix.smul_mulVec, ← Matrix.mulVec_smul]
      rw [hΔ_eq]
      have h1 := frob_mulVec_le (Q_hat m ω)⁻¹
        ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω)
      have h2 : ‖WithLp.toLp 2 ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω)‖ =
          Real.sqrt (U_score m ω) / Real.sqrt (n_tot m : ℝ) := by
        have hv : WithLp.toLp 2 ((n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ eg m g ω) =
            (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m), S_cl m g ω := by ext a; simp [S_cl]
        rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
        dsimp only [U_score]
        rw [Real.sqrt_mul (inv_nonneg.mpr hn0.le), Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)]
        field_simp [(Real.sqrt_pos.mpr hn0).ne', hn0.ne']
        rw [Real.sq_sqrt hn0.le]; ring
      rw [h2] at h1
      have hQinv_b : ‖(Q_hat m ω)⁻¹‖ ≤ C_inv := by
        dsimp only [C_inv]; refine hQhat_inv_le.trans_eq ?_; ring
      exact h1.trans (mul_le_mul_of_nonneg_right hQinv_b (by positivity))
    -- Express cluster residual score `(Xg m g ω)ᵀ *ᵥ ch04b_clusterResid = S_cl m g ω - d_cl g`
    -- where `d_cl g := WithLp.toLp 2 (((Xg m g ω)ᵀ * Xg m g ω) *ᵥ Δ_β)`.
    let d_cl : Fin (G m) → EuclideanSpace ℝ (Fin k) := fun g =>
      WithLp.toLp 2 (((Xg m g ω)ᵀ * Xg m g ω) *ᵥ Δ_β)
    have hres_score : ∀ g : Fin (G m),
        WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ Ch04.ch04b_clusterResid (fun h => Xg m h ω) (fun h => Yg m h ω) g) =
          S_cl m g ω - d_cl g := by
      intro g
      ext a
      have hr : Ch04.ch04b_clusterResid (fun h => Xg m h ω) (fun h => Yg m h ω) g =
          eg m g ω - Xg m g ω *ᵥ Δ_β := by
        ext i
        dsimp only [Ch04.ch04b_clusterResid, eg, Δ_β, X_st, Y_st]
        rw [Matrix.mulVec_sub]
        simp [Pi.sub_apply]
      simp only [PiLp.sub_apply, hr, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, S_cl, d_cl, Pi.sub_apply]
    -- Bound `∑_g ‖d_cl g‖^2 ≤ (n_tot m : ℝ) * (C_inv^2 * sum_Acl2 m ω * U_score m ω)`.
    have hd_norm : ∀ g : Fin (G m), ‖d_cl g‖ ≤ A_cl m g ω * ‖WithLp.toLp 2 Δ_β‖ := fun g => by
      dsimp only [d_cl]
      refine (frob_mulVec_le ((Xg m g ω)ᵀ * Xg m g ω) Δ_β).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have ht : ‖(Xg m g ω)ᵀ‖ = ‖Xg m g ω‖ := matrix_frobenius_norm_transpose _
      calc ‖(Xg m g ω)ᵀ * Xg m g ω‖ ≤ ‖(Xg m g ω)ᵀ‖ * ‖Xg m g ω‖ := matrix_frob_mul_le _ _
        _ = A_cl m g ω := by dsimp only [A_cl]; rw [ht, sq]
    have hsum_d2 : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2 ≤
        C_inv ^ 2 * sum_Acl2 m ω * U_score m ω := by
      calc (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2
          ≤ (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), (A_cl m g ω * ‖WithLp.toLp 2 Δ_β‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hd_norm g) 2)
              (inv_nonneg.mpr hn0.le)
        _ = ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), (A_cl m g ω) ^ 2) * ‖WithLp.toLp 2 Δ_β‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.sum_mul]; ring
        _ ≤ ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), (A_cl m g ω) ^ 2) *
              (C_inv * (Real.sqrt (U_score m ω) / Real.sqrt (n_tot m : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔβ_norm 2)
              (mul_nonneg (inv_nonneg.mpr hn0.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = C_inv ^ 2 * sum_Acl2 m ω * U_score m ω := by
            have hU_nn : 0 ≤ U_score m ω :=
              mul_nonneg (inv_nonneg.mpr hn0.le) (sq_nonneg _)
            rw [mul_pow C_inv, div_pow (Real.sqrt (U_score m ω)),
              Real.sq_sqrt hU_nn, Real.sq_sqrt hn0.le]
            dsimp only [sum_Acl2, A_cl]
            field_simp [hn0.ne']
    -- Bound `(n_tot m : ℝ)⁻¹ * ∑_g ‖S_cl m g ω‖^2 = (Ω_tilde m ω).trace ≤ tr_bound`.
    have hsum_S2_le : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2 ≤ tr_bound := by
      have htr_tilde : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2 =
          (Ω_tilde m ω).trace := by
        dsimp only [Ω_tilde, W_S]
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq]
      rw [htr_tilde]
      -- `|(Ω_tilde - Ω_pop).trace| ≤ k * ‖Ω_tilde - Ω_pop‖ < k * 1`, and `(Ω_pop).trace ≤ k * lam_hi`.
      have hdiag_diff : ∀ a : Fin k, Ω_tilde m ω a a - Ω_pop m a a ≤ 1 := fun a => by
        have h1 : |Ω_tilde m ω a a - Ω_pop m a a| ≤ ‖Ω_tilde m ω - Ω_pop m‖ := by
          have hsq : |Ω_tilde m ω a a - Ω_pop m a a| ^ 2 ≤ ‖Ω_tilde m ω - Ω_pop m‖ ^ 2 := by
            rw [matrix_frobenius_norm_sq]
            have ha := Finset.single_le_sum
              (f := fun a' : Fin k => ∑ b' : Fin k, ‖(Ω_tilde m ω - Ω_pop m) a' b'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
            have hb := Finset.single_le_sum
              (f := fun b' : Fin k => ‖(Ω_tilde m ω - Ω_pop m) a b'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
            simpa [Matrix.sub_apply, Real.norm_eq_abs] using hb.trans ha
          nlinarith [norm_nonneg (Ω_tilde m ω - Ω_pop m)]
        linarith [le_abs_self (Ω_tilde m ω a a - Ω_pop m a a), hΩ_good]
      have hdiag_pop : ∀ a : Fin k, Ω_pop m a a ≤ lam_hi :=
        fun a => diag_le_of_le_smul_one (hΩ_lu m).2 a
      calc (Ω_tilde m ω).trace = ∑ a : Fin k, Ω_tilde m ω a a := rfl
        _ ≤ ∑ _a : Fin k, (lam_hi + 1) :=
            Finset.sum_le_sum fun a _ => by linarith [hdiag_diff a, hdiag_pop a]
        _ = (k : ℝ) * (lam_hi + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ tr_bound := by dsimp only [tr_bound]; linarith
    -- Cauchy-Schwarz on `Ω_hat_norm - Ω_tilde`:
    have hdiff_Ω : ‖Ω_hat_norm m ω - Ω_tilde m ω‖ ≤ rem_bound m ω := by
      have hexp_mat : Ω_hat_norm m ω - Ω_tilde m ω =
          (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
            (-Matrix.vecMulVec (S_cl m g ω).ofLp (d_cl g).ofLp -
              Matrix.vecMulVec (d_cl g).ofLp (S_cl m g ω).ofLp +
              Matrix.vecMulVec (d_cl g).ofLp (d_cl g).ofLp) := by
        dsimp only [Ω_hat_norm, Ω_tilde, Ch04.ch04b_clusterOmegaHat, W_S]
        rw [← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        have hr := hres_score g
        have hr_ofLp : (Xg m g ω)ᵀ *ᵥ Ch04.ch04b_clusterResid (fun h => Xg m h ω) (fun h => Yg m h ω) g =
            (S_cl m g ω - d_cl g).ofLp := congr_arg WithLp.ofLp hr
        rw [hr_ofLp]
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
          PiLp.sub_apply]
        ring
      rw [hexp_mat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
      have hsum_tri : (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m),
          (-Matrix.vecMulVec (S_cl m g ω).ofLp (d_cl g).ofLp -
            Matrix.vecMulVec (d_cl g).ofLp (S_cl m g ω).ofLp +
            Matrix.vecMulVec (d_cl g).ofLp (d_cl g).ofLp)‖ ≤
          2 * ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖) +
            ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2) := by
        calc (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m), _‖
            ≤ (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
                (2 * (‖S_cl m g ω‖ * ‖d_cl g‖) + ‖d_cl g‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun g _ => ?_)) (inv_nonneg.mpr hn0.le)
              have ht1 := norm_add_le
                (-Matrix.vecMulVec (S_cl m g ω).ofLp (d_cl g).ofLp -
                  Matrix.vecMulVec (d_cl g).ofLp (S_cl m g ω).ofLp)
                (Matrix.vecMulVec (d_cl g).ofLp (d_cl g).ofLp)
              have ht2 := norm_sub_le
                (-Matrix.vecMulVec (S_cl m g ω).ofLp (d_cl g).ofLp)
                (Matrix.vecMulVec (d_cl g).ofLp (S_cl m g ω).ofLp)
              rw [norm_neg, frobenius_norm_vecMulVec_cl (S_cl m g ω) (d_cl g),
                frobenius_norm_vecMulVec_cl (d_cl g) (S_cl m g ω)] at ht2
              rw [frobenius_norm_vecMulVec_cl (d_cl g) (d_cl g)] at ht1
              linarith [sq (‖d_cl g‖)]
          _ = 2 * ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖) +
                ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hcs_Sd : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖ ≤
          Real.sqrt tr_bound * (C_inv * Real.sqrt (sum_Acl2 m ω) * Real.sqrt (U_score m ω)) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (G m)))
          (fun g => ‖S_cl m g ω‖) (fun g => ‖d_cl g‖)
        have hsq : ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖) ^ 2 ≤
            (Real.sqrt tr_bound * (C_inv * Real.sqrt (sum_Acl2 m ω) * Real.sqrt (U_score m ω))) ^ 2 := by
          have htr_nn : 0 ≤ tr_bound := by
            dsimp only [tr_bound]
            have : 0 ≤ (k : ℝ) * (lam_hi + 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
            linarith
          have hAcl_nn : 0 ≤ sum_Acl2 m ω :=
            mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hU_nn : 0 ≤ U_score m ω := mul_nonneg (inv_nonneg.mpr hn0.le) (sq_nonneg _)
          calc ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖) ^ 2
              = ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2) *
                  ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2) /
                  1 * 0 + ((n_tot m : ℝ)⁻¹) ^ 2 * (∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖) ^ 2 := by
                ring
            _ ≤ ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2) *
                  ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2) := by
                rw [div_one, mul_zero, zero_add]
                calc ((n_tot m : ℝ)⁻¹) ^ 2 * (∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖) ^ 2
                    ≤ ((n_tot m : ℝ)⁻¹) ^ 2 *
                        ((∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2) * (∑ g : Fin (G m), ‖d_cl g‖ ^ 2)) :=
                      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
                  _ = ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ ^ 2) *
                        ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2) := by ring
            _ ≤ tr_bound * (C_inv ^ 2 * sum_Acl2 m ω * U_score m ω) :=
                mul_le_mul hsum_S2_le hsum_d2
                  (mul_nonneg (inv_nonneg.mpr hn0.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) htr_nn
            _ = (Real.sqrt tr_bound * (C_inv * Real.sqrt (sum_Acl2 m ω) * Real.sqrt (U_score m ω))) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt htr_nn, Real.sq_sqrt hAcl_nn,
                  Real.sq_sqrt hU_nn]
        have hrhs_nn : 0 ≤ Real.sqrt tr_bound * (C_inv * Real.sqrt (sum_Acl2 m ω) * Real.sqrt (U_score m ω)) := by
          dsimp only [C_inv]
          positivity
        nlinarith [mul_nonneg (inv_nonneg.mpr hn0.le)
          (Finset.sum_nonneg (s := Finset.univ) fun g _ => mul_nonneg (norm_nonneg (S_cl m g ω)) (norm_nonneg (d_cl g)))]
      calc (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m), _‖
          ≤ 2 * ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖S_cl m g ω‖ * ‖d_cl g‖) +
              ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ‖d_cl g‖ ^ 2) := hsum_tri
        _ ≤ 2 * (Real.sqrt tr_bound * (C_inv * Real.sqrt (sum_Acl2 m ω) * Real.sqrt (U_score m ω))) +
              (C_inv ^ 2 * sum_Acl2 m ω * U_score m ω) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs_Sd zero_le_two) hsum_d2
        _ = rem_bound m ω := by dsimp only [rem_bound]; ring
    have hr_nn : 0 ≤ rem_bound m ω := by
      dsimp only [rem_bound, C_inv]
      positivity
    rw [Real.norm_of_nonneg hr_nn] at hR_good
    linarith
  exact ⟨hβhat_diff_inm, hΩhat_diff_inm⟩

private lemma cluster_cr0_sandwich_wlln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    {β : Fin k → ℝ} {q_lo lam_lo lam_hi : ℝ}
    (hq_lo : 0 < q_lo) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    let V_n : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ((Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹)
    let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
      fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
    let Vhat_CR0 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      ((X_st m ω)ᵀ * X_st m ω)⁻¹ *
        Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω) *
        ((X_st m ω)ᵀ * X_st m ω)⁻¹
    let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
    let Ω_hat_norm : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)
    let eg : ∀ m (g : Fin (G m)), Ω → Fin (ng m g) → ℝ :=
      fun m g ω i => Yg m g ω i - (Xg m g ω *ᵥ β) i
    let S_cl : ∀ m, Fin (G m) → Ω → EuclideanSpace ℝ (Fin k) := fun m g ω =>
      WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ eg m g ω)
    let W_S : ∀ m, Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ := fun m g ω =>
      Matrix.vecMulVec (S_cl m g ω).ofLp (S_cl m g ω).ofLp
    TendstoInMeasure P (fun (m : ℕ) ω => Q_hat m ω - Q_pop m) atTop (fun _ => 0) →
    (∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v)) →
    (∀ m, (Q_pop m).PosDef ∧ ‖(Q_pop m)⁻¹‖ ≤ Real.sqrt k / q_lo) →
    TendstoInMeasure P (fun (m : ℕ) ω => Ω_hat_norm m ω - Ω_pop m) atTop (fun _ => 0) →
    (∀ m g, Integrable (fun ω => ‖S_cl m g ω‖ ^ 2) P) →
    (∀ m g ω, ‖W_S m g ω‖ = ‖S_cl m g ω‖ ^ 2) →
    (∀ m g a b, Integrable (fun ω => W_S m g ω a b) P) →
    (∀ m, (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P ≤ (k : ℝ) * lam_hi) →
    TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m))
      atTop (fun _ => 0) := by
  intro n_tot Q_pop Ω_pop V_n X_st Vhat_CR0 Q_hat Ω_hat_norm eg S_cl W_S
    hQhat_diff_inm hQpop_quad_lo hQpop_inv_le hΩhat_diff_inm
    hScl_sq_int hWS_frob hWS_int hsum_ES2_le
  -- Deduce `(n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m) →p 0`.
  have hn_CR0_diff_inm : TendstoInMeasure P
      (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m)) atTop (fun _ => 0) := by
    let C_inv : ℝ := 2 * Real.sqrt k / q_lo
    let C_inv0 : ℝ := Real.sqrt k / q_lo
    let Ω_max : ℝ := (k : ℝ) * lam_hi + 1
    -- On `{‖Q_hat - Q_pop‖ < q_lo / 2} ∧ {‖Ω_hat_norm - Ω_pop‖ < 1}`:
    -- `‖(Q_hat)⁻¹ - (Q_pop)⁻¹‖ = ‖(Q_hat)⁻¹ * (Q_pop - Q_hat) * (Q_pop)⁻¹‖ ≤ C_inv * C_inv0 * ‖Q_hat - Q_pop‖`,
    -- and `‖Q_hat⁻¹ * Ω_hat_norm * Q_hat⁻¹ - Q_pop⁻¹ * Ω_pop * Q_pop⁻¹‖` is bounded by a linear combination
    -- of `‖Q_hat - Q_pop‖` and `‖Ω_hat_norm - Ω_pop‖`.
    let cr0_bnd : ℕ → Ω → ℝ := fun m ω =>
      (C_inv * (Ω_max + 1) * C_inv * C_inv0 + C_inv0 * (Ω_max + 1) * C_inv * C_inv0) *
        ‖Q_hat m ω - Q_pop m‖ + C_inv * C_inv0 * ‖Ω_hat_norm m ω - Ω_pop m‖
    have hcr0_bnd_inm : TendstoInMeasure P cr0_bnd atTop (fun _ => (0 : ℝ)) := by
      have hnQ := Ch06.theorem_6_6 continuous_norm.continuousAt hQhat_diff_inm
      have hnΩ := Ch06.theorem_6_6 continuous_norm.continuousAt hΩhat_diff_inm
      let φ : ℝ × ℝ → ℝ := fun p =>
        (C_inv * (Ω_max + 1) * C_inv * C_inv0 + C_inv0 * (Ω_max + 1) * C_inv * C_inv0) * p.1 +
          C_inv * C_inv0 * p.2
      have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
      have hm := Ch06.theorem_6_6 hφ_cont.continuousAt (tendstoInMeasure_prodMk_const hnQ hnΩ)
      have h0 : φ (‖(0 : Matrix (Fin k) (Fin k) ℝ)‖, ‖(0 : Matrix (Fin k) (Fin k) ℝ)‖) = 0 := by
        simp [φ]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hpQ := (tendstoInMeasure_iff_norm.mp hQhat_diff_inm) (q_lo / 2) (half_pos hq_lo)
    have hpΩ := (tendstoInMeasure_iff_norm.mp hΩhat_diff_inm) 1 zero_lt_one
    have hpB := (tendstoInMeasure_iff_norm.mp hcr0_bnd_inm) ε hε
    have hsum3 : Tendsto (fun m =>
        P {ω | q_lo / 2 ≤ ‖Q_hat m ω - Q_pop m - 0‖} +
        P {ω | (1 : ℝ) ≤ ‖Ω_hat_norm m ω - Ω_pop m - 0‖} +
        P {ω | ε ≤ ‖cr0_bnd m ω - 0‖}) atTop (𝓝 0) := by
      simpa using (hpQ.add hpΩ).add hpB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum3
      (fun _ => zero_le) fun m => ?_
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨hQ_good, hΩ_good⟩, hB_good⟩ := hnot
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    have hQhat_symm : (Q_hat m ω)ᵀ = Q_hat m ω := by
      dsimp only [Q_hat]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hQhat_quad : ∀ v : Fin k → ℝ, (q_lo / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_hat m ω *ᵥ v) := by
      intro v
      have h1 := hQpop_quad_lo m v
      have h2 := abs_dotProduct_mulVec_le_frob (Q_hat m ω - Q_pop m) v
      rw [Matrix.sub_mulVec, dotProduct_sub] at h2
      have hnorm_le : ‖Q_hat m ω - Q_pop m‖ * (v ⬝ᵥ v) ≤ (q_lo / 2) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hQ_good.le (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
      linarith [(abs_le.mp h2).1]
    obtain ⟨hQhat_pd, hQhat_inv_le, _⟩ := posDef_and_inv_frob_le_of_lower_quad hQhat_symm
      (half_pos hq_lo) hQhat_quad
    have hQinv_hat_b : ‖(Q_hat m ω)⁻¹‖ ≤ C_inv := by
      dsimp only [C_inv]; refine hQhat_inv_le.trans_eq ?_; ring
    have hQinv_pop_b : ‖(Q_pop m)⁻¹‖ ≤ C_inv0 := (hQpop_inv_le m).2
    have hQinv_diff : (Q_hat m ω)⁻¹ - (Q_pop m)⁻¹ =
        (Q_hat m ω)⁻¹ * (Q_pop m - Q_hat m ω) * (Q_pop m)⁻¹ := by
      have hu1 : IsUnit (Q_hat m ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hQhat_pd.isUnit
      have hu0 : IsUnit (Q_pop m).det := (Matrix.isUnit_iff_isUnit_det _).mp (hQpop_inv_le m).1.isUnit
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu0,
        Matrix.mul_one, Matrix.nonsing_inv_mul _ hu1, Matrix.one_mul]
    have hQinv_diff_b : ‖(Q_hat m ω)⁻¹ - (Q_pop m)⁻¹‖ ≤
        C_inv * C_inv0 * ‖Q_hat m ω - Q_pop m‖ := by
      rw [hQinv_diff]
      have h1 : ‖(Q_hat m ω)⁻¹ * (Q_pop m - Q_hat m ω) * (Q_pop m)⁻¹‖ ≤
          ‖(Q_hat m ω)⁻¹‖ * ‖Q_pop m - Q_hat m ω‖ * ‖(Q_pop m)⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [norm_sub_rev] at h1
      calc ‖(Q_hat m ω)⁻¹ * (Q_pop m - Q_hat m ω) * (Q_pop m)⁻¹‖
          ≤ C_inv * ‖Q_hat m ω - Q_pop m‖ * C_inv0 := by
            refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hQinv_hat_b (norm_nonneg _))
              hQinv_pop_b (norm_nonneg _) ?_)
            dsimp only [C_inv]; positivity
        _ = C_inv * C_inv0 * ‖Q_hat m ω - Q_pop m‖ := by ring
    -- Bound `‖Ω_pop m‖ ≤ Ω_max` (since `Ω_pop m` is PSD and `tr(Ω_pop m) ≤ k * lam_hi`, so `‖Ω_pop m‖ ≤ tr(Ω_pop m)`):
    have hΩpop_b : ‖Ω_pop m‖ ≤ Ω_max := by
      dsimp only [Ω_pop]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
      have h1 : (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m),
          Matrix.of fun a b =>
            ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
              ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P‖ ≤
          (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω', ‖S_cl m g ω'‖ ^ 2 ∂P := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_))
          (inv_nonneg.mpr hn0.le)
        exact (frob_matrix_of_integral_le (hWS_int m g)
            ((hScl_sq_int m g).congr (Eventually.of_forall fun ω' => (hWS_frob m g ω').symm))).trans_eq
          (integral_congr_ae (Eventually.of_forall fun ω' => hWS_frob m g ω'))
      exact (h1.trans (hsum_ES2_le m)).trans (by dsimp only [Ω_max]; linarith)
    have hΩhat_b : ‖Ω_hat_norm m ω‖ ≤ Ω_max + 1 := by
      have h2 := norm_add_le (Ω_hat_norm m ω - Ω_pop m) (Ω_pop m)
      rw [sub_add_cancel] at h2
      linarith
    have hn_CR0_eq : (n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m) =
        ((Q_hat m ω)⁻¹ - (Q_pop m)⁻¹) * Ω_hat_norm m ω * (Q_hat m ω)⁻¹ +
          (Q_pop m)⁻¹ * Ω_hat_norm m ω * ((Q_hat m ω)⁻¹ - (Q_pop m)⁻¹) +
          (Q_pop m)⁻¹ * (Ω_hat_norm m ω - Ω_pop m) * (Q_pop m)⁻¹ := by
      have hXtX : (X_st m ω)ᵀ * X_st m ω = (n_tot m : ℝ) • Q_hat m ω := by
        dsimp only [Q_hat]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      have hVcr0 : (n_tot m : ℝ) • Vhat_CR0 m ω =
          (Q_hat m ω)⁻¹ * Ω_hat_norm m ω * (Q_hat m ω)⁻¹ := by
        dsimp only [Vhat_CR0, Ω_hat_norm]
        rw [hXtX, Ch07.matrix_smul_inv hn0.ne', Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
        congr 1; field_simp [hn0.ne']
      have hVn_s : (n_tot m : ℝ) • V_n m = (Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹ := by
        dsimp only [V_n]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      rw [smul_sub, hVcr0, hVn_s]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hnorm_le : ‖(n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m)‖ ≤ cr0_bnd m ω := by
      rw [hn_CR0_eq]
      have ht1 : ‖((Q_hat m ω)⁻¹ - (Q_pop m)⁻¹) * Ω_hat_norm m ω * (Q_hat m ω)⁻¹‖ ≤
          (C_inv * C_inv0 * ‖Q_hat m ω - Q_pop m‖) * (Ω_max + 1) * C_inv := by
        have h1 : ‖((Q_hat m ω)⁻¹ - (Q_pop m)⁻¹) * Ω_hat_norm m ω * (Q_hat m ω)⁻¹‖ ≤
            ‖(Q_hat m ω)⁻¹ - (Q_pop m)⁻¹‖ * ‖Ω_hat_norm m ω‖ * ‖(Q_hat m ω)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        have hC_nn : 0 ≤ C_inv := by dsimp only [C_inv]; positivity
        have hC0_nn : 0 ≤ C_inv0 := by dsimp only [C_inv0]; positivity
        have hΩ_nn : 0 ≤ Ω_max + 1 := by
          dsimp only [Ω_max]
          have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
          linarith
        exact h1.trans (mul_le_mul (mul_le_mul hQinv_diff_b hΩhat_b (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC_nn hC0_nn) (norm_nonneg _))) hQinv_hat_b (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hC_nn hC0_nn) (norm_nonneg _)) hΩ_nn))
      have ht2 : ‖(Q_pop m)⁻¹ * Ω_hat_norm m ω * ((Q_hat m ω)⁻¹ - (Q_pop m)⁻¹)‖ ≤
          C_inv0 * (Ω_max + 1) * (C_inv * C_inv0 * ‖Q_hat m ω - Q_pop m‖) := by
        have h1 : ‖(Q_pop m)⁻¹ * Ω_hat_norm m ω * ((Q_hat m ω)⁻¹ - (Q_pop m)⁻¹)‖ ≤
            ‖(Q_pop m)⁻¹‖ * ‖Ω_hat_norm m ω‖ * ‖(Q_hat m ω)⁻¹ - (Q_pop m)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        have hC0_nn : 0 ≤ C_inv0 := by dsimp only [C_inv0]; positivity
        have hΩ_nn : 0 ≤ Ω_max + 1 := by
          dsimp only [Ω_max]
          have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
          linarith
        exact h1.trans (mul_le_mul (mul_le_mul hQinv_pop_b hΩhat_b (norm_nonneg _) hC0_nn)
          hQinv_diff_b (norm_nonneg _) (mul_nonneg hC0_nn hΩ_nn))
      have ht3 : ‖(Q_pop m)⁻¹ * (Ω_hat_norm m ω - Ω_pop m) * (Q_pop m)⁻¹‖ ≤
          C_inv * C_inv0 * ‖Ω_hat_norm m ω - Ω_pop m‖ := by
        have h1 : ‖(Q_pop m)⁻¹ * (Ω_hat_norm m ω - Ω_pop m) * (Q_pop m)⁻¹‖ ≤
            ‖(Q_pop m)⁻¹‖ * ‖Ω_hat_norm m ω - Ω_pop m‖ * ‖(Q_pop m)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        have hC0_le_C : C_inv0 ≤ C_inv := by
          dsimp only [C_inv0, C_inv]
          exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (k : ℝ)]) hq_lo.le
        have hC_nn : 0 ≤ C_inv := by dsimp only [C_inv]; positivity
        calc ‖(Q_pop m)⁻¹ * (Ω_hat_norm m ω - Ω_pop m) * (Q_pop m)⁻¹‖
            ≤ C_inv * ‖Ω_hat_norm m ω - Ω_pop m‖ * C_inv0 :=
              h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hQinv_pop_b.trans hC0_le_C)
                (norm_nonneg _)) hQinv_pop_b (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)))
          _ = C_inv * C_inv0 * ‖Ω_hat_norm m ω - Ω_pop m‖ := by ring
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      dsimp only [cr0_bnd]
      linarith
    have hb_nn : 0 ≤ cr0_bnd m ω := by
      dsimp only [cr0_bnd, C_inv, C_inv0, Ω_max]
      have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
      positivity
    rw [Real.norm_of_nonneg hb_nn] at hB_good
    linarith
  exact hn_CR0_diff_inm

private lemma cluster_cr3_jack_pointwise_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {G : ℕ → ℕ} {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    {β : Fin k → ℝ} {q_lo lam_lo lam_hi : ℝ}
    (hq_lo : 0 < q_lo)
    {m : ℕ} (hG1 : 1 ≤ G m) {ω : Ω} :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
      fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
    let Vhat_CR0 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      ((X_st m ω)ᵀ * X_st m ω)⁻¹ *
        Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω) *
        ((X_st m ω)ᵀ * X_st m ω)⁻¹
    let Vhat_CR3 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      Ch04.ch04b_cr3 (fun g => Xg m g ω) (fun g => Yg m g ω)
    let β_loco : ∀ m : ℕ, Ω → Fin (G m) → EuclideanSpace ℝ (Fin k) := fun m ω g =>
      WithLp.toLp 2 (Ch04.ch04b_locoCoef (fun h => Xg m h ω) (fun h => Yg m h ω) g)
    let Vhat_jack : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω => ch10j_jackknifeVar (β_loco m ω)
    let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
    let max_Acl_div_n : ℕ → Ω → ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ * ((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ)
    let Ω_hat_norm : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)
    let C4 : ℝ := 4 * Real.sqrt k / q_lo
    let C2 : ℝ := 2 * Real.sqrt k / q_lo
    let V0_max : ℝ := C2 ^ 2 * ((k : ℝ) * (lam_hi + 1) + 1) + 1
    let bnd_cr3 : ℕ → Ω → ℝ := fun m ω =>
      (2 * C4 * max_Acl_div_n m ω + C4 ^ 2 * (max_Acl_div_n m ω) ^ 2) * V0_max
    let bnd_jack : ℕ → Ω → ℝ := fun m ω =>
      (G m : ℝ)⁻¹ * (V0_max + bnd_cr3 m ω) + C4 ^ 2 * (max_Acl_div_n m ω) ^ 2 * V0_max
    (∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v)) →
    (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
      Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
    ‖Q_hat m ω - Q_pop m‖ < q_lo / 2 →
    max_Acl_div_n m ω < q_lo / 4 →
    ‖Ω_hat_norm m ω - Ω_pop m‖ < 1 →
    ‖(n_tot m : ℝ) • (Vhat_CR3 m ω - Vhat_CR0 m ω)‖ ≤ bnd_cr3 m ω ∧
      ‖(n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR3 m ω)‖ ≤ bnd_jack m ω := by
  intro n_tot Q_pop Ω_pop X_st Vhat_CR0 Vhat_CR3 β_loco Vhat_jack Q_hat max_Acl_div_n
    Ω_hat_norm C4 C2 V0_max bnd_cr3 bnd_jack hQpop_quad_lo hΩ_lu hQ_good hAcl_good hΩ_good
  let Y_st : ∀ m : ℕ, Ω → (Σ g : Fin (G m), Fin (ng m g)) → ℝ :=
    fun m ω => Ch04.ch04b_clusterVec (fun g => Yg m g ω)
  have h0 : ‖(n_tot m : ℝ) • (Vhat_CR3 m ω - Vhat_CR0 m ω)‖ ≤ bnd_cr3 m ω ∧
      ‖(n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR3 m ω)‖ ≤ bnd_jack m ω := by
      have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
      have hG0 : 0 < (G m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hQhat_symm : (Q_hat m ω)ᵀ = Q_hat m ω := by
        dsimp only [Q_hat]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hQhat_quad : ∀ v : Fin k → ℝ, (q_lo / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_hat m ω *ᵥ v) := by
        intro v
        have h1 := hQpop_quad_lo m v
        have h2 := abs_dotProduct_mulVec_le_frob (Q_hat m ω - Q_pop m) v
        rw [Matrix.sub_mulVec, dotProduct_sub] at h2
        have hnorm_le : ‖Q_hat m ω - Q_pop m‖ * (v ⬝ᵥ v) ≤ (q_lo / 2) * (v ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_right hQ_good.le (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
        linarith [(abs_le.mp h2).1]
      obtain ⟨hQhat_pd, hQhat_inv_le, _⟩ := posDef_and_inv_frob_le_of_lower_quad hQhat_symm
        (half_pos hq_lo) hQhat_quad
      have hXtX : (X_st m ω)ᵀ * X_st m ω = (n_tot m : ℝ) • Q_hat m ω := by
        dsimp only [Q_hat]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      have hXpd : ((X_st m ω)ᵀ * X_st m ω).PosDef := by
        rw [hXtX]; exact hQhat_pd.smul hn0
      have hXrank : (X_st m ω).rank = k := by
        simpa [Fintype.card_fin] using (Ch03.posDef_transpose_mul_self_iff_rank (X_st m ω)).mp hXpd
      let Q_cl : Fin (G m) → Matrix (Fin k) (Fin k) ℝ := fun g =>
        (n_tot m : ℝ)⁻¹ • ((Xg m g ω)ᵀ * Xg m g ω)
      let Q_minus : Fin (G m) → Matrix (Fin k) (Fin k) ℝ := fun g => Q_hat m ω - Q_cl g
      have hQcl_frob : ∀ g : Fin (G m), ‖Q_cl g‖ ≤ max_Acl_div_n m ω := fun g => by
        dsimp only [Q_cl, max_Acl_div_n]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
        have ht : ‖(Xg m g ω)ᵀ‖ = ‖Xg m g ω‖ := matrix_frobenius_norm_transpose _
        have h1 : ‖(Xg m g ω)ᵀ * Xg m g ω‖ ≤ ‖Xg m g ω‖ ^ 2 := by
          calc ‖(Xg m g ω)ᵀ * Xg m g ω‖ ≤ ‖(Xg m g ω)ᵀ‖ * ‖Xg m g ω‖ := matrix_frob_mul_le _ _
            _ = ‖Xg m g ω‖ ^ 2 := by rw [ht, sq]
        have hg_sup : ‖Xg m g ω‖ ^ 2 ≤
            ((Finset.univ.sup fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ (2 : ℕ) : ℝ≥0) : ℝ) := by
          have hs : ‖Xg m g ω‖₊ ^ (2 : ℕ) ≤
              Finset.univ.sup (fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ (2 : ℕ)) :=
            Finset.le_sup (f := fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ (2 : ℕ)) (Finset.mem_univ g)
          exact_mod_cast hs
        exact h1.trans hg_sup
      have hQminus_props : ∀ g : Fin (G m),
          (Q_minus g).PosDef ∧ ‖(Q_minus g)⁻¹‖ ≤ C4 ∧
            IsUnit (1 - Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g) := by
        intro g
        have hsymm : (Q_minus g)ᵀ = Q_minus g := by
          dsimp only [Q_minus, Q_cl]
          rw [Matrix.transpose_sub, hQhat_symm, Matrix.transpose_smul, Matrix.transpose_mul,
            Matrix.transpose_transpose]
        have hquad : ∀ v : Fin k → ℝ, (q_lo / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_minus g *ᵥ v) := by
          intro v
          have h1 := hQhat_quad v
          have h2 := abs_dotProduct_mulVec_le_frob (Q_cl g) v
          have h3 : ‖Q_cl g‖ * (v ⬝ᵥ v) ≤ (q_lo / 4) * (v ⬝ᵥ v) :=
            mul_le_mul_of_nonneg_right ((hQcl_frob g).trans hAcl_good.le)
              (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
          have hsub : v ⬝ᵥ (Q_minus g *ᵥ v) = v ⬝ᵥ (Q_hat m ω *ᵥ v) - v ⬝ᵥ (Q_cl g *ᵥ v) := by
            dsimp only [Q_minus]; rw [Matrix.sub_mulVec, dotProduct_sub]
          rw [hsub]
          linarith [(abs_le.mp h2).2]
        obtain ⟨hpd, hinv, _⟩ := posDef_and_inv_frob_le_of_lower_quad hsymm
          (div_pos hq_lo (by norm_num)) hquad
        have hinv_b : ‖(Q_minus g)⁻¹‖ ≤ C4 := by dsimp only [C4]; refine hinv.trans_eq ?_; ring
        have hGminus_eq : (X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω =
            (n_tot m : ℝ) • Q_minus g := by
          dsimp only [Q_minus, Q_cl]
          rw [smul_sub, ← hXtX, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
        have huDel : IsUnit ((X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω) := by
          rw [hGminus_eq]; exact (hpd.smul hn0).isUnit
        have huH := (Ch04.result_4_21_leave_one_cluster_out hXrank (fun h => Yg m h ω) g).1.mpr huDel
        exact ⟨hpd, hinv_b, huH⟩
      let ehat_cl : ∀ g : Fin (G m), Fin (ng m g) → ℝ :=
        fun g => Ch04.ch04b_clusterResid (fun h => Xg m h ω) (fun h => Yg m h ω) g
      let etilde_cl : ∀ g : Fin (G m), Fin (ng m g) → ℝ :=
        fun g => Ch04.ch04b_locoError (fun h => Xg m h ω) (fun h => Yg m h ω) g
      let u_cr0 : Fin (G m) → EuclideanSpace ℝ (Fin k) := fun g =>
        WithLp.toLp 2 (((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g))
      let u_loco : Fin (G m) → EuclideanSpace ℝ (Fin k) := fun g =>
        WithLp.toLp 2 (((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ etilde_cl g))
      let d_u : Fin (G m) → EuclideanSpace ℝ (Fin k) := fun g => u_loco g - u_cr0 g
      have hdu_eq : ∀ g : Fin (G m),
          (d_u g).ofLp = (Q_minus g)⁻¹ *ᵥ (Q_cl g *ᵥ (u_cr0 g).ofLp) := by
        intro g
        obtain ⟨hQm_pd, _, huH⟩ := hQminus_props g
        have h457 := ((Ch04.result_4_21_leave_one_cluster_out hXrank (fun h => Yg m h ω) g).2 huH).1
        have hudetH : IsUnit (1 - Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp huH
        have hH_etilde : (1 - Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g) *ᵥ etilde_cl g = ehat_cl g := by
          dsimp only [etilde_cl, ehat_cl]
          rw [h457, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudetH, Matrix.one_mulVec]
        have huXtX : IsUnit ((X_st m ω)ᵀ * X_st m ω).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
        have hlhs : ((X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω) *ᵥ (u_loco g).ofLp =
            (Xg m g ω)ᵀ *ᵥ ehat_cl g := by
          dsimp only [u_loco]
          rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huXtX,
            Matrix.one_mulVec, ← hH_etilde, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
          congr 1
          dsimp only [Ch04.ch04b_clusterLevBlock, X_st]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
        have hrhs : ((X_st m ω)ᵀ * X_st m ω) *ᵥ (u_cr0 g).ofLp = (Xg m g ω)ᵀ *ᵥ ehat_cl g := by
          dsimp only [u_cr0]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huXtX, Matrix.one_mulVec]
        have hQm_mul : Q_minus g *ᵥ (u_loco g).ofLp = Q_hat m ω *ᵥ (u_cr0 g).ofLp := by
          have h1 : (n_tot m : ℝ) • (Q_minus g *ᵥ (u_loco g).ofLp) =
              (n_tot m : ℝ) • (Q_hat m ω *ᵥ (u_cr0 g).ofLp) := by
            rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec]
            have ha : (n_tot m : ℝ) • Q_minus g =
                (X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω := by
              dsimp only [Q_minus, Q_cl]
              rw [smul_sub, ← hXtX, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
            rw [ha, ← hXtX, hlhs, hrhs]
          exact smul_right_injective _ hn0.ne' h1
        have hQm_sub : Q_minus g *ᵥ (d_u g).ofLp = Q_cl g *ᵥ (u_cr0 g).ofLp := by
          dsimp only [d_u]
          change Q_minus g *ᵥ ((u_loco g).ofLp - (u_cr0 g).ofLp) = _
          rw [Matrix.mulVec_sub, hQm_mul]
          dsimp only [Q_minus]
          rw [Matrix.sub_mulVec, sub_sub_cancel]
        have huQm : IsUnit (Q_minus g).det := (Matrix.isUnit_iff_isUnit_det _).mp hQm_pd.isUnit
        rw [← hQm_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huQm, Matrix.one_mulVec]
      have hdu_norm : ∀ g : Fin (G m), ‖d_u g‖ ≤ (C4 * max_Acl_div_n m ω) * ‖u_cr0 g‖ := by
        intro g
        have hd_lp : d_u g = WithLp.toLp 2 ((Q_minus g)⁻¹ *ᵥ (Q_cl g *ᵥ (u_cr0 g).ofLp)) :=
          congr_arg (WithLp.toLp 2) (hdu_eq g)
        rw [hd_lp]
        calc ‖WithLp.toLp 2 ((Q_minus g)⁻¹ *ᵥ (Q_cl g *ᵥ (u_cr0 g).ofLp))‖
            ≤ ‖(Q_minus g)⁻¹‖ * ‖WithLp.toLp 2 (Q_cl g *ᵥ (u_cr0 g).ofLp)‖ :=
              frob_mulVec_le _ _
          _ ≤ ‖(Q_minus g)⁻¹‖ * (‖Q_cl g‖ * ‖u_cr0 g‖) :=
              mul_le_mul_of_nonneg_left (frob_mulVec_le _ _) (norm_nonneg _)
          _ ≤ C4 * (max_Acl_div_n m ω * ‖u_cr0 g‖) := by
              refine mul_le_mul (hQminus_props g).2.1
                (mul_le_mul_of_nonneg_right (hQcl_frob g) (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
              dsimp only [C4]; positivity
          _ = (C4 * max_Acl_div_n m ω) * ‖u_cr0 g‖ := by ring
      have hGsym : (((X_st m ω)ᵀ * X_st m ω)⁻¹)ᵀ = ((X_st m ω)ᵀ * X_st m ω)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hCR0_outer : Vhat_CR0 m ω =
          ∑ g : Fin (G m), Matrix.vecMulVec (u_cr0 g).ofLp (u_cr0 g).ofLp := by
        dsimp only [Vhat_CR0, Ch04.ch04b_clusterOmegaHat, u_cr0, ehat_cl]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        set s_v := (Xg m g ω)ᵀ *ᵥ Ch04.ch04b_clusterResid (fun h => Xg m h ω) (fun h => Yg m h ω) g
        set Ginv := ((X_st m ω)ᵀ * X_st m ω)⁻¹
        have hGt : Ginvᵀ = Ginv := hGsym
        calc Ginv * Matrix.vecMulVec s_v s_v * Ginv
            = Ginv * Matrix.vecMulVec s_v s_v * Ginvᵀ := by rw [hGt]
          _ = Matrix.vecMulVec (Ginv *ᵥ s_v) (Ginv *ᵥ s_v) := by
              ext a b
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
                Matrix.mulVec, dotProduct]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hCR3_outer : Vhat_CR3 m ω =
          ∑ g : Fin (G m), Matrix.vecMulVec (u_loco g).ofLp (u_loco g).ofLp := by
        dsimp only [Vhat_CR3, Ch04.ch04b_cr3, u_loco, etilde_cl, X_st]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        set M := ((Ch04.ch04b_clusterDesign fun h => Xg m h ω)ᵀ *
          Ch04.ch04b_clusterDesign fun h => Xg m h ω)⁻¹ * (Xg m g ω)ᵀ
        set w := Ch04.ch04b_locoError (fun h => Xg m h ω) (fun h => Yg m h ω) g
        have hMt : Mᵀ = Xg m g ω * ((Ch04.ch04b_clusterDesign fun h => Xg m h ω)ᵀ *
            Ch04.ch04b_clusterDesign fun h => Xg m h ω)⁻¹ := by
          dsimp only [M]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]; exact congr_arg _ hGsym
        have hmul : ((Ch04.ch04b_clusterDesign fun h => Xg m h ω)ᵀ *
            Ch04.ch04b_clusterDesign fun h => Xg m h ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ w) = M *ᵥ w := by
          dsimp only [M]; rw [Matrix.mulVec_mulVec]
        rw [hmul]
        have hassoc : ((Ch04.ch04b_clusterDesign fun h => Xg m h ω)ᵀ *
            Ch04.ch04b_clusterDesign fun h => Xg m h ω)⁻¹ *
            ((Xg m g ω)ᵀ * Matrix.vecMulVec w w * Xg m g ω) *
            ((Ch04.ch04b_clusterDesign fun h => Xg m h ω)ᵀ *
              Ch04.ch04b_clusterDesign fun h => Xg m h ω)⁻¹ =
            M * Matrix.vecMulVec w w * Mᵀ := by
          rw [hMt]; dsimp only [M]; simp only [Matrix.mul_assoc]
        rw [hassoc]
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hsum_ucr0_sq : (n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ ^ 2 ≤ V0_max := by
        have hu_le : ∀ g : Fin (G m), ‖u_cr0 g‖ ≤ C2 * (n_tot m : ℝ)⁻¹ *
            ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ := by
          intro g
          dsimp only [u_cr0]
          rw [hXtX, Ch07.matrix_smul_inv hn0.ne', Matrix.smul_mulVec]
          have hv : WithLp.toLp 2 ((n_tot m : ℝ)⁻¹ • ((Q_hat m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g))) =
              (n_tot m : ℝ)⁻¹ • WithLp.toLp 2 ((Q_hat m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g)) := by
            ext a; simp
          rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
          have h1 := frob_mulVec_le (Q_hat m ω)⁻¹ ((Xg m g ω)ᵀ *ᵥ ehat_cl g)
          have hQinv_b : ‖(Q_hat m ω)⁻¹‖ ≤ C2 := by dsimp only [C2]; refine hQhat_inv_le.trans_eq ?_; ring
          calc (n_tot m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Q_hat m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g))‖
              ≤ (n_tot m : ℝ)⁻¹ * (C2 * ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖) :=
                mul_le_mul_of_nonneg_left
                  (h1.trans (mul_le_mul_of_nonneg_right hQinv_b (norm_nonneg _)))
                  (inv_nonneg.mpr hn0.le)
            _ = C2 * (n_tot m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ := by ring
        have hsum_ehat_sq : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
            ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ ^ 2 = (Ω_hat_norm m ω).trace := by
          dsimp only [Ω_hat_norm, Ch04.ch04b_clusterOmegaHat, ehat_cl]
          rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq]
        have htr_Ωhat_le : (Ω_hat_norm m ω).trace ≤ (k : ℝ) * (lam_hi + 1) + 1 := by
          have hdiag_diff : ∀ a : Fin k, Ω_hat_norm m ω a a - Ω_pop m a a ≤ 1 := fun a => by
            have h1 : |Ω_hat_norm m ω a a - Ω_pop m a a| ≤ ‖Ω_hat_norm m ω - Ω_pop m‖ := by
              have hsq : |Ω_hat_norm m ω a a - Ω_pop m a a| ^ 2 ≤ ‖Ω_hat_norm m ω - Ω_pop m‖ ^ 2 := by
                rw [matrix_frobenius_norm_sq]
                have ha := Finset.single_le_sum
                  (f := fun a' : Fin k => ∑ b' : Fin k, ‖(Ω_hat_norm m ω - Ω_pop m) a' b'‖ ^ 2)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
                have hb := Finset.single_le_sum
                  (f := fun b' : Fin k => ‖(Ω_hat_norm m ω - Ω_pop m) a b'‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
                simpa [Matrix.sub_apply, Real.norm_eq_abs] using hb.trans ha
              nlinarith [norm_nonneg (Ω_hat_norm m ω - Ω_pop m)]
            linarith [le_abs_self (Ω_hat_norm m ω a a - Ω_pop m a a), hΩ_good]
          have hdiag_pop : ∀ a : Fin k, Ω_pop m a a ≤ lam_hi :=
            fun a => diag_le_of_le_smul_one (hΩ_lu m).2 a
          calc (Ω_hat_norm m ω).trace = ∑ a : Fin k, Ω_hat_norm m ω a a := rfl
            _ ≤ ∑ _a : Fin k, (lam_hi + 1) :=
                Finset.sum_le_sum fun a _ => by linarith [hdiag_diff a, hdiag_pop a]
            _ = (k : ℝ) * (lam_hi + 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (k : ℝ) * (lam_hi + 1) + 1 := by linarith
        calc (n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ ^ 2
            ≤ (n_tot m : ℝ) * ∑ g : Fin (G m),
                (C2 * (n_tot m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hu_le g) 2) hn0.le
          _ = C2 ^ 2 * ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
                ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ ^ 2) := by
              simp_rw [mul_pow, ← Finset.mul_sum]
              field_simp [hn0.ne']
          _ ≤ C2 ^ 2 * ((k : ℝ) * (lam_hi + 1) + 1) := by
              rw [hsum_ehat_sq]
              exact mul_le_mul_of_nonneg_left htr_Ωhat_le (sq_nonneg C2)
          _ ≤ V0_max := by dsimp only [V0_max]; linarith
      have hsum_du_sq : (n_tot m : ℝ) * ∑ g : Fin (G m), ‖d_u g‖ ^ 2 ≤
          (C4 * max_Acl_div_n m ω) ^ 2 * V0_max := by
        calc (n_tot m : ℝ) * ∑ g : Fin (G m), ‖d_u g‖ ^ 2
            ≤ (n_tot m : ℝ) * ∑ g : Fin (G m), ((C4 * max_Acl_div_n m ω) * ‖u_cr0 g‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hdu_norm g) 2) hn0.le
          _ = (C4 * max_Acl_div_n m ω) ^ 2 * ((n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ ^ 2) := by
              simp_rw [mul_pow, ← Finset.mul_sum]; ring
          _ ≤ (C4 * max_Acl_div_n m ω) ^ 2 * V0_max :=
              mul_le_mul_of_nonneg_left hsum_ucr0_sq (sq_nonneg _)
      have hcr3_diff_le : ‖(n_tot m : ℝ) • (Vhat_CR3 m ω - Vhat_CR0 m ω)‖ ≤ bnd_cr3 m ω := by
        have hexp : Vhat_CR3 m ω - Vhat_CR0 m ω =
            ∑ g : Fin (G m),
              (Matrix.vecMulVec (u_cr0 g).ofLp (d_u g).ofLp +
                Matrix.vecMulVec (d_u g).ofLp (u_cr0 g).ofLp +
                Matrix.vecMulVec (d_u g).ofLp (d_u g).ofLp) := by
          rw [hCR3_outer, hCR0_outer, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hu_add : u_loco g = u_cr0 g + d_u g := by dsimp only [d_u]; abel
          rw [hu_add]
          ext a b
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, PiLp.add_apply]
          ring
        rw [hexp, norm_smul, Real.norm_of_nonneg hn0.le]
        have hcs : (n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ * ‖d_u g‖ ≤
            (C4 * max_Acl_div_n m ω) * V0_max := by
          calc (n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ * ‖d_u g‖
              ≤ (n_tot m : ℝ) * ∑ g : Fin (G m),
                  ‖u_cr0 g‖ * ((C4 * max_Acl_div_n m ω) * ‖u_cr0 g‖) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun g _ =>
                    mul_le_mul_of_nonneg_left (hdu_norm g) (norm_nonneg _)) hn0.le
            _ = (C4 * max_Acl_div_n m ω) * ((n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ ^ 2) := by
                have hpt : ∀ g, ‖u_cr0 g‖ * ((C4 * max_Acl_div_n m ω) * ‖u_cr0 g‖) =
                    (C4 * max_Acl_div_n m ω) * ‖u_cr0 g‖ ^ 2 := fun _ => by ring
                simp_rw [hpt, ← Finset.mul_sum]; ring
            _ ≤ (C4 * max_Acl_div_n m ω) * V0_max :=
                mul_le_mul_of_nonneg_left hsum_ucr0_sq
                  (mul_nonneg (by dsimp only [C4]; positivity)
                    (mul_nonneg (inv_nonneg.mpr hn0.le) (NNReal.coe_nonneg _)))
        calc (n_tot m : ℝ) * ‖∑ g : Fin (G m), _‖
            ≤ (n_tot m : ℝ) * ∑ g : Fin (G m), (2 * (‖u_cr0 g‖ * ‖d_u g‖) + ‖d_u g‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun g _ => ?_)) hn0.le
              have ht1 := norm_add_le
                (Matrix.vecMulVec (u_cr0 g).ofLp (d_u g).ofLp +
                  Matrix.vecMulVec (d_u g).ofLp (u_cr0 g).ofLp)
                (Matrix.vecMulVec (d_u g).ofLp (d_u g).ofLp)
              have ht2 := norm_add_le
                (Matrix.vecMulVec (u_cr0 g).ofLp (d_u g).ofLp)
                (Matrix.vecMulVec (d_u g).ofLp (u_cr0 g).ofLp)
              rw [frobenius_norm_vecMulVec_cl (d_u g) (d_u g)] at ht1
              rw [frobenius_norm_vecMulVec_cl (u_cr0 g) (d_u g),
                frobenius_norm_vecMulVec_cl (d_u g) (u_cr0 g)] at ht2
              linarith [sq (‖d_u g‖)]
          _ = 2 * ((n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ * ‖d_u g‖) +
                ((n_tot m : ℝ) * ∑ g : Fin (G m), ‖d_u g‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          _ ≤ 2 * ((C4 * max_Acl_div_n m ω) * V0_max) + (C4 * max_Acl_div_n m ω) ^ 2 * V0_max :=
              add_le_add (mul_le_mul_of_nonneg_left hcs zero_le_two) hsum_du_sq
          _ = bnd_cr3 m ω := by dsimp only [bnd_cr3]; ring
      have hjack_diff_le : ‖(n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR3 m ω)‖ ≤ bnd_jack m ω := by
        have hid_jack := (jackknife_cr3_identity hG1 hXrank (fun h => Yg m h ω)
          (fun g => (hQminus_props g).2.2)).1
        let ξ_bar : Fin k → ℝ :=
          (G m : ℝ)⁻¹ • ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ etilde_cl g
        let v_xi : Fin k → ℝ := ((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ ξ_bar
        have hjack_sub : Vhat_jack m ω - Vhat_CR3 m ω =
            -((G m : ℝ)⁻¹ • Vhat_CR3 m ω) - ((G m : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi := by
          dsimp only [Vhat_jack, Vhat_CR3, β_loco]
          rw [hid_jack]
          ext a b
          dsimp only [v_xi, ξ_bar, etilde_cl, X_st]
          simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [hG0.ne']; ring
        have hsum_ucr0_zero : ∑ g : Fin (G m), u_cr0 g = 0 := by
          have h32 := Ch03.theorem_3_2 hXpd (Y_st m ω)
          have hsum_ehat : ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ ehat_cl g = 0 := by
            have heq : (X_st m ω)ᵀ *ᵥ (Y_st m ω - X_st m ω *ᵥ Ch03.olsCoef (X_st m ω) (Y_st m ω)) =
                ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ ehat_cl g := by
              ext a
              simp only [X_st, Y_st, ehat_cl, Ch04.ch04b_clusterResid,
                Ch04.ch04b_clusterDesign, Ch04.ch04b_clusterVec, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply, Pi.sub_apply]
              exact Fintype.sum_sigma (f := fun p : Σ g : Fin (G m), Fin (ng m g) =>
                Xg m p.1 ω p.2 a *
                  (Yg m p.1 ω p.2 -
                    ∑ b : Fin k, Xg m p.1 ω p.2 b *
                      Ch03.olsCoef (Ch04.ch04b_clusterDesign fun h => Xg m h ω)
                        (Ch04.ch04b_clusterVec fun h => Yg m h ω) b))
            rw [← heq, h32]
          ext a
          have hv : (∑ g : Fin (G m), (u_cr0 g).ofLp) =
              ((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ ∑ g : Fin (G m), (Xg m g ω)ᵀ *ᵥ ehat_cl g := by
            dsimp only [u_cr0]; rw [Matrix.mulVec_sum]
          have ha := congr_fun hv a
          rw [hsum_ehat, Matrix.mulVec_zero] at ha
          simpa [Finset.sum_apply] using ha
        have hvxi_eq : WithLp.toLp 2 v_xi = (G m : ℝ)⁻¹ • ∑ g : Fin (G m), d_u g := by
          have hsum_uloco : ∑ g : Fin (G m), u_loco g = ∑ g : Fin (G m), d_u g := by
            dsimp only [d_u]
            rw [Finset.sum_sub_distrib, hsum_ucr0_zero, sub_zero]
          ext a
          have hv : v_xi = (G m : ℝ)⁻¹ • ∑ g : Fin (G m), (u_loco g).ofLp := by
            dsimp only [v_xi, ξ_bar, u_loco]
            rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
          have ha := congr_fun hv a
          have hl := congr_fun (congr_arg WithLp.ofLp hsum_uloco) a
          have hl' : ∑ c : Fin (G m), (u_loco c).ofLp a = (∑ g : Fin (G m), d_u g).ofLp a := by
            simpa [Finset.sum_apply] using hl
          simp only [PiLp.smul_apply, Pi.smul_apply, Finset.sum_apply] at ha ⊢
          rw [ha, hl']
        have hvxi_sq : ((G m : ℝ) - 1) * ‖WithLp.toLp 2 v_xi‖ ^ 2 ≤
            ∑ g : Fin (G m), ‖d_u g‖ ^ 2 := by
          have hG_sq : (G m : ℝ) * ‖WithLp.toLp 2 v_xi‖ ^ 2 ≤ ∑ g : Fin (G m), ‖d_u g‖ ^ 2 := by
            have h0 : ‖ch10j_jackknifeMean d_u‖ ^ 2 * (G m : ℝ) ≤ ∑ g : Fin (G m), ‖d_u g‖ ^ 2 := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (G m)))
                (fun _ => (1 : ℝ)) (fun g => ‖d_u g‖)
              simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one] at hcs
              have hnorm_sum : ‖∑ g : Fin (G m), d_u g‖ ^ 2 ≤ (∑ g : Fin (G m), ‖d_u g‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
              dsimp only [ch10j_jackknifeMean]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG0.le), mul_pow]
              calc ((G m : ℝ)⁻¹ ^ 2 * ‖∑ g : Fin (G m), d_u g‖ ^ 2) * (G m : ℝ)
                  = (G m : ℝ)⁻¹ * ‖∑ g : Fin (G m), d_u g‖ ^ 2 := by field_simp [hG0.ne']
                _ ≤ (G m : ℝ)⁻¹ * ((G m : ℝ) * ∑ g : Fin (G m), ‖d_u g‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left (hnorm_sum.trans hcs) (inv_nonneg.mpr hG0.le)
                _ = ∑ g : Fin (G m), ‖d_u g‖ ^ 2 := inv_mul_cancel_left₀ hG0.ne' _
            have hjm : WithLp.toLp 2 v_xi = ch10j_jackknifeMean d_u := hvxi_eq
            rw [hjm, mul_comm]
            exact h0
          linarith [sq_nonneg ‖WithLp.toLp 2 v_xi‖]
        have hn_cr3_frob : ‖(n_tot m : ℝ) • Vhat_CR3 m ω‖ ≤ V0_max + bnd_cr3 m ω := by
          have hn_cr0_frob : ‖(n_tot m : ℝ) • Vhat_CR0 m ω‖ ≤ V0_max := by
            rw [hCR0_outer, norm_smul, Real.norm_of_nonneg hn0.le]
            refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn0.le).trans ?_
            have hpt : ∀ g, ‖Matrix.vecMulVec (u_cr0 g).ofLp (u_cr0 g).ofLp‖ = ‖u_cr0 g‖ ^ 2 :=
              fun g => by rw [frobenius_norm_vecMulVec_cl, sq]
            simp_rw [hpt]
            exact hsum_ucr0_sq
          have htri := norm_add_le ((n_tot m : ℝ) • Vhat_CR0 m ω)
            ((n_tot m : ℝ) • (Vhat_CR3 m ω - Vhat_CR0 m ω))
          rw [← smul_add, add_sub_cancel] at htri
          linarith [hcr3_diff_le]
        rw [hjack_sub, smul_sub, smul_neg]
        have htri := norm_sub_le (-((n_tot m : ℝ) • ((G m : ℝ)⁻¹ • Vhat_CR3 m ω)))
          ((n_tot m : ℝ) • (((G m : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi))
        have ht1_eq : ‖-((n_tot m : ℝ) • ((G m : ℝ)⁻¹ • Vhat_CR3 m ω))‖ =
            (G m : ℝ)⁻¹ * ‖(n_tot m : ℝ) • Vhat_CR3 m ω‖ := by
          rw [norm_neg, smul_comm (n_tot m : ℝ) (G m : ℝ)⁻¹, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hG0.le)]
        rw [ht1_eq] at htri
        have hG1_nn : 0 ≤ (G m : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hG1)
        have hterm2 : ‖(n_tot m : ℝ) • (((G m : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi)‖ ≤
            C4 ^ 2 * (max_Acl_div_n m ω) ^ 2 * V0_max := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hn0.le, Real.norm_of_nonneg hG1_nn]
          have hvmv : ‖Matrix.vecMulVec v_xi v_xi‖ = ‖WithLp.toLp 2 v_xi‖ ^ 2 := by
            simpa [sq] using frobenius_norm_vecMulVec_cl (WithLp.toLp 2 v_xi) (WithLp.toLp 2 v_xi)
          rw [hvmv]
          calc (n_tot m : ℝ) * (((G m : ℝ) - 1) * ‖WithLp.toLp 2 v_xi‖ ^ 2)
              ≤ (n_tot m : ℝ) * ∑ g : Fin (G m), ‖d_u g‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hvxi_sq hn0.le
            _ ≤ (C4 * max_Acl_div_n m ω) ^ 2 * V0_max := hsum_du_sq
            _ = C4 ^ 2 * (max_Acl_div_n m ω) ^ 2 * V0_max := by ring
        have hterm1 : (G m : ℝ)⁻¹ * ‖(n_tot m : ℝ) • Vhat_CR3 m ω‖ ≤
            (G m : ℝ)⁻¹ * (V0_max + bnd_cr3 m ω) :=
          mul_le_mul_of_nonneg_left hn_cr3_frob (inv_nonneg.mpr hG0.le)
        refine htri.trans ?_
        dsimp only [bnd_jack]
        linarith
      exact ⟨hcr3_diff_le, hjack_diff_le⟩
  exact h0

private lemma cluster_cr3_and_jack_wlln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} (hG_top : Tendsto G atTop atTop)
    {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    {β : Fin k → ℝ} {q_lo lam_lo lam_hi : ℝ}
    (hq_lo : 0 < q_lo) (_hlam_lo : 0 < lam_lo) (_hlam_hi : lam_lo ≤ lam_hi) :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
      fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
    let Vhat_CR0 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      ((X_st m ω)ᵀ * X_st m ω)⁻¹ *
        Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω) *
        ((X_st m ω)ᵀ * X_st m ω)⁻¹
    let Vhat_CR3 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      Ch04.ch04b_cr3 (fun g => Xg m g ω) (fun g => Yg m g ω)
    let β_loco : ∀ m : ℕ, Ω → Fin (G m) → EuclideanSpace ℝ (Fin k) := fun m ω g =>
      WithLp.toLp 2 (Ch04.ch04b_locoCoef (fun h => Xg m h ω) (fun h => Yg m h ω) g)
    let Vhat_jack : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω => ch10j_jackknifeVar (β_loco m ω)
    let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
    let max_Acl_div_n : ℕ → Ω → ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ * ((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ)
    let Ω_hat_norm : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)
    TendstoInMeasure P max_Acl_div_n atTop (fun _ => (0 : ℝ)) →
    TendstoInMeasure P (fun (m : ℕ) ω => Q_hat m ω - Q_pop m) atTop (fun _ => 0) →
    (∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v)) →
    (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
      Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
    TendstoInMeasure P (fun (m : ℕ) ω => Ω_hat_norm m ω - Ω_pop m) atTop (fun _ => 0) →
    TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_CR3 m ω - Vhat_CR0 m ω))
      atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR3 m ω))
      atTop (fun _ => 0) := by
  intro n_tot Q_pop Ω_pop X_st Vhat_CR0 Vhat_CR3 β_loco Vhat_jack Q_hat max_Acl_div_n
    Ω_hat_norm hmax_Acl_inm hQhat_diff_inm hQpop_quad_lo hΩ_lu hΩhat_diff_inm
  have hn_CR3_and_jack :
      TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_CR3 m ω - Vhat_CR0 m ω))
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR3 m ω))
        atTop (fun _ => 0) := by
    let C4 : ℝ := 4 * Real.sqrt k / q_lo
    let C2 : ℝ := 2 * Real.sqrt k / q_lo
    let V0_max : ℝ := C2 ^ 2 * ((k : ℝ) * (lam_hi + 1) + 1) + 1
    let bnd_cr3 : ℕ → Ω → ℝ := fun m ω =>
      (2 * C4 * max_Acl_div_n m ω + C4 ^ 2 * (max_Acl_div_n m ω) ^ 2) * V0_max
    let bnd_jack : ℕ → Ω → ℝ := fun m ω =>
      (G m : ℝ)⁻¹ * (V0_max + bnd_cr3 m ω) + C4 ^ 2 * (max_Acl_div_n m ω) ^ 2 * V0_max
    have hbnd_cr3_inm : TendstoInMeasure P bnd_cr3 atTop (fun _ => (0 : ℝ)) := by
      let φ : ℝ → ℝ := fun x => (2 * C4 * x + C4 ^ 2 * x ^ 2) * V0_max
      have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
      have hm := Ch06.theorem_6_6 hφ_cont.continuousAt hmax_Acl_inm
      have h0 : φ 0 = 0 := by simp [φ]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    have hGinv_inm : TendstoInMeasure P (fun (m : ℕ) (_ : Ω) => (G m : ℝ)⁻¹)
        atTop (fun _ => (0 : ℝ)) := by
      have hlim : Tendsto (fun m : ℕ => (G m : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hG_top)
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with m hm
      rw [Real.dist_eq, sub_zero] at hm
      have hempty : {ω : Ω | ε ≤ ‖(G m : ℝ)⁻¹ - 0‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_empty_iff_false, iff_false, not_le]
        rwa [Real.norm_eq_abs]
      rw [hempty, measure_empty]
    have hbnd_jack_inm : TendstoInMeasure P bnd_jack atTop (fun _ => (0 : ℝ)) := by
      let φ : (ℝ × ℝ) × ℝ → ℝ := fun p =>
        p.1.1 * (V0_max + p.1.2) + C4 ^ 2 * p.2 ^ 2 * V0_max
      have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
      have hm := Ch06.theorem_6_6 hφ_cont.continuousAt
        (tendstoInMeasure_prodMk_const (tendstoInMeasure_prodMk_const hGinv_inm hbnd_cr3_inm)
          hmax_Acl_inm)
      have h0 : φ ((0, 0), 0) = 0 := by simp [φ]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    have hboth_bound : ∀ {m : ℕ} (hG1 : 1 ≤ G m) {ω : Ω},
        ‖Q_hat m ω - Q_pop m‖ < q_lo / 2 →
        max_Acl_div_n m ω < q_lo / 4 →
        ‖Ω_hat_norm m ω - Ω_pop m‖ < 1 →
        ‖(n_tot m : ℝ) • (Vhat_CR3 m ω - Vhat_CR0 m ω)‖ ≤ bnd_cr3 m ω ∧
          ‖(n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR3 m ω)‖ ≤ bnd_jack m ω :=
      fun {m} hG1 {ω} hQ_g hA_g hΩ_g =>
        cluster_cr3_jack_pointwise_bound hn_pos (Yg := Yg) (β := β) hq_lo hG1 (ω := ω)
          hQpop_quad_lo hΩ_lu hQ_g hA_g hΩ_g
    -- Prove both `TendstoInMeasure` goals from `hboth_bound`.
    have hG1_ev : ∀ᶠ m in atTop, 1 ≤ G m := hG_top.eventually (eventually_ge_atTop 1)
    have hpQ := (tendstoInMeasure_iff_norm.mp hQhat_diff_inm) (q_lo / 2) (half_pos hq_lo)
    have hpA := (tendstoInMeasure_iff_norm.mp hmax_Acl_inm) (q_lo / 4) (div_pos hq_lo (by norm_num))
    have hpΩ := (tendstoInMeasure_iff_norm.mp hΩhat_diff_inm) 1 zero_lt_one
    refine ⟨?_, ?_⟩
    · rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hpB := (tendstoInMeasure_iff_norm.mp hbnd_cr3_inm) ε hε
      have hsum4 : Tendsto (fun m =>
          P {ω | q_lo / 2 ≤ ‖Q_hat m ω - Q_pop m - 0‖} +
          P {ω | q_lo / 4 ≤ ‖max_Acl_div_n m ω - 0‖} +
          P {ω | (1 : ℝ) ≤ ‖Ω_hat_norm m ω - Ω_pop m - 0‖} +
          P {ω | ε ≤ ‖bnd_cr3 m ω - 0‖}) atTop (𝓝 0) := by
        simpa using ((hpQ.add hpA).add hpΩ).add hpB
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum4
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hG1_ev] with m hG1
      refine (measure_mono fun ω hω => ?_).trans
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
      simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨⟨hQ_g, hA_g⟩, hΩ_g⟩, hB_g⟩ := hnot
      have hA_g' : max_Acl_div_n m ω < q_lo / 4 := by
        have hnn : 0 ≤ max_Acl_div_n m ω :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (NNReal.coe_nonneg _)
        rwa [Real.norm_of_nonneg hnn] at hA_g
      have hb_nn : 0 ≤ bnd_cr3 m ω := by
        dsimp only [bnd_cr3, C4, C2, V0_max]
        have : 0 ≤ (k : ℝ) * (lam_hi + 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
        have : 0 ≤ max_Acl_div_n m ω :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (NNReal.coe_nonneg _)
        positivity
      rw [Real.norm_of_nonneg hb_nn] at hB_g
      linarith [(hboth_bound hG1 hQ_g hA_g' hΩ_g).1]
    · rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hpB := (tendstoInMeasure_iff_norm.mp hbnd_jack_inm) ε hε
      have hsum4 : Tendsto (fun m =>
          P {ω | q_lo / 2 ≤ ‖Q_hat m ω - Q_pop m - 0‖} +
          P {ω | q_lo / 4 ≤ ‖max_Acl_div_n m ω - 0‖} +
          P {ω | (1 : ℝ) ≤ ‖Ω_hat_norm m ω - Ω_pop m - 0‖} +
          P {ω | ε ≤ ‖bnd_jack m ω - 0‖}) atTop (𝓝 0) := by
        simpa using ((hpQ.add hpA).add hpΩ).add hpB
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum4
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hG1_ev] with m hG1
      refine (measure_mono fun ω hω => ?_).trans
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
      simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨⟨hQ_g, hA_g⟩, hΩ_g⟩, hB_g⟩ := hnot
      have hA_g' : max_Acl_div_n m ω < q_lo / 4 := by
        have hnn : 0 ≤ max_Acl_div_n m ω :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (NNReal.coe_nonneg _)
        rwa [Real.norm_of_nonneg hnn] at hA_g
      have hb_nn : 0 ≤ bnd_jack m ω := by
        dsimp only [bnd_jack, bnd_cr3, C4, C2, V0_max]
        have : 0 ≤ (k : ℝ) * (lam_hi + 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
        have : 0 ≤ max_Acl_div_n m ω :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (NNReal.coe_nonneg _)
        positivity
      rw [Real.norm_of_nonneg hb_nn] at hB_g
      linarith [(hboth_bound hG1 hQ_g hA_g' hΩ_g).2]
  exact hn_CR3_and_jack

private lemma norm_sandwich_inm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n_tot : ℕ → ℕ} (hn_pos : ∀ m : ℕ, 1 ≤ n_tot m)
    {d_dim : ℕ} {W : ℕ → Matrix (Fin d_dim) (Fin d_dim) ℝ}
    {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ m, ‖W m‖ ^ 2 ≤ C_W * (n_tot m : ℝ))
    {D : ℕ → Ω → Matrix (Fin d_dim) (Fin d_dim) ℝ}
    (hD : TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • D m ω) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun (m : ℕ) ω => W m * D m ω * W m) atTop (fun _ => 0) := by
  let bnd_D : ℕ → Ω → ℝ := fun m ω => (C_W + 1) * ‖(n_tot m : ℝ) • D m ω‖
  have hbnd_inm : TendstoInMeasure P bnd_D atTop (fun _ => (0 : ℝ)) := by
    have hnD := Ch06.theorem_6_6 continuous_norm.continuousAt hD
    simpa [mul_zero] using Ch06.theorem_6_6 (continuous_const.mul continuous_id).continuousAt hnD
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hp := (tendstoInMeasure_iff_norm.mp hbnd_inm) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => zero_le) fun m => measure_mono fun ω hω => ?_
  have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  have h1 : ‖W m * D m ω * W m‖ ≤ (C_W + 1) * ‖(n_tot m : ℝ) • D m ω‖ := by
    calc ‖W m * D m ω * W m‖
        ≤ ‖W m * D m ω‖ * ‖W m‖ := norm_mul_le _ _
      _ ≤ (‖W m‖ * ‖D m ω‖) * ‖W m‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖W m‖ ^ 2 * (n_tot m : ℝ)⁻¹) * ((n_tot m : ℝ) * ‖D m ω‖) := by
          field_simp [hn0.ne']
      _ ≤ ((C_W * (n_tot m : ℝ)) * (n_tot m : ℝ)⁻¹) * ‖(n_tot m : ℝ) • D m ω‖ := by
          rw [norm_smul, Real.norm_of_nonneg hn0.le]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hW m) (inv_nonneg.mpr hn0.le))
            (mul_nonneg hn0.le (norm_nonneg _))
      _ = C_W * ‖(n_tot m : ℝ) • D m ω‖ := by rw [mul_inv_cancel_right₀ hn0.ne']
      _ ≤ (C_W + 1) * ‖(n_tot m : ℝ) • D m ω‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
  exact hω.trans h1

private lemma cluster_delta_lin_wlln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} (hG_top : Tendsto G atTop atTop)
    {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    {β : Fin k → ℝ} {q_lo lam_lo lam_hi : ℝ}
    (hq_lo : 0 < q_lo) (_hlam_lo : 0 < lam_lo) (_hlam_hi : lam_lo ≤ lam_hi)
    {q : ℕ} {r_map : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU_open : IsOpen U) (hβ_mem : WithLp.toLp 2 β ∈ U)
    (hr_c1 : ContDiffOn ℝ 1 r_map U) :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
      fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
    let Y_st : ∀ m : ℕ, Ω → (Σ g : Fin (G m), Fin (ng m g)) → ℝ :=
      fun m ω => Ch04.ch04b_clusterVec (fun g => Yg m g ω)
    let β_loco : ∀ m : ℕ, Ω → Fin (G m) → EuclideanSpace ℝ (Fin k) := fun m ω g =>
      WithLp.toLp 2 (Ch04.ch04b_locoCoef (fun h => Xg m h ω) (fun h => Yg m h ω) g)
    let Vhat_jack : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω => ch10j_jackknifeVar (β_loco m ω)
    let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
    let max_Acl_div_n : ℕ → Ω → ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ * ((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ)
    let Ω_hat_norm : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)
    let R₀ : Matrix (Fin q) (Fin k) ℝ :=
      clmToMatrix (fderiv ℝ r_map (WithLp.toLp 2 β))
    Tendsto n_tot atTop atTop →
    TendstoInMeasure P max_Acl_div_n atTop (fun _ => (0 : ℝ)) →
    TendstoInMeasure P (fun (m : ℕ) ω => Q_hat m ω - Q_pop m) atTop (fun _ => 0) →
    (∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v)) →
    (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
      Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
    TendstoInMeasure P
      (fun (m : ℕ) ω => WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β)
      atTop (fun _ => 0) →
    TendstoInMeasure P (fun (m : ℕ) ω => Ω_hat_norm m ω - Ω_pop m) atTop (fun _ => 0) →
    TendstoInMeasure P
      (fun (m : ℕ) ω =>
        (n_tot m : ℝ) • (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) - R₀ * Vhat_jack m ω * R₀ᵀ))
      atTop (fun _ => 0) := by
  intro n_tot Q_pop Ω_pop X_st Y_st β_loco Vhat_jack Q_hat max_Acl_div_n Ω_hat_norm R₀
    hn_top hmax_Acl_inm hQhat_diff_inm hQpop_quad_lo hΩ_lu hβhat_diff_inm hΩhat_diff_inm
  have hfderiv_cont : ContinuousAt (fderiv ℝ r_map) (WithLp.toLp 2 β) :=
    (hr_c1.contDiffAt (hU_open.mem_nhds hβ_mem)).continuousAt_fderiv (by norm_num)
  have h0 : TendstoInMeasure P
      (fun (m : ℕ) ω =>
        (n_tot m : ℝ) • (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) - R₀ * Vhat_jack m ω * R₀ᵀ))
      atTop (fun _ => 0) := by
    let C4 : ℝ := 4 * Real.sqrt k / q_lo
    let C2 : ℝ := 2 * Real.sqrt k / q_lo
    let V0_max : ℝ := C2 ^ 2 * ((k : ℝ) * (lam_hi + 1) + 1) + 1
    let M_cr3 : ℝ := V0_max + ((2 * C4 * (q_lo / 4) + C4 ^ 2 * (q_lo / 4) ^ 2) * V0_max) + 1
    have hMcr3_pos : 0 < M_cr3 := by
      dsimp only [M_cr3, V0_max, C4, C2]
      have : 0 ≤ (k : ℝ) * (lam_hi + 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
      positivity
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    let ε_D : ℝ := min 1 (ε / (2 * (2 * ‖R₀‖ + 1) * M_cr3))
    have hεD_pos : 0 < ε_D := lt_min zero_lt_one
      (div_pos hε (mul_pos (mul_pos zero_lt_two (by positivity)) hMcr3_pos))
    have hεD_prod : (2 * ‖R₀‖ * ε_D + ε_D ^ 2) * M_cr3 < ε := by
      have h1 : ε_D ≤ 1 := min_le_left _ _
      have h2 : ε_D ≤ ε / (2 * (2 * ‖R₀‖ + 1) * M_cr3) := min_le_right _ _
      have hsq : ε_D ^ 2 ≤ ε_D := by nlinarith [hεD_pos]
      calc (2 * ‖R₀‖ * ε_D + ε_D ^ 2) * M_cr3
          ≤ (2 * ‖R₀‖ + 1) * ε_D * M_cr3 :=
            mul_le_mul_of_nonneg_right (by linarith) hMcr3_pos.le
        _ ≤ (2 * ‖R₀‖ + 1) * (ε / (2 * (2 * ‖R₀‖ + 1) * M_cr3)) * M_cr3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by positivity)) hMcr3_pos.le
        _ = ε / 2 := by
            have hne1 : 2 * ‖R₀‖ + 1 ≠ 0 := by positivity
            field_simp [hne1, hMcr3_pos.ne']
        _ < ε := half_lt_self hε
    have hdiff_nhds : ∀ᶠ u in 𝓝 (WithLp.toLp 2 β), DifferentiableAt ℝ r_map u := by
      filter_upwards [hU_open.mem_nhds hβ_mem] with u hu
      exact (hr_c1.contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)
    have hfderiv_nhds : ∀ᶠ u in 𝓝 (WithLp.toLp 2 β),
        ‖fderiv ℝ r_map u - fderiv ℝ r_map (WithLp.toLp 2 β)‖ < ε_D := by
      have hc := Metric.tendsto_nhds.mp hfderiv_cont ε_D hεD_pos
      filter_upwards [hc] with u hu
      rwa [dist_eq_norm] at hu
    obtain ⟨δ_b, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff_nhds.and hfderiv_nhds)
    have hG1_ev : ∀ᶠ m in atTop, 1 ≤ G m := hG_top.eventually (eventually_ge_atTop 1)
    obtain ⟨N_n, hNn⟩ := exists_nat_gt (M_cr3 / (δ_b / 2) ^ 2)
    have hn_large_ev : ∀ᶠ m in atTop, N_n ≤ n_tot m := hn_top.eventually (eventually_ge_atTop N_n)
    have hpQ := (tendstoInMeasure_iff_norm.mp hQhat_diff_inm) (q_lo / 2) (half_pos hq_lo)
    have hpA := (tendstoInMeasure_iff_norm.mp hmax_Acl_inm) (q_lo / 4) (div_pos hq_lo (by norm_num))
    have hpΩ := (tendstoInMeasure_iff_norm.mp hΩhat_diff_inm) 1 zero_lt_one
    have hpβ := (tendstoInMeasure_iff_norm.mp hβhat_diff_inm) (δ_b / 2) (half_pos hδ_pos)
    have hsum4 : Tendsto (fun m =>
        P {ω | q_lo / 2 ≤ ‖Q_hat m ω - Q_pop m - 0‖} +
        P {ω | q_lo / 4 ≤ ‖max_Acl_div_n m ω - 0‖} +
        P {ω | (1 : ℝ) ≤ ‖Ω_hat_norm m ω - Ω_pop m - 0‖} +
        P {ω | δ_b / 2 ≤ ‖WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β - 0‖})
        atTop (𝓝 0) := by
      simpa using ((hpQ.add hpA).add hpΩ).add hpβ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum4
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hG1_ev, hn_large_ev] with m hG1 hn_ge
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨⟨hQ_g, hA_g⟩, hΩ_g⟩, hβ_g⟩ := hnot
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    have hA_g' : max_Acl_div_n m ω < q_lo / 4 := by
      have hnn : 0 ≤ max_Acl_div_n m ω :=
        mul_nonneg (inv_nonneg.mpr hn0.le) (NNReal.coe_nonneg _)
      rwa [Real.norm_of_nonneg hnn] at hA_g
    have hQhat_symm : (Q_hat m ω)ᵀ = Q_hat m ω := by
      dsimp only [Q_hat]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hQhat_quad : ∀ v : Fin k → ℝ, (q_lo / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_hat m ω *ᵥ v) := by
      intro v
      have h1 := hQpop_quad_lo m v
      have h2 := abs_dotProduct_mulVec_le_frob (Q_hat m ω - Q_pop m) v
      rw [Matrix.sub_mulVec, dotProduct_sub] at h2
      have hnorm_le : ‖Q_hat m ω - Q_pop m‖ * (v ⬝ᵥ v) ≤ (q_lo / 2) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hQ_g.le (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
      linarith [(abs_le.mp h2).1]
    obtain ⟨hQhat_pd, hQhat_inv_le, _⟩ := posDef_and_inv_frob_le_of_lower_quad hQhat_symm
      (half_pos hq_lo) hQhat_quad
    have hXtX : (X_st m ω)ᵀ * X_st m ω = (n_tot m : ℝ) • Q_hat m ω := by
      dsimp only [Q_hat]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
    have hXpd : ((X_st m ω)ᵀ * X_st m ω).PosDef := by
      rw [hXtX]; exact hQhat_pd.smul hn0
    have hXrank : (X_st m ω).rank = k := by
      simpa [Fintype.card_fin] using (Ch03.posDef_transpose_mul_self_iff_rank (X_st m ω)).mp hXpd
    let Q_cl : Fin (G m) → Matrix (Fin k) (Fin k) ℝ := fun g =>
      (n_tot m : ℝ)⁻¹ • ((Xg m g ω)ᵀ * Xg m g ω)
    let Q_minus : Fin (G m) → Matrix (Fin k) (Fin k) ℝ := fun g => Q_hat m ω - Q_cl g
    have hQcl_frob : ∀ g : Fin (G m), ‖Q_cl g‖ ≤ max_Acl_div_n m ω := fun g => by
      dsimp only [Q_cl, max_Acl_div_n]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
      have ht : ‖(Xg m g ω)ᵀ‖ = ‖Xg m g ω‖ := matrix_frobenius_norm_transpose _
      have h1 : ‖(Xg m g ω)ᵀ * Xg m g ω‖ ≤ ‖Xg m g ω‖ ^ 2 := by
        calc ‖(Xg m g ω)ᵀ * Xg m g ω‖ ≤ ‖(Xg m g ω)ᵀ‖ * ‖Xg m g ω‖ := matrix_frob_mul_le _ _
          _ = ‖Xg m g ω‖ ^ 2 := by rw [ht, sq]
      have hg_sup : ‖Xg m g ω‖ ^ 2 ≤
          ((Finset.univ.sup fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ (2 : ℕ) : ℝ≥0) : ℝ) := by
        have hs : ‖Xg m g ω‖₊ ^ (2 : ℕ) ≤
            Finset.univ.sup (fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ (2 : ℕ)) :=
          Finset.le_sup (f := fun h : Fin (G m) => ‖Xg m h ω‖₊ ^ (2 : ℕ)) (Finset.mem_univ g)
        exact_mod_cast hs
      exact h1.trans hg_sup
    have hQminus_props : ∀ g : Fin (G m),
        (Q_minus g).PosDef ∧ ‖(Q_minus g)⁻¹‖ ≤ C4 ∧
          IsUnit (1 - Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g) := by
      intro g
      have hsymm : (Q_minus g)ᵀ = Q_minus g := by
        dsimp only [Q_minus, Q_cl]
        rw [Matrix.transpose_sub, hQhat_symm, Matrix.transpose_smul, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      have hquad : ∀ v : Fin k → ℝ, (q_lo / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_minus g *ᵥ v) := by
        intro v
        have h1 := hQhat_quad v
        have h2 := abs_dotProduct_mulVec_le_frob (Q_cl g) v
        have h3 : ‖Q_cl g‖ * (v ⬝ᵥ v) ≤ (q_lo / 4) * (v ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_right ((hQcl_frob g).trans hA_g'.le)
            (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a))
        have hsub : v ⬝ᵥ (Q_minus g *ᵥ v) = v ⬝ᵥ (Q_hat m ω *ᵥ v) - v ⬝ᵥ (Q_cl g *ᵥ v) := by
          dsimp only [Q_minus]; rw [Matrix.sub_mulVec, dotProduct_sub]
        rw [hsub]; linarith [(abs_le.mp h2).2]
      obtain ⟨hpd, hinv, _⟩ := posDef_and_inv_frob_le_of_lower_quad hsymm
        (div_pos hq_lo (by norm_num)) hquad
      have hinv_b : ‖(Q_minus g)⁻¹‖ ≤ C4 := by dsimp only [C4]; refine hinv.trans_eq ?_; ring
      have hGminus_eq : (X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω =
          (n_tot m : ℝ) • Q_minus g := by
        dsimp only [Q_minus, Q_cl]
        rw [smul_sub, ← hXtX, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      have huDel : IsUnit ((X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω) := by
        rw [hGminus_eq]; exact (hpd.smul hn0).isUnit
      exact ⟨hpd, hinv_b, (Ch04.result_4_21_leave_one_cluster_out hXrank (fun h => Yg m h ω) g).1.mpr huDel⟩
    set β_hat_lp : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω))
    have hsum_loco_sq : (n_tot m : ℝ) * ∑ g : Fin (G m), ‖β_loco m ω g - β_hat_lp‖ ^ 2 < M_cr3 := by
      let ehat_cl : ∀ g : Fin (G m), Fin (ng m g) → ℝ :=
        fun g => Ch04.ch04b_clusterResid (fun h => Xg m h ω) (fun h => Yg m h ω) g
      let u_cr0 : Fin (G m) → EuclideanSpace ℝ (Fin k) := fun g =>
        WithLp.toLp 2 (((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g))
      have hloco_norm : ∀ g : Fin (G m),
          ‖β_loco m ω g - β_hat_lp‖ ≤ (1 + C4 * (q_lo / 4)) * ‖u_cr0 g‖ := by
        intro g
        obtain ⟨hQm_pd, hQm_inv, huH⟩ := hQminus_props g
        obtain ⟨h457, h458, _⟩ := (Ch04.result_4_21_leave_one_cluster_out hXrank (fun h => Yg m h ω) g).2 huH
        have hudetH : IsUnit (1 - Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp huH
        have hH_etilde : (1 - Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g) *ᵥ
            Ch04.ch04b_locoError (fun h => Xg m h ω) (fun h => Yg m h ω) g = ehat_cl g := by
          dsimp only [ehat_cl]
          rw [h457, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudetH, Matrix.one_mulVec]
        let u_loco_g : EuclideanSpace ℝ (Fin k) :=
          WithLp.toLp 2 (((X_st m ω)ᵀ * X_st m ω)⁻¹ *ᵥ
            ((Xg m g ω)ᵀ *ᵥ Ch04.ch04b_locoError (fun h => Xg m h ω) (fun h => Yg m h ω) g))
        have hsub_eq : β_loco m ω g - β_hat_lp = -u_loco_g := by
          ext a
          have ha := congr_fun h458 a
          simp only [β_loco, β_hat_lp, u_loco_g, X_st, Y_st, PiLp.sub_apply, PiLp.neg_apply,
            ha, Pi.sub_apply]
          ring
        have huXtX : IsUnit ((X_st m ω)ᵀ * X_st m ω).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
        have hlhs : ((X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω) *ᵥ u_loco_g.ofLp =
            (Xg m g ω)ᵀ *ᵥ ehat_cl g := by
          dsimp only [u_loco_g]
          rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huXtX,
            Matrix.one_mulVec, ← hH_etilde, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
          congr 1
          dsimp only [Ch04.ch04b_clusterLevBlock, X_st]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
        have hrhs : ((X_st m ω)ᵀ * X_st m ω) *ᵥ (u_cr0 g).ofLp = (Xg m g ω)ᵀ *ᵥ ehat_cl g := by
          dsimp only [u_cr0]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huXtX, Matrix.one_mulVec]
        have hQm_mul : Q_minus g *ᵥ u_loco_g.ofLp = Q_hat m ω *ᵥ (u_cr0 g).ofLp := by
          have h1 : (n_tot m : ℝ) • (Q_minus g *ᵥ u_loco_g.ofLp) =
              (n_tot m : ℝ) • (Q_hat m ω *ᵥ (u_cr0 g).ofLp) := by
            rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec]
            have ha : (n_tot m : ℝ) • Q_minus g =
                (X_st m ω)ᵀ * X_st m ω - (Xg m g ω)ᵀ * Xg m g ω := by
              dsimp only [Q_minus, Q_cl]
              rw [smul_sub, ← hXtX, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
            rw [ha, ← hXtX, hlhs, hrhs]
          exact smul_right_injective _ hn0.ne' h1
        have hQm_sub : Q_minus g *ᵥ (u_loco_g - u_cr0 g).ofLp = Q_cl g *ᵥ (u_cr0 g).ofLp := by
          change Q_minus g *ᵥ (u_loco_g.ofLp - (u_cr0 g).ofLp) = _
          rw [Matrix.mulVec_sub, hQm_mul]
          dsimp only [Q_minus]; rw [Matrix.sub_mulVec, sub_sub_cancel]
        have huQm : IsUnit (Q_minus g).det := (Matrix.isUnit_iff_isUnit_det _).mp hQm_pd.isUnit
        have hd_eq : u_loco_g - u_cr0 g =
            WithLp.toLp 2 ((Q_minus g)⁻¹ *ᵥ (Q_cl g *ᵥ (u_cr0 g).ofLp)) := by
          apply WithLp.ofLp_injective 2
          change (u_loco_g - u_cr0 g).ofLp = _
          rw [← hQm_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huQm, Matrix.one_mulVec]
        have hd_le : ‖u_loco_g - u_cr0 g‖ ≤ C4 * (q_lo / 4) * ‖u_cr0 g‖ := by
          rw [hd_eq]
          calc ‖WithLp.toLp 2 ((Q_minus g)⁻¹ *ᵥ (Q_cl g *ᵥ (u_cr0 g).ofLp))‖
              ≤ ‖(Q_minus g)⁻¹‖ * (‖Q_cl g‖ * ‖u_cr0 g‖) :=
                (frob_mulVec_le _ _).trans
                  (mul_le_mul_of_nonneg_left (frob_mulVec_le _ _) (norm_nonneg _))
            _ ≤ C4 * ((q_lo / 4) * ‖u_cr0 g‖) :=
                mul_le_mul hQm_inv
                  (mul_le_mul_of_nonneg_right ((hQcl_frob g).trans hA_g'.le) (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by dsimp only [C4]; positivity)
            _ = C4 * (q_lo / 4) * ‖u_cr0 g‖ := by ring
        rw [hsub_eq, norm_neg]
        have htri := norm_add_le (u_cr0 g) (u_loco_g - u_cr0 g)
        rw [add_sub_cancel] at htri
        linarith
      have hsum_u0 : (n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ ^ 2 ≤ V0_max := by
        have hu_le : ∀ g : Fin (G m), ‖u_cr0 g‖ ≤ C2 * (n_tot m : ℝ)⁻¹ *
            ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ := by
          intro g
          dsimp only [u_cr0]
          rw [hXtX, Ch07.matrix_smul_inv hn0.ne', Matrix.smul_mulVec]
          have hv : WithLp.toLp 2 ((n_tot m : ℝ)⁻¹ • ((Q_hat m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g))) =
              (n_tot m : ℝ)⁻¹ • WithLp.toLp 2 ((Q_hat m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g)) := by
            ext a; simp
          rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
          have h1 := frob_mulVec_le (Q_hat m ω)⁻¹ ((Xg m g ω)ᵀ *ᵥ ehat_cl g)
          have hQinv_b : ‖(Q_hat m ω)⁻¹‖ ≤ C2 := by dsimp only [C2]; refine hQhat_inv_le.trans_eq ?_; ring
          calc (n_tot m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Q_hat m ω)⁻¹ *ᵥ ((Xg m g ω)ᵀ *ᵥ ehat_cl g))‖
              ≤ (n_tot m : ℝ)⁻¹ * (C2 * ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖) :=
                mul_le_mul_of_nonneg_left
                  (h1.trans (mul_le_mul_of_nonneg_right hQinv_b (norm_nonneg _)))
                  (inv_nonneg.mpr hn0.le)
            _ = C2 * (n_tot m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ := by ring
        have hsum_ehat_sq : (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
            ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ ^ 2 = (Ω_hat_norm m ω).trace := by
          dsimp only [Ω_hat_norm, Ch04.ch04b_clusterOmegaHat, ehat_cl]
          rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq]
        have htr_Ωhat_le : (Ω_hat_norm m ω).trace ≤ (k : ℝ) * (lam_hi + 1) + 1 := by
          have hdiag_diff : ∀ a : Fin k, Ω_hat_norm m ω a a - Ω_pop m a a ≤ 1 := fun a => by
            have h1 : |Ω_hat_norm m ω a a - Ω_pop m a a| ≤ ‖Ω_hat_norm m ω - Ω_pop m‖ := by
              have hsq : |Ω_hat_norm m ω a a - Ω_pop m a a| ^ 2 ≤ ‖Ω_hat_norm m ω - Ω_pop m‖ ^ 2 := by
                rw [matrix_frobenius_norm_sq]
                have ha := Finset.single_le_sum
                  (f := fun a' : Fin k => ∑ b' : Fin k, ‖(Ω_hat_norm m ω - Ω_pop m) a' b'‖ ^ 2)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
                have hb := Finset.single_le_sum
                  (f := fun b' : Fin k => ‖(Ω_hat_norm m ω - Ω_pop m) a b'‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
                simpa [Matrix.sub_apply, Real.norm_eq_abs] using hb.trans ha
              nlinarith [norm_nonneg (Ω_hat_norm m ω - Ω_pop m)]
            linarith [le_abs_self (Ω_hat_norm m ω a a - Ω_pop m a a), hΩ_g]
          have hdiag_pop : ∀ a : Fin k, Ω_pop m a a ≤ lam_hi :=
            fun a => diag_le_of_le_smul_one (hΩ_lu m).2 a
          calc (Ω_hat_norm m ω).trace = ∑ a : Fin k, Ω_hat_norm m ω a a := rfl
            _ ≤ ∑ _a : Fin k, (lam_hi + 1) :=
                Finset.sum_le_sum fun a _ => by linarith [hdiag_diff a, hdiag_pop a]
            _ = (k : ℝ) * (lam_hi + 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (k : ℝ) * (lam_hi + 1) + 1 := by linarith
        calc (n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ ^ 2
            ≤ (n_tot m : ℝ) * ∑ g : Fin (G m),
                (C2 * (n_tot m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hu_le g) 2) hn0.le
          _ = C2 ^ 2 * ((n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m),
                ‖WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ ehat_cl g)‖ ^ 2) := by
              simp_rw [mul_pow, ← Finset.mul_sum]; field_simp [hn0.ne']
          _ ≤ C2 ^ 2 * ((k : ℝ) * (lam_hi + 1) + 1) := by
              rw [hsum_ehat_sq]; exact mul_le_mul_of_nonneg_left htr_Ωhat_le (sq_nonneg C2)
          _ ≤ V0_max := by dsimp only [V0_max]; linarith
      calc (n_tot m : ℝ) * ∑ g : Fin (G m), ‖β_loco m ω g - β_hat_lp‖ ^ 2
          ≤ (n_tot m : ℝ) * ∑ g : Fin (G m), ((1 + C4 * (q_lo / 4)) * ‖u_cr0 g‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hloco_norm g) 2) hn0.le
        _ = (1 + C4 * (q_lo / 4)) ^ 2 * ((n_tot m : ℝ) * ∑ g : Fin (G m), ‖u_cr0 g‖ ^ 2) := by
            simp_rw [mul_pow, ← Finset.mul_sum]; ring
        _ ≤ (1 + C4 * (q_lo / 4)) ^ 2 * V0_max :=
            mul_le_mul_of_nonneg_left hsum_u0 (sq_nonneg _)
        _ < M_cr3 := by
            dsimp only [M_cr3]
            have : (1 + C4 * (q_lo / 4)) ^ 2 * V0_max =
                V0_max + (2 * C4 * (q_lo / 4) + C4 ^ 2 * (q_lo / 4) ^ 2) * V0_max := by ring
            linarith
    have hhat_ball : β_hat_lp ∈ Metric.ball (WithLp.toLp 2 β) δ_b := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hβ_g]
    have hloco_ball : ∀ g : Fin (G m), β_loco m ω g ∈ Metric.ball (WithLp.toLp 2 β) δ_b := by
      intro g
      have hg_sq : ‖β_loco m ω g - β_hat_lp‖ ^ 2 < (δ_b / 2) ^ 2 := by
        have hg_le : ‖β_loco m ω g - β_hat_lp‖ ^ 2 ≤
            ∑ h : Fin (G m), ‖β_loco m ω h - β_hat_lp‖ ^ 2 :=
          Finset.single_le_sum (f := fun h => ‖β_loco m ω h - β_hat_lp‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ g)
        have hn_gt : M_cr3 / (δ_b / 2) ^ 2 < (n_tot m : ℝ) :=
          lt_of_lt_of_le hNn (Nat.cast_le.mpr hn_ge)
        have hm1 : M_cr3 < (n_tot m : ℝ) * (δ_b / 2) ^ 2 :=
          (div_lt_iff₀ (sq_pos_of_pos (half_pos hδ_pos))).mp hn_gt
        have hm2 := (mul_le_mul_of_nonneg_left hg_le hn0.le).trans_lt (hsum_loco_sq.trans hm1)
        exact lt_of_mul_lt_mul_left hm2 hn0.le
      have hg_lt : ‖β_loco m ω g - β_hat_lp‖ < δ_b / 2 := by
        nlinarith [norm_nonneg (β_loco m ω g - β_hat_lp), half_pos hδ_pos]
      rw [Metric.mem_ball, dist_eq_norm]
      have htri := norm_add_le (β_loco m ω g - β_hat_lp) (β_hat_lp - WithLp.toLp 2 β)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlin := jackknife_linearization_bound_cl hG1 hεD_pos.le hhat_ball hloco_ball
      (fun u hu => (hball u hu).1) (fun u hu => (hball u hu).2.le)
    have hG_frac_le : ((G m : ℝ) - 1) / (G m : ℝ) ≤ 1 := by
      have hG0 : 0 < (G m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_one hG0]; linarith
    have hnorm_lt : ‖(n_tot m : ℝ) • (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) -
        R₀ * Vhat_jack m ω * R₀ᵀ)‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg hn0.le]
      calc (n_tot m : ℝ) * ‖ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) - R₀ * Vhat_jack m ω * R₀ᵀ‖
          ≤ (n_tot m : ℝ) * ((2 * ‖R₀‖ * ε_D + ε_D ^ 2) *
              ((((G m : ℝ) - 1) / (G m : ℝ)) * ∑ g : Fin (G m), ‖β_loco m ω g - β_hat_lp‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hlin hn0.le
        _ = (2 * ‖R₀‖ * ε_D + ε_D ^ 2) *
              ((((G m : ℝ) - 1) / (G m : ℝ)) *
                ((n_tot m : ℝ) * ∑ g : Fin (G m), ‖β_loco m ω g - β_hat_lp‖ ^ 2)) := by ring
        _ ≤ (2 * ‖R₀‖ * ε_D + ε_D ^ 2) * (1 * M_cr3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hG_frac_le hsum_loco_sq.le
              (mul_nonneg hn0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) zero_le_one
        _ < ε := by simpa only [one_mul] using hεD_prod
    linarith
  exact h0

private lemma cluster_delta_jackknife_equiv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {G : ℕ → ℕ} (hG_top : Tendsto G atTop atTop)
    {ng : ∀ m : ℕ, Fin (G m) → ℕ}
    (hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
    {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
    {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
    {β : Fin k → ℝ} {q_lo lam_lo lam_hi c_V : ℝ}
    (hq_lo : 0 < q_lo) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi)
    (hc_V_pos : 0 < c_V)
    {q : ℕ} {r_map : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU_open : IsOpen U) (hβ_mem : WithLp.toLp 2 β ∈ U)
    (hr_c1 : ContDiffOn ℝ 1 r_map U) :
    let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
    let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
    let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
        Matrix.of fun a b =>
          ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
            ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
    let V_n : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
      (n_tot m : ℝ)⁻¹ • ((Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹)
    let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
      fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
    let Y_st : ∀ m : ℕ, Ω → (Σ g : Fin (G m), Fin (ng m g)) → ℝ :=
      fun m ω => Ch04.ch04b_clusterVec (fun g => Yg m g ω)
    let Vhat_CR0 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      ((X_st m ω)ᵀ * X_st m ω)⁻¹ *
        Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω) *
        ((X_st m ω)ᵀ * X_st m ω)⁻¹
    let β_loco : ∀ m : ℕ, Ω → Fin (G m) → EuclideanSpace ℝ (Fin k) := fun m ω g =>
      WithLp.toLp 2 (Ch04.ch04b_locoCoef (fun h => Xg m h ω) (fun h => Yg m h ω) g)
    let Vhat_jack : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω => ch10j_jackknifeVar (β_loco m ω)
    let Q_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • ((X_st m ω)ᵀ * X_st m ω)
    let max_Acl_div_n : ℕ → Ω → ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ * ((Finset.univ.sup fun g : Fin (G m) => ‖Xg m g ω‖₊ ^ 2 : ℝ≥0) : ℝ)
    let Ω_hat_norm : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
      (n_tot m : ℝ)⁻¹ • Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω)
    let eg : ∀ m (g : Fin (G m)), Ω → Fin (ng m g) → ℝ :=
      fun m g ω i => Yg m g ω i - (Xg m g ω *ᵥ β) i
    let S_cl : ∀ m, Fin (G m) → Ω → EuclideanSpace ℝ (Fin k) := fun m g ω =>
      WithLp.toLp 2 ((Xg m g ω)ᵀ *ᵥ eg m g ω)
    let W_S : ∀ m, Fin (G m) → Ω → Matrix (Fin k) (Fin k) ℝ := fun m g ω =>
      Matrix.vecMulVec (S_cl m g ω).ofLp (S_cl m g ω).ofLp
    Tendsto n_tot atTop atTop →
    TendstoInMeasure P max_Acl_div_n atTop (fun _ => (0 : ℝ)) →
    TendstoInMeasure P (fun (m : ℕ) ω => Q_hat m ω - Q_pop m) atTop (fun _ => 0) →
    (∀ m (v : Fin k → ℝ), q_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q_pop m *ᵥ v)) →
    (∀ m, (Q_pop m).PosDef ∧ ‖(Q_pop m)⁻¹‖ ≤ Real.sqrt k / q_lo) →
    (∀ m, (V_n m)ᵀ = V_n m) →
    (∀ m (v : Fin k → ℝ), ((n_tot m : ℝ)⁻¹ * c_V) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (V_n m *ᵥ v)) →
    (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
      Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
    (∀ m g, Integrable (fun ω => ‖S_cl m g ω‖ ^ 2) P) →
    (∀ m g ω, ‖W_S m g ω‖ = ‖S_cl m g ω‖ ^ 2) →
    (∀ m g a b, Integrable (fun ω => W_S m g ω a b) P) →
    (∀ m, (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω, ‖S_cl m g ω‖ ^ 2 ∂P ≤ (k : ℝ) * lam_hi) →
    TendstoInMeasure P
      (fun (m : ℕ) ω => WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)) - WithLp.toLp 2 β)
      atTop (fun _ => 0) →
    TendstoInMeasure P (fun (m : ℕ) ω => Ω_hat_norm m ω - Ω_pop m) atTop (fun _ => 0) →
    TendstoInMeasure P
      (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m)) atTop (fun _ => 0) →
    TendstoInMeasure P
      (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR0 m ω)) atTop (fun _ => 0) →
    let R₀ : Matrix (Fin q) (Fin k) ℝ :=
      clmToMatrix (fderiv ℝ r_map (WithLp.toLp 2 β))
    (R₀ * R₀ᵀ).PosDef →
    let V_theta : ℕ → Matrix (Fin q) (Fin q) ℝ := fun m => R₀ * V_n m * R₀ᵀ
    let V_theta_inv_sqrt : ℕ → Matrix (Fin q) (Fin q) ℝ := fun m => (CFC.sqrt (V_theta m))⁻¹
    let R_hat : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ := fun m ω =>
      clmToMatrix (fderiv ℝ r_map (WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω))))
    TendstoInMeasure P
      (fun (m : ℕ) ω =>
        V_theta_inv_sqrt m *
          (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) -
            R_hat m ω * Vhat_CR0 m ω * (R_hat m ω)ᵀ) *
          V_theta_inv_sqrt m)
      atTop (fun _ => 0) ∧
    TendstoInMeasure P
      (fun (m : ℕ) ω =>
        V_theta_inv_sqrt m *
          (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) - V_theta m) *
          V_theta_inv_sqrt m)
      atTop (fun _ => 0) := by
  intro n_tot Q_pop Ω_pop V_n X_st Y_st Vhat_CR0 β_loco Vhat_jack Q_hat max_Acl_div_n Ω_hat_norm
    eg S_cl W_S hn_top hmax_Acl_inm hQhat_diff_inm hQpop_quad_lo hQpop_inv_le hVn_symm hVn_quad_lo
    hΩ_lu hScl_sq_int hWS_frob hWS_int hsum_ES2_le hβhat_diff_inm hΩhat_diff_inm hn_CR0_diff_inm
    hn_jack_CR0
  have hnorm_sandwich_inm : ∀ {d_dim : ℕ} {W : ℕ → Matrix (Fin d_dim) (Fin d_dim) ℝ}
      {C_W : ℝ} (_hCW : 0 ≤ C_W) (_hW : ∀ m, ‖W m‖ ^ 2 ≤ C_W * (n_tot m : ℝ))
      {D : ℕ → Ω → Matrix (Fin d_dim) (Fin d_dim) ℝ},
      TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • D m ω) atTop (fun _ => 0) →
      TendstoInMeasure P (fun (m : ℕ) ω => W m * D m ω * W m) atTop (fun _ => 0) :=
    fun {_} {_} {_} hCW hW {_} hD => norm_sandwich_inm hn_pos hCW hW hD
  -- Step J: Transformed parameter `r_map(β̂)` (`ContDiffOn ℝ 1 r_map U`, `(R₀ * R₀ᵀ).PosDef`).
  intro R₀ hR₀_pd V_theta V_theta_inv_sqrt R_hat
  -- First, bound `‖V_theta_inv_sqrt m‖ ^ 2 ≤ C_Vθ * (n_tot m : ℝ)`.
  let K_R : ℝ := ‖(R₀ * R₀ᵀ)⁻¹‖ * ‖R₀‖ + 1
  have hKR_pos : 0 < K_R := by dsimp only [K_R]; positivity
  let c_Vθ : ℝ := c_V / K_R ^ 2
  have hc_Vθ_pos : 0 < c_Vθ := div_pos hc_V_pos (sq_pos_of_pos hKR_pos)
  have hVθ_symm : ∀ m, (V_theta m)ᵀ = V_theta m := fun m => by
    dsimp only [V_theta]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hVn_symm m,
      Matrix.mul_assoc]
  have hVθ_quad_lo : ∀ m (u : Fin q → ℝ),
      ((n_tot m : ℝ)⁻¹ * c_Vθ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (V_theta m *ᵥ u) := by
    intro m u
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    have huRR : IsUnit (R₀ * R₀ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hR₀_pd.isUnit
    let w : Fin k → ℝ := R₀ᵀ *ᵥ u
    have hu_eq : u = (R₀ * R₀ᵀ)⁻¹ *ᵥ (R₀ *ᵥ w) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ huRR, Matrix.one_mulVec]
    have hu_le : u ⬝ᵥ u ≤ K_R ^ 2 * (w ⬝ᵥ w) := by
      have h1 : ‖WithLp.toLp 2 u‖ ≤ K_R * ‖WithLp.toLp 2 w‖ := by
        conv_lhs => rw [hu_eq]
        calc ‖WithLp.toLp 2 ((R₀ * R₀ᵀ)⁻¹ *ᵥ (R₀ *ᵥ w))‖
            ≤ ‖(R₀ * R₀ᵀ)⁻¹‖ * ‖WithLp.toLp 2 (R₀ *ᵥ w)‖ := frob_mulVec_le _ _
          _ ≤ ‖(R₀ * R₀ᵀ)⁻¹‖ * (‖R₀‖ * ‖WithLp.toLp 2 w‖) :=
              mul_le_mul_of_nonneg_left (frob_mulVec_le _ _) (norm_nonneg _)
          _ = (‖(R₀ * R₀ᵀ)⁻¹‖ * ‖R₀‖) * ‖WithLp.toLp 2 w‖ := by ring
          _ ≤ K_R * ‖WithLp.toLp 2 w‖ :=
              mul_le_mul_of_nonneg_right (by dsimp only [K_R]; linarith) (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    have huVθu : u ⬝ᵥ (V_theta m *ᵥ u) = w ⬝ᵥ (V_n m *ᵥ w) := by
      dsimp only [V_theta, w]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    rw [huVθu, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)).trans
      (by simpa only [mul_assoc] using hVn_quad_lo m w)
    calc c_Vθ * (u ⬝ᵥ u)
        ≤ c_Vθ * (K_R ^ 2 * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hu_le hc_Vθ_pos.le
      _ = c_V * (w ⬝ᵥ w) := by dsimp only [c_Vθ]; field_simp [hKR_pos.ne']
  have hVθ_inv_sqrt_le : ∀ m, ‖V_theta_inv_sqrt m‖ ^ 2 ≤ ((q : ℝ) / c_Vθ) * (n_tot m : ℝ) := by
    intro m
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    obtain ⟨_, _, hS⟩ := posDef_and_inv_frob_le_of_lower_quad (hVθ_symm m)
      (mul_pos (inv_pos.mpr hn0) hc_Vθ_pos) (hVθ_quad_lo m)
    refine hS.trans_eq ?_
    field_simp [hn0.ne', hc_Vθ_pos.ne']
  -- Next, `R_hat m ω →p R₀` via `tendstoInMeasure_comp_continuousAt_const_cl`.
  have hβ_hat_inm : TendstoInMeasure P
      (fun (m : ℕ) ω => WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω)))
      atTop (fun _ => WithLp.toLp 2 β) := by
    have h := tendstoInMeasure_add_const hβhat_diff_inm
      (tendstoInMeasure_const_fn (P := P) (WithLp.toLp 2 β))
    exact h.congr (fun m => Eventually.of_forall fun ω => sub_add_cancel _ _)
      (Eventually.of_forall fun _ => zero_add _)
  have hfderiv_cont : ContinuousAt (fderiv ℝ r_map) (WithLp.toLp 2 β) :=
    (hr_c1.contDiffAt (hU_open.mem_nhds hβ_mem)).continuousAt_fderiv (by norm_num)
  have hclm_cont : Continuous (clmToMatrix :
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)) → Matrix (Fin q) (Fin k) ℝ) := by
    unfold clmToMatrix
    refine continuous_matrix fun a b => ?_
    have hev : Continuous fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q) =>
        L (EuclideanSpace.single b (1 : ℝ)) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace.single b (1 : ℝ))).continuous
    exact (PiLp.continuous_apply 2 (fun _ => ℝ) a).comp hev
  have hRhat_inm : TendstoInMeasure P R_hat atTop (fun _ => R₀) := by
    have hRmap_cont : ContinuousAt
        (fun u : EuclideanSpace ℝ (Fin k) => clmToMatrix (fderiv ℝ r_map u))
        (WithLp.toLp 2 β) :=
      ContinuousAt.comp (g := clmToMatrix) (f := fderiv ℝ r_map)
        hclm_cont.continuousAt hfderiv_cont
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hRmap_cont ε hε
    have hp := (tendstoInMeasure_iff_norm.mp hβ_hat_inm) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => zero_le) fun m => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    rw [← dist_eq_norm] at hlt
    have hlt_R := hball hlt
    rw [dist_eq_norm] at hlt_R
    exact not_lt_of_ge hω hlt_R
  have hn_theta_lin : TendstoInMeasure P
      (fun (m : ℕ) ω =>
        (n_tot m : ℝ) • (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) - R₀ * Vhat_jack m ω * R₀ᵀ))
      atTop (fun _ => 0) :=
    cluster_delta_lin_wlln hG_top hn_pos hq_lo hlam_lo hlam_hi hU_open hβ_mem hr_c1
      hn_top hmax_Acl_inm hQhat_diff_inm hQpop_quad_lo hΩ_lu hβhat_diff_inm hΩhat_diff_inm
  -- Combine `hn_theta_lin` with `R_hat m ω →p R₀`, `hn_jack_CR0`, and `hn_CR0_diff_inm`.
  have hn_Vcr0_diff : TendstoInMeasure P
      (fun (m : ℕ) ω => R_hat m ω * ((n_tot m : ℝ) • Vhat_CR0 m ω) * (R_hat m ω)ᵀ -
        R₀ * ((n_tot m : ℝ) • Vhat_CR0 m ω) * R₀ᵀ)
      atTop (fun _ => 0) := by
    -- Write `(n_tot m : ℝ) • Vhat_CR0 m ω = (Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹ + D_cr0 m ω`
    -- where `D_cr0 →p 0` and `‖(Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹‖` is uniformly bounded in `m`.
    let V_asymp : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m => (Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹
    let C_Vasymp : ℝ := (Real.sqrt k / q_lo) ^ 2 * ((k : ℝ) * lam_hi + 1) + 1
    have hVasymp_b : ∀ m, ‖V_asymp m‖ ≤ C_Vasymp := fun m => by
      have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
      have hΩ_b : ‖Ω_pop m‖ ≤ (k : ℝ) * lam_hi + 1 := by
        dsimp only [Ω_pop]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
        have h1 : (n_tot m : ℝ)⁻¹ * ‖∑ g : Fin (G m),
            Matrix.of fun a b =>
              ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
                ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P‖ ≤
            (n_tot m : ℝ)⁻¹ * ∑ g : Fin (G m), ∫ ω', ‖S_cl m g ω'‖ ^ 2 ∂P := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_))
            (inv_nonneg.mpr hn0.le)
          exact (frob_matrix_of_integral_le (hWS_int m g)
              ((hScl_sq_int m g).congr (Eventually.of_forall fun ω' => (hWS_frob m g ω').symm))).trans_eq
            (integral_congr_ae (Eventually.of_forall fun ω' => hWS_frob m g ω'))
        exact (h1.trans (hsum_ES2_le m)).trans (by linarith)
      have hQ0 := (hQpop_inv_le m).2
      have hmul : ‖V_asymp m‖ ≤ ‖(Q_pop m)⁻¹‖ * ‖Ω_pop m‖ * ‖(Q_pop m)⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hC0_nn : 0 ≤ Real.sqrt k / q_lo := div_nonneg (Real.sqrt_nonneg _) hq_lo.le
      have hΩ_nn : 0 ≤ (k : ℝ) * lam_hi + 1 := by
        have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
        linarith
      calc ‖V_asymp m‖ ≤ (Real.sqrt k / q_lo) * ((k : ℝ) * lam_hi + 1) * (Real.sqrt k / q_lo) :=
            hmul.trans (mul_le_mul (mul_le_mul hQ0 hΩ_b (norm_nonneg _) hC0_nn) hQ0
              (norm_nonneg _) (mul_nonneg hC0_nn hΩ_nn))
        _ ≤ C_Vasymp := by dsimp only [C_Vasymp]; linarith [sq (Real.sqrt k / q_lo)]
    have hRdiff_inm : TendstoInMeasure P (fun (m : ℕ) ω => ‖R_hat m ω - R₀‖)
        atTop (fun _ => (0 : ℝ)) := by
      have hsub := tendstoInMeasure_sub_const hRhat_inm
        (tendstoInMeasure_const_fn (P := P) R₀)
      have hsub' : TendstoInMeasure P (fun (m : ℕ) ω => R_hat m ω - R₀) atTop (fun _ => 0) :=
        hsub.congr (fun _ => Eventually.of_forall fun _ => rfl)
          (Eventually.of_forall fun _ => sub_self R₀)
      simpa using Ch06.theorem_6_6 continuous_norm.continuousAt hsub'
    have hDcr0_inm : TendstoInMeasure P
        (fun (m : ℕ) ω => ‖(n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m)‖) atTop (fun _ => (0 : ℝ)) := by
      simpa using Ch06.theorem_6_6 continuous_norm.continuousAt hn_CR0_diff_inm
    let bnd_R : ℕ → Ω → ℝ := fun m ω =>
      (2 * ‖R₀‖ + ‖R_hat m ω - R₀‖) * ‖R_hat m ω - R₀‖ *
        (C_Vasymp + ‖(n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m)‖)
    have hbnd_R_inm : TendstoInMeasure P bnd_R atTop (fun _ => (0 : ℝ)) := by
      let φ : ℝ × ℝ → ℝ := fun p => (2 * ‖R₀‖ + p.1) * p.1 * (C_Vasymp + p.2)
      have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
      have hm := Ch06.theorem_6_6 hφ_cont.continuousAt
        (tendstoInMeasure_prodMk_const hRdiff_inm hDcr0_inm)
      have h0 : φ (0, 0) = 0 := by simp [φ]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hp := (tendstoInMeasure_iff_norm.mp hbnd_R_inm) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => zero_le) fun m => measure_mono fun ω hω => ?_
    have hn0 : 0 < (n_tot m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
    simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
    set M_cr0 := (n_tot m : ℝ) • Vhat_CR0 m ω
    set Δ_R := R_hat m ω - R₀
    have hM_le : ‖M_cr0‖ ≤ C_Vasymp + ‖(n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m)‖ := by
      have hVn_s : (n_tot m : ℝ) • V_n m = V_asymp m := by
        dsimp only [V_n, V_asymp]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      have htri := norm_add_le ((n_tot m : ℝ) • V_n m) ((n_tot m : ℝ) • (Vhat_CR0 m ω - V_n m))
      rw [← smul_add, add_sub_cancel] at htri
      rw [hVn_s] at htri
      dsimp only [M_cr0]
      linarith [hVasymp_b m]
    have hexp : R_hat m ω * M_cr0 * (R_hat m ω)ᵀ - R₀ * M_cr0 * R₀ᵀ =
        Δ_R * M_cr0 * R₀ᵀ + R₀ * M_cr0 * Δ_Rᵀ + Δ_R * M_cr0 * Δ_Rᵀ := by
      have hR_add : R_hat m ω = R₀ + Δ_R := by dsimp only [Δ_R]; abel
      rw [hR_add, Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_add]
      abel
    have hΔRt : ‖Δ_Rᵀ‖ = ‖Δ_R‖ := by exact matrix_frobenius_norm_transpose _
    have hR₀t : ‖R₀ᵀ‖ = ‖R₀‖ := by exact matrix_frobenius_norm_transpose _
    have hnorm_le : ‖R_hat m ω * M_cr0 * (R_hat m ω)ᵀ - R₀ * M_cr0 * R₀ᵀ‖ ≤ bnd_R m ω := by
      rw [hexp]
      have ht1 : ‖Δ_R * M_cr0 * R₀ᵀ‖ ≤ ‖Δ_R‖ * ‖M_cr0‖ * ‖R₀‖ := by
        calc ‖Δ_R * M_cr0 * R₀ᵀ‖ ≤ ‖Δ_R * M_cr0‖ * ‖R₀ᵀ‖ := matrix_frob_mul_le _ _
          _ ≤ (‖Δ_R‖ * ‖M_cr0‖) * ‖R₀ᵀ‖ :=
              mul_le_mul_of_nonneg_right (matrix_frob_mul_le _ _) (norm_nonneg _)
          _ = ‖Δ_R‖ * ‖M_cr0‖ * ‖R₀‖ := by rw [hR₀t]
      have ht2 : ‖R₀ * M_cr0 * Δ_Rᵀ‖ ≤ ‖R₀‖ * ‖M_cr0‖ * ‖Δ_R‖ := by
        calc ‖R₀ * M_cr0 * Δ_Rᵀ‖ ≤ ‖R₀ * M_cr0‖ * ‖Δ_Rᵀ‖ := matrix_frob_mul_le _ _
          _ ≤ (‖R₀‖ * ‖M_cr0‖) * ‖Δ_Rᵀ‖ :=
              mul_le_mul_of_nonneg_right (matrix_frob_mul_le _ _) (norm_nonneg _)
          _ = ‖R₀‖ * ‖M_cr0‖ * ‖Δ_R‖ := by rw [hΔRt]
      have ht3 : ‖Δ_R * M_cr0 * Δ_Rᵀ‖ ≤ ‖Δ_R‖ * ‖M_cr0‖ * ‖Δ_R‖ := by
        calc ‖Δ_R * M_cr0 * Δ_Rᵀ‖ ≤ ‖Δ_R * M_cr0‖ * ‖Δ_Rᵀ‖ := matrix_frob_mul_le _ _
          _ ≤ (‖Δ_R‖ * ‖M_cr0‖) * ‖Δ_Rᵀ‖ :=
              mul_le_mul_of_nonneg_right (matrix_frob_mul_le _ _) (norm_nonneg _)
          _ = ‖Δ_R‖ * ‖M_cr0‖ * ‖Δ_R‖ := by rw [hΔRt]
      have h1 : ‖Δ_R * M_cr0 * R₀ᵀ + R₀ * M_cr0 * Δ_Rᵀ + Δ_R * M_cr0 * Δ_Rᵀ‖ ≤
          (2 * ‖R₀‖ + ‖Δ_R‖) * ‖Δ_R‖ * ‖M_cr0‖ := by
        calc ‖Δ_R * M_cr0 * R₀ᵀ + R₀ * M_cr0 * Δ_Rᵀ + Δ_R * M_cr0 * Δ_Rᵀ‖
            ≤ ‖Δ_R‖ * ‖M_cr0‖ * ‖R₀‖ + ‖R₀‖ * ‖M_cr0‖ * ‖Δ_R‖ + ‖Δ_R‖ * ‖M_cr0‖ * ‖Δ_R‖ :=
              ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
                (add_le_add (add_le_add ht1 ht2) ht3)
          _ = (2 * ‖R₀‖ + ‖Δ_R‖) * ‖Δ_R‖ * ‖M_cr0‖ := by ring
      refine h1.trans ?_
      dsimp only [bnd_R, Δ_R]
      exact mul_le_mul_of_nonneg_left hM_le (by positivity)
    have hb_nn : 0 ≤ bnd_R m ω := by
      dsimp only [bnd_R, C_Vasymp]
      have : 0 ≤ (k : ℝ) * lam_hi := mul_nonneg (Nat.cast_nonneg k) (hlam_lo.le.trans hlam_hi)
      positivity
    rw [Real.norm_of_nonneg hb_nn]
    exact hω.trans hnorm_le
  -- Also `R₀ * ((n_tot m : ℝ) • D) * R₀ᵀ →p 0` whenever `(n_tot m : ℝ) • D →p 0`.
  have hR₀_conj_inm : ∀ {D : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ},
      TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • D m ω) atTop (fun _ => 0) →
      TendstoInMeasure P (fun (m : ℕ) ω => (n_tot m : ℝ) • (R₀ * D m ω * R₀ᵀ)) atTop (fun _ => 0) := by
    intro D hD
    let φ : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ := fun M => R₀ * M * R₀ᵀ
    have hφ_cont : Continuous φ := by
      dsimp only [φ]
      exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hm := tendstoInMeasure_comp_continuousAt_const_cl hφ_cont.continuousAt hD
    have h0 : φ 0 = 0 := by simp [φ]
    rw [h0] at hm
    refine hm.congr (fun m => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [φ]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hn_theta_CR0 : TendstoInMeasure P
      (fun (m : ℕ) ω =>
        (n_tot m : ℝ) • (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) -
          R_hat m ω * Vhat_CR0 m ω * (R_hat m ω)ᵀ))
      atTop (fun _ => 0) := by
    have h1 := tendstoInMeasure_add_const hn_theta_lin (hR₀_conj_inm hn_jack_CR0)
    have h2 := tendstoInMeasure_sub_const h1 hn_Vcr0_diff
    refine h2.congr (fun m => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => by simp)
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← smul_add, ← smul_sub, ← smul_sub]
    congr 1
    ext a b; simp [Matrix.sub_mul, Matrix.mul_sub]
  have hn_theta_pop : TendstoInMeasure P
      (fun (m : ℕ) ω =>
        (n_tot m : ℝ) • (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) - V_theta m))
      atTop (fun _ => 0) := by
    have h1 := tendstoInMeasure_add_const hn_theta_lin (hR₀_conj_inm hn_jack_CR0)
    have h2 := tendstoInMeasure_add_const h1 (hR₀_conj_inm hn_CR0_diff_inm)
    refine h2.congr (fun m => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => by simp)
    dsimp only [V_theta]
    rw [← smul_add, ← smul_add]
    congr 1
    ext a b; simp [Matrix.sub_mul, Matrix.mul_sub]
  exact ⟨hnorm_sandwich_inm (div_nonneg (Nat.cast_nonneg q) hc_Vθ_pos.le) hVθ_inv_sqrt_le hn_theta_CR0,
    hnorm_sandwich_inm (div_nonneg (Nat.cast_nonneg q) hc_Vθ_pos.le) hVθ_inv_sqrt_le hn_theta_pop⟩

/-- ECON Result (10.5 delete-cluster variance equivalence).
1. Exact finite-sample LOCO jackknife-CR3 decomposition & Loewner bound: for `1 ≤ G`,
   `(ch04b_clusterDesign Xg).rank = k`, and `∀ g, IsUnit (1 - ch04b_clusterLevBlock Xg g)`,
   `ch10j_jackknifeVar β_loco = ((G - 1) / G) • ch04b_cr3 Xg Yg - (G - 1) • ((XᵀX)⁻¹ ξ̄)((XᵀX)⁻¹ ξ̄)'`
   and `ch10j_jackknifeVar β_loco ≤ ch04b_cr3 Xg Yg`.
2. Large-sample clustered regression equivalence (Hansen & Lee 2019, Assumption 2 & Theorem 9,
   Bell & McCaffrey 2002, MacKinnon, Nielsen & Webb 2023): under mutually independent clusters
   (`Ch04.Assumption4_4`), `G m → ∞`, cluster-size bounds `((∑_g n_g^r)^{2/r}) / n ≤ C_cl` and
   `max_g n_g^2 / n → 0` (`2 ≤ r ≤ s`), uniform `2s`-th moments with either `r < s` or identical
   marginals across observations, orthogonal cluster scores, and uniform positive-definiteness of
   `Q_pop` and `Ω_pop`:
   (a) `max_g ‖H_{gg}‖ →p 0`,
   (b) `V_n^{-1/2} (V̂^{CR0} - V_n) V_n^{-1/2} →p 0`,
   (c) `V_n^{-1/2} (V̂^{jack} - V̂^{CR3}) V_n^{-1/2} →p 0` and
     `V_n^{-1/2} (V̂^{jack} - V̂^{CR0}) V_n^{-1/2} →p 0`,
   (d) and for any `r_map : ℝ^k → ℝ^q` that is `C¹` on an open neighborhood `U` of `β` with
     full-row-rank Jacobian `R₀` (`(R₀ * R₀ᵀ).PosDef`),
     `V_{θ,n}^{-1/2} (V̂_θ^{jack} - R̂ V̂^{CR0} R̂ᵀ) V_{θ,n}^{-1/2} →p 0` and
     `V_{θ,n}^{-1/2} (V̂_θ^{jack} - V_{θ,n}) V_{θ,n}^{-1/2} →p 0`. -/
theorem result_10_5_delete_cluster_variance_equivalence :
    (∀ {G k : ℕ} (_hG : 1 ≤ G) {ng : Fin G → ℕ}
      {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
      (_hX : (Ch04.ch04b_clusterDesign Xg).rank = k)
      (Yg : ∀ g : Fin G, Fin (ng g) → ℝ)
      (_huH : ∀ g : Fin G, IsUnit (1 - Ch04.ch04b_clusterLevBlock Xg g)),
      let X := Ch04.ch04b_clusterDesign Xg
      let β_loco : Fin G → EuclideanSpace ℝ (Fin k) :=
        fun g => WithLp.toLp 2 (Ch04.ch04b_locoCoef Xg Yg g)
      let ξ_bar : Fin k → ℝ :=
        (G : ℝ)⁻¹ • ∑ g : Fin G, (Xg g)ᵀ *ᵥ Ch04.ch04b_locoError Xg Yg g
      let v_xi : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ ξ_bar
      ch10j_jackknifeVar β_loco =
          (((G : ℝ) - 1) / (G : ℝ)) • Ch04.ch04b_cr3 Xg Yg -
            ((G : ℝ) - 1) • Matrix.vecMulVec v_xi v_xi ∧
        ch10j_jackknifeVar β_loco ≤ Ch04.ch04b_cr3 Xg Yg) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {k : ℕ} {G : ℕ → ℕ} (_hG_top : Tendsto G atTop atTop)
      {ng : ∀ m : ℕ, Fin (G m) → ℕ}
      (_hn_pos : ∀ m : ℕ, 1 ≤ ∑ g : Fin (G m), ng m g)
      {Yg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Fin (ng m g) → ℝ}
      {Xg : ∀ m : ℕ, ∀ g : Fin (G m), Ω → Matrix (Fin (ng m g)) (Fin k) ℝ}
      (_hInd : ∀ m : ℕ, Ch04.Assumption4_4 P (ng m) (Yg m) (Xg m))
      {β : Fin k → ℝ}
      {r s C_cl M_mom q_lo lam_lo lam_hi : ℝ}
      (_hr : 2 ≤ r) (_hrs : r ≤ s) (_hC : 0 ≤ C_cl) (_hM : 0 ≤ M_mom)
      (_hq_lo : 0 < q_lo) (_hlam_lo : 0 < lam_lo) (_hlam_hi : lam_lo ≤ lam_hi)
      (_hcl_r : ∀ m : ℕ,
        ((∑ g : Fin (G m), (ng m g : ℝ) ^ r) ^ (2 / r)) /
          ((∑ g : Fin (G m), ng m g : ℕ) : ℝ) ≤ C_cl)
      (_hcl_max : Tendsto
        (fun m : ℕ =>
          ((Finset.univ.sup fun g : Fin (G m) => ng m g ^ 2 : ℕ) : ℝ) /
            ((∑ g : Fin (G m), ng m g : ℕ) : ℝ))
        atTop (𝓝 0))
      (_hmom : ∀ (m : ℕ) (g : Fin (G m)) (i : Fin (ng m g)),
        (∀ a : Fin k, MemLp (fun ω => Xg m g ω i a) (ENNReal.ofReal (2 * s)) P) ∧
        MemLp (fun ω => Yg m g ω i - (Xg m g ω *ᵥ β) i) (ENNReal.ofReal (2 * s)) P ∧
        (∫ ω, ‖WithLp.toLp 2 (Xg m g ω i)‖ ^ (2 * s) ∂P ≤ M_mom) ∧
        (∫ ω, |Yg m g ω i - (Xg m g ω *ᵥ β) i| ^ (2 * s) ∂P ≤ M_mom))
      (_hUI_cond : r < s ∨
        ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
          (X₀ : Ω₀ → EuclideanSpace ℝ (Fin k)) (e₀ : Ω₀ → ℝ),
          MemLp X₀ (ENNReal.ofReal (2 * r)) P₀ ∧
          MemLp e₀ (ENNReal.ofReal (2 * r)) P₀ ∧
          ∀ (m : ℕ) (g : Fin (G m)) (i : Fin (ng m g)),
            IdentDistrib (fun ω => WithLp.toLp 2 (Xg m g ω i)) X₀ P P₀ ∧
            IdentDistrib (fun ω => Yg m g ω i - (Xg m g ω *ᵥ β) i) e₀ P P₀)
      (_horth : ∀ (m : ℕ) (g : Fin (G m)) (a : Fin k),
        ∫ ω, ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a ∂P = 0),
      let n_tot : ℕ → ℕ := fun m => ∑ g : Fin (G m), ng m g
      let Q_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
        (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
          Matrix.of fun a b => ∫ ω, ((Xg m g ω)ᵀ * Xg m g ω) a b ∂P
      let Ω_pop : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
        (n_tot m : ℝ)⁻¹ • ∑ g : Fin (G m),
          Matrix.of fun a b =>
            ∫ ω, (((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) a *
              ((Xg m g ω)ᵀ *ᵥ fun i => Yg m g ω i - (Xg m g ω *ᵥ β) i) b) ∂P
      (∀ m : ℕ, q_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Q_pop m) →
      (∀ m : ℕ, lam_lo • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Ω_pop m ∧
        Ω_pop m ≤ lam_hi • (1 : Matrix (Fin k) (Fin k) ℝ)) →
      let V_n : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m =>
        (n_tot m : ℝ)⁻¹ • ((Q_pop m)⁻¹ * Ω_pop m * (Q_pop m)⁻¹)
      let V_inv_sqrt : ℕ → Matrix (Fin k) (Fin k) ℝ := fun m => (CFC.sqrt (V_n m))⁻¹
      let X_st : ∀ m : ℕ, Ω → Matrix (Σ g : Fin (G m), Fin (ng m g)) (Fin k) ℝ :=
        fun m ω => Ch04.ch04b_clusterDesign (fun g => Xg m g ω)
      let Y_st : ∀ m : ℕ, Ω → (Σ g : Fin (G m), Fin (ng m g)) → ℝ :=
        fun m ω => Ch04.ch04b_clusterVec (fun g => Yg m g ω)
      let Vhat_CR0 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
        ((X_st m ω)ᵀ * X_st m ω)⁻¹ *
          Ch04.ch04b_clusterOmegaHat (fun g => Xg m g ω) (fun g => Yg m g ω) *
          ((X_st m ω)ᵀ * X_st m ω)⁻¹
      let Vhat_CR3 : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω =>
        Ch04.ch04b_cr3 (fun g => Xg m g ω) (fun g => Yg m g ω)
      let β_loco : ∀ m : ℕ, Ω → Fin (G m) → EuclideanSpace ℝ (Fin k) := fun m ω g =>
        WithLp.toLp 2 (Ch04.ch04b_locoCoef (fun h => Xg m h ω) (fun h => Yg m h ω) g)
      let Vhat_jack : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun m ω => ch10j_jackknifeVar (β_loco m ω)
      TendstoInMeasure P
        (fun (m : ℕ) ω =>
          ((Finset.univ.sup fun g : Fin (G m) =>
            ‖Ch04.ch04b_clusterLevBlock (fun h => Xg m h ω) g‖₊ : ℝ≥0) : ℝ))
        atTop (fun _ => (0 : ℝ)) ∧
      TendstoInMeasure P
        (fun (m : ℕ) ω => V_inv_sqrt m * (Vhat_CR0 m ω - V_n m) * V_inv_sqrt m)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P
        (fun (m : ℕ) ω => V_inv_sqrt m * (Vhat_jack m ω - Vhat_CR3 m ω) * V_inv_sqrt m)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P
        (fun (m : ℕ) ω => V_inv_sqrt m * (Vhat_jack m ω - Vhat_CR0 m ω) * V_inv_sqrt m)
        atTop (fun _ => 0) ∧
      (∀ {q : ℕ} {r_map : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
        {U : Set (EuclideanSpace ℝ (Fin k))}
        (_hU_open : IsOpen U) (_hβ_mem : WithLp.toLp 2 β ∈ U)
        (_hr_c1 : ContDiffOn ℝ 1 r_map U),
        let R₀ : Matrix (Fin q) (Fin k) ℝ :=
          clmToMatrix (fderiv ℝ r_map (WithLp.toLp 2 β))
        (R₀ * R₀ᵀ).PosDef →
        let V_theta : ℕ → Matrix (Fin q) (Fin q) ℝ := fun m => R₀ * V_n m * R₀ᵀ
        let V_theta_inv_sqrt : ℕ → Matrix (Fin q) (Fin q) ℝ := fun m => (CFC.sqrt (V_theta m))⁻¹
        let R_hat : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ := fun m ω =>
          clmToMatrix (fderiv ℝ r_map (WithLp.toLp 2 (Ch03.olsCoef (X_st m ω) (Y_st m ω))))
        TendstoInMeasure P
          (fun (m : ℕ) ω =>
            V_theta_inv_sqrt m *
              (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) -
                R_hat m ω * Vhat_CR0 m ω * (R_hat m ω)ᵀ) *
              V_theta_inv_sqrt m)
          atTop (fun _ => 0) ∧
        TendstoInMeasure P
          (fun (m : ℕ) ω =>
            V_theta_inv_sqrt m *
              (ch10j_jackknifeVar (fun g => r_map (β_loco m ω g)) - V_theta m) *
              V_theta_inv_sqrt m)
          atTop (fun _ => 0))) := by
  refine ⟨fun {_ _} hG {_ _} hX Yg huH => jackknife_cr3_identity hG hX Yg huH, ?_⟩
  intro Ω _ P _ k G hG_top ng hn_pos Yg Xg hInd β r s C_cl M_mom q_lo lam_lo lam_hi
    hr hrs hC hM hq_lo hlam_lo hlam_hi hcl_r hcl_max hmom hUI_cond horth
    n_tot Q_pop Ω_pop hQ_lo hΩ_lu V_n V_inv_sqrt X_st Y_st Vhat_CR0 Vhat_CR3 β_loco Vhat_jack
  obtain ⟨hn_top, hsum_Acl2_inm, hmax_Acl_inm, hQhat_diff_inm, hQpop_quad_lo, hQpop_inv_le,
    hVn_symm, hVn_quad_lo, hVinv_sqrt_le, hlev_inm⟩ :=
    cluster_design_and_gram_wlln hn_pos hInd (β := β) (lam_hi := lam_hi)
      hr hrs hM hq_lo hlam_lo hcl_max hmom hQ_lo hΩ_lu
  obtain ⟨hΩtilde_diff_inm, hScl_meas, hScl_sq_int, hWS_frob, hWS_int, hsum_ES2_le⟩ :=
    cluster_infeasible_score_wlln hn_pos hInd hr hrs hC hM hlam_lo hlam_hi
      hcl_r hcl_max hmom hUI_cond hΩ_lu
  obtain ⟨hβhat_diff_inm, hΩhat_diff_inm⟩ :=
    cluster_feasible_cr0_wlln hn_pos hInd hq_lo hlam_lo hlam_hi horth
      hn_top hsum_Acl2_inm hQhat_diff_inm hQpop_quad_lo hQpop_inv_le hΩ_lu
      hΩtilde_diff_inm hScl_meas hScl_sq_int hWS_frob hWS_int hsum_ES2_le
  have hn_CR0_diff_inm :=
    cluster_cr0_sandwich_wlln hn_pos (β := β) hq_lo hlam_lo hlam_hi
      hQhat_diff_inm hQpop_quad_lo hQpop_inv_le hΩhat_diff_inm
      hScl_sq_int hWS_frob hWS_int hsum_ES2_le
  obtain ⟨hn_CR3_inm, hn_jack_CR3_inm⟩ :=
    cluster_cr3_and_jack_wlln hG_top hn_pos (Yg := Yg) (β := β)
      hq_lo hlam_lo hlam_hi hmax_Acl_inm hQhat_diff_inm hQpop_quad_lo hΩ_lu hΩhat_diff_inm
  have hn_jack_CR0 : TendstoInMeasure P
      (fun (m : ℕ) ω => (n_tot m : ℝ) • (Vhat_jack m ω - Vhat_CR0 m ω)) atTop (fun _ => 0) := by
    have hadd := tendstoInMeasure_add_const hn_jack_CR3_inm hn_CR3_inm
    refine hadd.congr (fun m => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => by simp)
    dsimp only
    rw [← smul_add, sub_add_sub_cancel]
  let c_V : ℝ := lam_lo / (1 + M_mom) ^ 2
  have hc_V_pos : 0 < c_V := div_pos hlam_lo (sq_pos_of_pos (by linarith))
  have hnorm_CR0 := norm_sandwich_inm hn_pos (div_nonneg (Nat.cast_nonneg k) hc_V_pos.le)
    (fun m => (hVinv_sqrt_le m).2) hn_CR0_diff_inm
  have hnorm_jack_CR3 := norm_sandwich_inm hn_pos (div_nonneg (Nat.cast_nonneg k) hc_V_pos.le)
    (fun m => (hVinv_sqrt_le m).2) hn_jack_CR3_inm
  have hnorm_jack_CR0 := norm_sandwich_inm hn_pos (div_nonneg (Nat.cast_nonneg k) hc_V_pos.le)
    (fun m => (hVinv_sqrt_le m).2) hn_jack_CR0
  refine ⟨hlev_inm, hnorm_CR0, hnorm_jack_CR3, hnorm_jack_CR0, ?_⟩
  intro q r_map U hU_open hβ_mem hr_c1
  exact cluster_delta_jackknife_equiv hG_top hn_pos hq_lo hlam_lo hlam_hi hc_V_pos
    hU_open hβ_mem hr_c1 hn_top hmax_Acl_inm hQhat_diff_inm hQpop_quad_lo hQpop_inv_le
    hVn_symm hVn_quad_lo hΩ_lu hScl_sq_int hWS_frob hWS_int hsum_ES2_le
    hβhat_diff_inm hΩhat_diff_inm hn_CR0_diff_inm hn_jack_CR0

/-- ECON Result (10.6 observation inclusion probability).
Discrete uniform measure on `Fin n`, assigning mass `n⁻¹` to each observation index. -/
def ch10j_uniformFin (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac i

/-- ECON Result (10.6 observation inclusion probability).
For `1 ≤ n`, `ch10j_uniformFin n` is a probability measure on `Fin n`. -/
theorem ch10j_isProbabilityMeasure_uniformFin {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (ch10j_uniformFin n) := by
  refine ⟨?_⟩
  simp only [ch10j_uniformFin, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)

/-- ECON Result (10.6 observation inclusion probability).
Efron bootstrap index resampling measure on `Fin n → Fin n`: the product of `n` independent
draws from `ch10j_uniformFin n`. -/
def ch10j_efronIndexMeasure (n : ℕ) : Measure (Fin n → Fin n) :=
  Measure.pi fun _ : Fin n => ch10j_uniformFin n

/-- ECON Result (10.6 observation inclusion probability).
`ch10j_efronIndexMeasure n` is a probability measure for every `n : ℕ`. -/
instance ch10j_instIsProbabilityMeasureEfronIndexMeasure (n : ℕ) :
    IsProbabilityMeasure (ch10j_efronIndexMeasure n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · dsimp only [ch10j_efronIndexMeasure]
    rw [Measure.pi_of_empty]
    infer_instance
  · have : IsProbabilityMeasure (ch10j_uniformFin n) := ch10j_isProbabilityMeasure_uniformFin hn
    dsimp only [ch10j_efronIndexMeasure]
    infer_instance

/-- ECON Result (10.6 observation inclusion probability).
Under Efron's bootstrap resampling of `n ≥ 1` observations with replacement (`ch10j_efronIndexMeasure n`),
the probability that a given sample observation `j : Fin n` appears at least once in the bootstrap
sample equals `1 - (1 - 1 / n) ^ n`, which converges to `1 - exp(-1) ≈ 0.632` as `n → ∞`. -/
theorem result_10_6_observation_inclusion_probability :
    (∀ {n : ℕ} (_hn : 1 ≤ n) (j : Fin n),
      (ch10j_efronIndexMeasure n).real {idx : Fin n → Fin n | ∃ i : Fin n, idx i = j} =
        1 - (1 - 1 / (n : ℝ)) ^ n) ∧
    Tendsto (fun n : ℕ => 1 - (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (1 - Real.exp (-1))) := by
  refine ⟨?_, ?_⟩
  · intro n hn j
    have : IsProbabilityMeasure (ch10j_uniformFin n) := ch10j_isProbabilityMeasure_uniformFin hn
    let A : Set (Fin n → Fin n) := {idx | ∃ i : Fin n, idx i = j}
    have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
    have hAc : Aᶜ = Set.univ.pi fun _ : Fin n => ({j} : Set (Fin n))ᶜ := by
      ext idx
      simp [A]
    have hprob_compl : (ch10j_efronIndexMeasure n).real A = 1 - (ch10j_efronIndexMeasure n).real Aᶜ := by
      have h := probReal_compl_eq_one_sub hA_meas (μ := ch10j_efronIndexMeasure n)
      linarith
    rw [hprob_compl, hAc, Measure.real, ch10j_efronIndexMeasure, Measure.pi_pi]
    have hfac : ∀ _i : Fin n, ch10j_uniformFin n ({j} : Set (Fin n))ᶜ =
        ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
      intro _
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hj_real : (ch10j_uniformFin n).real {j} = 1 / (n : ℝ) := by
        rw [Measure.real, ch10j_uniformFin]
        simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp [one_div]
        · intro k _ hne
          rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          exact Set.indicator_of_notMem (by simpa using hne) _
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
      have hc_real : (ch10j_uniformFin n).real ({j} : Set (Fin n))ᶜ = 1 - 1 / (n : ℝ) := by
        rw [probReal_compl_eq_one_sub (measurableSet_singleton j), hj_real]
      rw [← hc_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hn_ge1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (Nat.cast_nonneg n)
    simp_rw [hfac j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hn_ge1),
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hn_ge1) n)]
  · -- Limit `1 - (1 - 1/n)^n → 1 - exp(-1)` via derivative of `x ↦ log(1 - x)` at `0`
    suffices hpow : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-1))) by
      exact tendsto_const_nhds.sub hpow
    have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
      have h2 := h1.log (by norm_num)
      simpa using h2
    have hslope : Tendsto (fun x : ℝ => x⁻¹ * Real.log (1 - x)) (𝓝[≠] 0) (𝓝 (-1)) := by
      simpa [sub_zero, Real.log_one] using hderiv.tendsto_slope_zero
    have hinv_nhdsWithin : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hlog_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - (n : ℝ)⁻¹)) atTop (𝓝 (-1)) := by
      have hc := hslope.comp hinv_nhdsWithin
      refine hc.congr fun n => ?_
      dsimp only [Function.comp_def]
      rw [inv_inv]
    have hexp_lim := (Real.continuous_exp.tendsto (-1)).comp hlog_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [Function.comp_def]
    have hn_gt1 : 1 < (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < 1 - (n : ℝ)⁻¹ := by
      rw [sub_pos]
      exact inv_lt_one_of_one_lt₀ hn_gt1
    rw [one_div, ← Real.rpow_natCast (1 - (n : ℝ)⁻¹) n, Real.rpow_def_of_pos hpos, mul_comm]

/-- ECON Result (10.8 transformation-respecting percentile interval).
Transformation-respecting property of bootstrap quantiles and percentile confidence intervals:
1. Measure-theoretic generalized quantile equivariance: for any probability measure `μ : Measure ℝ`,
   strictly increasing continuous `m : ℝ → ℝ`, and `0 < p < 1`,
   `cdfQuantile (μ.map m) p = m (cdfQuantile μ p)`, and for `0 < α < 1`,
   `m '' Set.Icc (cdfQuantile μ (α / 2)) (cdfQuantile μ (1 - α / 2)) =
     Set.Icc (cdfQuantile (μ.map m) (α / 2)) (cdfQuantile (μ.map m) (1 - α / 2))`.
2. Finite-`B` simulation order-statistic equivariance: for any `B : ℕ`, bootstrap draws
   `θ_star : Fin B → ℝ`, and monotone `m : ℝ → ℝ` (`Monotone m`), sorting `m ∘ θ_star` commutes
   with `m`: `((m ∘ θ_star) ∘ Tuple.sort (m ∘ θ_star)) = m ∘ (θ_star ∘ Tuple.sort θ_star)`. -/
theorem result_10_8_transformation_respecting_percentile_interval :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℝ → ℝ}
      (_hm_mono : StrictMono m) (_hm_cont : Continuous m),
      (∀ {p : ℝ}, 0 < p → p < 1 →
        AsymptoticStatistics.EmpiricalProcess.cdfQuantile (μ.map m) p =
          m (AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ p)) ∧
      (∀ {α : ℝ}, 0 < α → α < 1 →
        m '' Set.Icc
            (AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ (α / 2))
            (AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ (1 - α / 2)) =
          Set.Icc
            (AsymptoticStatistics.EmpiricalProcess.cdfQuantile (μ.map m) (α / 2))
            (AsymptoticStatistics.EmpiricalProcess.cdfQuantile (μ.map m) (1 - α / 2)))) ∧
    (∀ {B : ℕ} (θ_star : Fin B → ℝ) {m : ℝ → ℝ} (_hm : Monotone m),
      ((m ∘ θ_star) ∘ Tuple.sort (m ∘ θ_star)) = m ∘ (θ_star ∘ Tuple.sort θ_star)) := by
  refine ⟨?_, ?_⟩
  · intro μ _ m hm_mono hm_cont
    have hcdf_map : ∀ x : ℝ, cdf (μ.map m) (m x) = cdf μ x := by
      intro x
      rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
        Measure.map_apply hm_cont.measurable measurableSet_Iic]
      congr 2
      ext z
      simp [hm_mono.le_iff_le]
    have hquant_eq : ∀ {p : ℝ}, 0 < p → p < 1 →
        AsymptoticStatistics.EmpiricalProcess.cdfQuantile (μ.map m) p =
          m (AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ p) := by
      intro p hp0 hp1
      set q := AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ p
      set q_m := AsymptoticStatistics.EmpiricalProcess.cdfQuantile (μ.map m) p
      obtain ⟨hq_ge, hq_lt⟩ := AsymptoticStatistics.EmpiricalProcess.cdfQuantile_spec μ hp0 hp1
      -- Upper bound: `q_m ≤ m q` since `p ≤ cdf (μ.map m) (m q)`
      have hqm_le : q_m ≤ m q := by
        dsimp only [q_m, AsymptoticStatistics.EmpiricalProcess.cdfQuantile]
        have hmem : m q ∈ {y : ℝ | p ≤ cdf (μ.map m) y} := by
          simp only [Set.mem_ofPred_eq, hcdf_map q]
          exact hq_ge
        have hbdd : BddBelow {y : ℝ | p ≤ cdf (μ.map m) y} := by
          have hev : ∀ᶠ y in atBot, cdf (μ.map m) y < p :=
            (tendsto_cdf_atBot (μ.map m)).eventually (Iio_mem_nhds hp0)
          obtain ⟨a, ha⟩ := eventually_atBot.mp hev
          refine ⟨a, fun y hy => ?_⟩
          by_contra hlt
          exact not_lt_of_ge hy ((monotone_cdf (μ.map m) (le_of_not_ge hlt)).trans_lt (ha a le_rfl))
        exact csInf_le hbdd hmem
      -- Lower bound: `m q ≤ q_m` by contradiction
      have hmq_le : m q ≤ q_m := by
        by_contra hlt
        push Not at hlt
        have hpre_sub : m ⁻¹' Set.Iic q_m ⊆ Set.Iio q := by
          intro z hz
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Iio] at hz ⊢
          by_contra hge
          push Not at hge
          have hmz := hm_mono.monotone hge
          linarith
        have hqm_spec := (AsymptoticStatistics.EmpiricalProcess.cdfQuantile_spec (μ.map m) hp0 hp1).1
        rw [cdf_eq_real, Measure.real, Measure.map_apply hm_cont.measurable measurableSet_Iic] at hqm_spec
        have hm_le : μ.real (m ⁻¹' Set.Iic q_m) ≤ μ.real (Set.Iio q) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpre_sub)
        have hex_x : ∃ x < q, q_m < m x := by
          have hev := (hm_cont.tendsto q).eventually (Ioi_mem_nhds hlt)
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
          refine ⟨q - δ / 2, by linarith, hball (y := q - δ / 2) ?_⟩
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        obtain ⟨x, hxq, hqmx⟩ := hex_x
        have hpre_x : m ⁻¹' Set.Iic q_m ⊆ Set.Iic x := by
          intro z hz
          simp only [Set.mem_preimage, Set.mem_Iic] at hz ⊢
          by_contra hzx
          push Not at hzx
          have hmz := hm_mono hzx
          linarith
        have hcdf_x : μ.real (m ⁻¹' Set.Iic q_m) ≤ cdf μ x := by
          rw [cdf_eq_real]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpre_x)
        -- Since `x < q = sInf {z | p ≤ cdf μ z}`, we must have `cdf μ x < p`.
        have hcdf_lt_p : cdf μ x < p := by
          by_contra hge_p
          push Not at hge_p
          have hbdd_μ : BddBelow {z : ℝ | p ≤ cdf μ z} := by
            have hev : ∀ᶠ z in atBot, cdf μ z < p :=
              (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp0)
            obtain ⟨a, ha⟩ := eventually_atBot.mp hev
            refine ⟨a, fun z hz => ?_⟩
            by_contra hza
            exact not_lt_of_ge hz ((monotone_cdf μ (le_of_not_ge hza)).trans_lt (ha a le_rfl))
          have hq_le_x : q ≤ x := csInf_le hbdd_μ hge_p
          linarith
        have : p ≤ cdf μ x := hqm_spec.trans hcdf_x
        linarith
      exact le_antisymm hqm_le hmq_le
    refine ⟨hquant_eq, fun {α} hα0 hα1 => ?_⟩
    have hp_lo0 : 0 < α / 2 := half_pos hα0
    have hp_lo1 : α / 2 < 1 := by linarith
    have hp_hi0 : 0 < 1 - α / 2 := by linarith
    have hp_hi1 : 1 - α / 2 < 1 := by linarith
    have hp_le : α / 2 ≤ 1 - α / 2 := by linarith
    rw [hquant_eq hp_lo0 hp_lo1, hquant_eq hp_hi0 hp_hi1]
    set a := AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ (α / 2)
    set b := AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ (1 - α / 2)
    have hab : a ≤ b := by
      rcases hp_le.eq_or_lt with heq | hlt
      · exact (congrArg (AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ) heq).le
      · by_contra hba
        push Not at hba
        have ha_spec := AsymptoticStatistics.EmpiricalProcess.cdfQuantile_spec μ hp_lo0 hp_lo1
        have hb_spec := AsymptoticStatistics.EmpiricalProcess.cdfQuantile_spec μ hp_hi0 hp_hi1
        have hle_io : cdf μ b ≤ μ.real (Set.Iio a) := by
          rw [cdf_eq_real]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iio.mpr hba))
        linarith [hb_spec.1, ha_spec.2]
    ext y
    constructor
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      exact ⟨hm_mono.monotone hax, hm_mono.monotone hxb⟩
    · intro hy
      obtain ⟨x, hx_mem, hmx⟩ := intermediate_value_Icc hab hm_cont.continuousOn hy
      exact ⟨x, hx_mem, hmx⟩
  · intro B θ_star m hm
    exact Tuple.unique_monotone (Tuple.monotone_sort (m ∘ θ_star))
      (hm.comp (Tuple.monotone_sort θ_star))

/-- ECON Result (10.8 transformation-respecting percentile interval).
Order-statistic equivariance when `m` is only monotone on the set of bootstrap draws
(e.g. `Real.log` on positive draws): sorting `m ∘ θ_star` commutes with `m`. -/
theorem result_10_8_transformation_respecting_percentile_interval_monotoneOn
    {B : ℕ} (θ_star : Fin B → ℝ) {m : ℝ → ℝ} (hm : MonotoneOn m (Set.range θ_star)) :
    ((m ∘ θ_star) ∘ Tuple.sort (m ∘ θ_star)) = m ∘ (θ_star ∘ Tuple.sort θ_star) :=
  Tuple.unique_monotone (Tuple.monotone_sort (m ∘ θ_star))
    (fun _ _ hab => hm ⟨_, rfl⟩ ⟨_, rfl⟩ (Tuple.monotone_sort θ_star hab))

/-- ECON Result (10.8 transformation-respecting percentile interval).
Quantile equivariance when `m` is monotone and continuous only on an order-connected set `I`
carrying all the mass of `μ` (e.g. `Real.log` on `Ioi 0` for a positive bootstrap statistic):
for `0 < p < 1`, `cdfQuantile (μ.map m) p = m (cdfQuantile μ p)` and the quantile lies in `I`. -/
theorem result_10_8_transformation_respecting_percentile_interval_on
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {I : Set ℝ} (hI : I.OrdConnected)
    (hμI : μ Iᶜ = 0) {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_mono : MonotoneOn m I) (hm_cont : ContinuousOn m I)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ p ∈ I ∧
      AsymptoticStatistics.EmpiricalProcess.cdfQuantile (μ.map m) p =
        m (AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ p) := by
  have hbdd : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], BddBelow {x : ℝ | p ≤ cdf ν x} := by
    intro ν _
    have hev : ∀ᶠ y in atBot, cdf ν y < p := (tendsto_cdf_atBot ν).eventually (Iio_mem_nhds hp0)
    obtain ⟨a, ha⟩ := eventually_atBot.mp hev
    refine ⟨a, fun y hy => ?_⟩
    by_contra hlt
    exact not_lt_of_ge hy ((monotone_cdf ν (le_of_not_ge hlt)).trans_lt (ha a le_rfl))
  have hreal : ∀ S : Set ℝ, μ.real (S ∩ I) = μ.real S := fun S => by
    simp only [Measure.real, measure_inter_conull hμI]
  have hcdf_map : ∀ y : ℝ, cdf (μ.map m) y = μ.real (m ⁻¹' Set.Iic y) := fun y => by
    rw [cdf_eq_real, Measure.real, Measure.map_apply hm_meas measurableSet_Iic, Measure.real]
  set q := AsymptoticStatistics.EmpiricalProcess.cdfQuantile μ p with hq_def
  obtain ⟨hq_ge, hq_lt⟩ := AsymptoticStatistics.EmpiricalProcess.cdfQuantile_spec μ hp0 hp1
  rw [← hq_def] at hq_ge hq_lt
  -- Step A: `q ∈ I`.
  have hqI : q ∈ I := by
    have ha : ∃ a ∈ I, a ≤ q := by
      by_contra hno
      push Not at hno
      have hempty : Set.Iic q ∩ I = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hz hzI; exact absurd hz (not_le.mpr (hno z hzI))
      have h0 : cdf μ q = 0 := by rw [cdf_eq_real, ← hreal, hempty, measureReal_empty]
      linarith
    have hb : ∃ b ∈ I, q ≤ b := by
      by_contra hno
      push Not at hno
      have hsub : I ⊆ Set.Iio q := fun z hz => hno z hz
      have h1 : μ.real (Set.Iio q) = 1 :=
        calc μ.real (Set.Iio q) = μ.real (Set.Iio q ∩ I) := (hreal _).symm
          _ = μ.real I := by rw [Set.inter_eq_right.mpr hsub]
          _ = μ.real (Set.univ ∩ I) := by rw [Set.univ_inter]
          _ = μ.real Set.univ := hreal _
          _ = 1 := probReal_univ
      linarith
    obtain ⟨a, haI, haq⟩ := ha
    obtain ⟨b, hbI, hqb⟩ := hb
    exact hI.out haI hbI ⟨haq, hqb⟩
  refine ⟨hqI, ?_⟩
  set q_m := AsymptoticStatistics.EmpiricalProcess.cdfQuantile (μ.map m) p with hqm_def
  -- Upper bound.
  have hqm_le : q_m ≤ m q := by
    refine csInf_le (hbdd (μ.map m)) ?_
    show p ≤ cdf (μ.map m) (m q)
    rw [hcdf_map, ← hreal]
    refine hq_ge.trans ?_
    rw [cdf_eq_real, ← hreal]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => ?_)
    exact ⟨hm_mono hz.2 hqI hz.1, hz.2⟩
  -- Lower bound.
  have hmq_le : m q ≤ q_m := by
    by_contra hlt
    push Not at hlt
    have hspec := (AsymptoticStatistics.EmpiricalProcess.cdfQuantile_spec (μ.map m) hp0 hp1).1
    rw [← hqm_def, hcdf_map, ← hreal] at hspec
    have hev : ∀ᶠ z in 𝓝[I] q, q_m < m z := (hm_cont q hqI).eventually (Ioi_mem_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hsub : m ⁻¹' Set.Iic q_m ∩ I ⊆ Set.Iic (q - δ) := by
      intro z ⟨hz, hzI⟩
      simp only [Set.mem_preimage, Set.mem_Iic] at hz ⊢
      by_contra hgt
      push Not at hgt
      by_cases hzq : q ≤ z
      · have := hm_mono hqI hzI hzq; linarith
      · push Not at hzq
        have hmem : z ∈ Metric.ball q δ ∩ I := by
          refine ⟨?_, hzI⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        have := hball hmem
        simp only [Set.mem_ofPred_eq] at this
        linarith
    have hle : p ≤ cdf μ (q - δ) := by
      rw [cdf_eq_real]
      exact hspec.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
    have : q ≤ q - δ := csInf_le (hbdd μ) hle
    linarith
  exact le_antisymm hqm_le hmq_le

end Hansen_METRICS.Ch10
