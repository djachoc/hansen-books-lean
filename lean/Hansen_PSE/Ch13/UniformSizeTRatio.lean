import Hansen_PSE.Ch13.AsymptoticTAndNeymanPearson
import StatLean.HypothesisTesting.ForMathlib.LindebergCLT
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Variance

/-!
PSE Chapter 13: Hypothesis Testing, Uniform Size Control for the t-Ratio Under Moment Bounds.

Formalizes `result_13_17_uniform_size_control_t_ratio`: over the moment- and variance-bounded
null class `momentBoundedNullClass θ₀ r δ B` (`r > 2`, `δ > 0`, `B ≥ (δ + θ₀²)^{r/2}`),
1. `momentBoundedNullClass_nonempty`: `𝓕₀` is nonempty (witnessed by the two-point law on
   `{±√(δ + θ₀²)}`),
2. `result_13_17_uniform_size_control_t_ratio`:
   `lim_{n → ∞} ⨆_{F ∈ 𝓕₀} (F^n).real {x | z_{1-α/2} < |sampleTStat n θ₀ x|} = α`
   (proved by realizing any near-supremum sequence `F_n ∈ 𝓕₀` as an independent row array on
   `Measure.infinitePi`, applying Lyapunov-to-Lindeberg via `lindeberg_clt`, proving a truncated
   triangular WLLN under uniform `(r/2)`-moments for the sample variance denominator, and squeezing),
3. `result_13_17_uniformAsymptoticSize_t_ratio`: `uniformAsymptoticSize` equals `α`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch13

/-- PSE Result (13.17 uniform size control for the t-ratio).
Moment- and variance-bounded nonparametric null class for testing `E[X] = θ₀`: probability measures
`F` on `ℝ` with integrable `|x|^r`, `∫ |x|^r ∂F ≤ B`, `Var[id; F] ≥ δ`, and `∫ x ∂F = θ₀`. -/
def momentBoundedNullClass (θ₀ r δ B : ℝ) : Set (Measure ℝ) :=
  {F : Measure ℝ | IsProbabilityMeasure F ∧
    Integrable (fun x : ℝ => |x| ^ r) F ∧
    (∫ x : ℝ, |x| ^ r ∂F) ≤ B ∧
    δ ≤ Var[id; F] ∧
    (∫ x : ℝ, x ∂F) = θ₀}

/-- PSE Result (13.17 uniform size control for the t-ratio).
Nonemptiness of `momentBoundedNullClass θ₀ r δ B` whenever `r > 2`, `δ > 0`, and
`(δ + θ₀²)^{r/2} ≤ B`, witnessed by the two-point law on `{±√(δ + θ₀²)}` with weights
`(1 ± θ₀ / √(δ + θ₀²)) / 2`. -/
theorem momentBoundedNullClass_nonempty (θ₀ : ℝ) {r δ B : ℝ}
    (_hr : 2 < r) (hδ : 0 < δ) (hB : (δ + θ₀ ^ 2) ^ (r / 2) ≤ B) :
    (momentBoundedNullClass θ₀ r δ B).Nonempty := by
  set s2 : ℝ := δ + θ₀ ^ 2
  have hs2_pos : 0 < s2 := by positivity
  set a : ℝ := Real.sqrt s2
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hs2_pos
  have ha_sq : a ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
  have hθ_lt_a : |θ₀| < a := by
    have : θ₀ ^ 2 < a ^ 2 := by rw [ha_sq]; dsimp [s2]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 ha_pos.le (by rwa [sq_abs])
  have hdiv_lt : |θ₀ / a| < 1 := by
    rw [abs_div, abs_of_pos ha_pos, div_lt_one ha_pos]
    exact hθ_lt_a
  have hdiv_bounds := abs_lt.mp hdiv_lt
  set p : ℝ := (1 + θ₀ / a) / 2
  set q : ℝ := (1 - θ₀ / a) / 2
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hpq_one : p + q = 1 := by dsimp [p, q]; ring
  have hpq_sub : p - q = θ₀ / a := by dsimp [p, q]; ring
  let F : Measure ℝ := ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac (-a)
  have hprob : IsProbabilityMeasure F := by
    refine ⟨?_⟩
    simp only [F, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp_pos.le hq_pos.le, hpq_one, ENNReal.ofReal_one]
  have hint_F : ∀ g : ℝ → ℝ, Continuous g →
      Integrable g F ∧ (∫ x, g x ∂F) = p * g a + q * g (-a) := by
    intro g _hg
    have hi1 : Integrable g (ENNReal.ofReal p • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable g (ENNReal.ofReal q • Measure.dirac (-a)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨hi1.add_measure hi2, ?_⟩
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac _ a, integral_dirac _ (-a)]
    simp [ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le]
  have hr_cont : Continuous (fun x : ℝ => |x| ^ r) :=
    continuous_abs.rpow_const fun _ => Or.inr (by linarith)
  obtain ⟨hInt_r, hVal_r⟩ := hint_F (fun x => |x| ^ r) hr_cont
  have hMom_r : (∫ x : ℝ, |x| ^ r ∂F) ≤ B := by
    rw [hVal_r, abs_neg, abs_of_pos ha_pos]
    have h1 : p * a ^ r + q * a ^ r = a ^ r := by rw [← add_mul, hpq_one, one_mul]
    have h2 : a ^ r = s2 ^ (r / 2) := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs2_pos.le]
      congr 1; ring
    rw [h1, h2]
    exact hB
  obtain ⟨_, hVal_mean⟩ := hint_F id continuous_id
  have hMean : (∫ x : ℝ, x ∂F) = θ₀ := by
    dsimp only [id] at hVal_mean
    rw [hVal_mean]
    have h1 : p * a + q * (-a) = (p - q) * a := by ring
    rw [h1, hpq_sub, div_mul_cancel₀ _ ha_pos.ne']
  obtain ⟨hInt_sq, _⟩ := hint_F (fun x => x ^ 2) (continuous_pow 2)
  have hL2 : MemLp id 2 F :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hInt_sq
  obtain ⟨_, hVal_var⟩ := hint_F (fun x => (x - θ₀) ^ 2)
    ((continuous_id.sub continuous_const).pow 2)
  have hVar : δ ≤ Var[id; F] := by
    rw [variance_eq_integral hL2.aemeasurable]
    change δ ≤ ∫ x, (x - ∫ y, y ∂F) ^ 2 ∂F
    rw [hMean, hVal_var]
    have hcalc : p * (a - θ₀) ^ 2 + q * (-a - θ₀) ^ 2 =
        (p + q) * a ^ 2 - 2 * ((p - q) * a) * θ₀ + (p + q) * θ₀ ^ 2 := by ring
    rw [hcalc, hpq_one, hpq_sub, div_mul_cancel₀ _ ha_pos.ne', ha_sq]
    dsimp [s2]
    linarith
  exact ⟨F, hprob, hInt_r, hMom_r, hVar, hMean⟩

private lemma memLp_two_of_mem_momentBoundedNullClass {θ₀ r δ B : ℝ} (hr : 2 < r)
    {F : Measure ℝ} (hF : F ∈ momentBoundedNullClass θ₀ r δ B) :
    MemLp id 2 F := by
  have : IsProbabilityMeasure F := hF.1
  have hInt_r : Integrable (fun x : ℝ => |x| ^ r) F := hF.2.1
  have hdom : Integrable (fun x : ℝ => 1 + |x| ^ r) F :=
    (integrable_const (1 : ℝ)).add hInt_r
  have hsq : Integrable (fun x : ℝ => x ^ 2) F := by
    refine hdom.mono' (aestronglyMeasurable_id.pow 2) (ae_of_all F fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    by_cases hx1 : |x| ≤ 1
    · have hx2 : x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      have hpos : 0 ≤ |x| ^ r := Real.rpow_nonneg (abs_nonneg x) r
      linarith
    · have hx_gt : 1 < |x| := not_le.mp hx1
      have hpow : |x| ^ (2 : ℝ) ≤ |x| ^ r :=
        Real.rpow_le_rpow_of_exponent_le hx_gt.le hr.le
      have h2 : x ^ 2 = |x| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
      linarith
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq

private lemma abs_sub_rpow_le {x y r : ℝ} (hr : 0 < r) :
    |x - y| ^ r ≤ (2 : ℝ) ^ r * (|x| ^ r + |y| ^ r) := by
  set m : ℝ := max |x| |y|
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg x) (le_max_left _ _)
  have hsub_le : |x - y| ≤ 2 * m := by
    have h1 := abs_sub x y
    have h2 : |x| ≤ m := le_max_left _ _
    have h3 : |y| ≤ m := le_max_right _ _
    linarith
  have hrpow1 : |x - y| ^ r ≤ (2 * m) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) hsub_le hr.le
  rw [Real.mul_rpow zero_le_two hm_nn] at hrpow1
  have hm_rpow : m ^ r ≤ |x| ^ r + |y| ^ r := by
    rcases max_cases |x| |y| with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (abs_nonneg y) r]
    · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (abs_nonneg x) r]
  exact hrpow1.trans (mul_le_mul_of_nonneg_left hm_rpow (Real.rpow_nonneg zero_le_two r))

private lemma le_rpow_mul_rpow_of_lt {M w s : ℝ} (hM : 0 < M) (hw : M < w) (hs : 1 < s) :
    w ≤ M ^ (1 - s) * w ^ s := by
  have hw_pos : 0 < w := lt_trans hM hw
  have hdiv_ge : 1 ≤ w / M := (one_le_div hM).mpr hw.le
  have hpow_ge : 1 ≤ (w / M) ^ (s - 1) := Real.one_le_rpow hdiv_ge (by linarith)
  calc w = w * 1 := (mul_one w).symm
    _ ≤ w * (w / M) ^ (s - 1) := mul_le_mul_of_nonneg_left hpow_ge hw_pos.le
    _ = M ^ (1 - s) * w ^ s := by
      rw [div_eq_mul_inv, Real.mul_rpow hw_pos.le (inv_nonneg.mpr hM.le),
        Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, show -(s - 1) = 1 - s from by ring,
        ← mul_assoc]
      have hw1 : w * w ^ (s - 1) = w ^ s := by
        nth_rw 1 [← Real.rpow_one w]
        rw [← Real.rpow_add hw_pos]
        congr 1; ring
      rw [hw1, mul_comm]

private lemma standardized_array_clt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r C_r : ℝ} (hr : 2 < r) (_hCr_pos : 0 < C_r)
    (U : (n : ℕ) → Fin n → Ω → ℝ)
    (hU_meas : ∀ n i, Measurable (U n i))
    (hU_indep : ∀ n, iIndepFun (U n) P)
    (hU_L2 : ∀ n i, MemLp (U n i) 2 P)
    (hU_mean : ∀ n i, (∫ ω, U n i ω ∂P) = 0)
    (hU_var : ∀ n i, Var[U n i; P] = 1)
    (hU_rpow : ∀ n (i : Fin n),
      Integrable (fun ω => |U n i ω| ^ r) P ∧ (∫ ω, |U n i ω| ^ r ∂P) ≤ C_r) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => ∑ i : Fin n, (Real.sqrt (n : ℝ))⁻¹ * U n i ω)
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  let X_arr : (n : ℕ) → Fin n → Ω → ℝ := fun n i ω => (Real.sqrt (n : ℝ))⁻¹ * U n i ω
  have hX_meas : ∀ n i, Measurable (X_arr n i) :=
    fun n i => (hU_meas n i).const_mul _
  have hX_indep : ∀ n, iIndepFun (X_arr n) P :=
    fun n => (hU_indep n).comp (fun _ u => (Real.sqrt (n : ℝ))⁻¹ * u)
      (fun _ => measurable_const_mul _)
  have hX_L2 : ∀ n i, MemLp (X_arr n i) 2 P :=
    fun n i => (hU_L2 n i).const_mul _
  have hX_mean : ∀ n i, (∫ ω, X_arr n i ω ∂P) = 0 := by
    intro n i; dsimp [X_arr]; rw [integral_const_mul, hU_mean n i, mul_zero]
  have hX_var : Tendsto (fun n => ∑ i : Fin n, Var[X_arr n i; P]) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm : ∀ i : Fin n, Var[X_arr n i; P] = (n : ℝ)⁻¹ := by
      intro i
      dsimp [X_arr]
      rw [variance_const_mul, hU_var n i, mul_one, inv_pow, Real.sq_sqrt hn_rpos.le]
    simp_rw [hterm]
    simp [hn_rpos.ne']
  have hX_lin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∑ i : Fin n,
        ∫ ω in {ω | ε < |X_arr n i ω|}, (X_arr n i ω) ^ 2 ∂P) atTop (𝓝 0) := by
    intro ε hε
    have hexp_lim : Tendsto (fun n : ℕ =>
        ε ^ (2 - r) * C_r * ((n : ℝ) ^ (-(r / 2 - 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(r / 2 - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (ε ^ (2 - r) * C_r)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ =>
        integral_nonneg fun ω => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm_le : ∀ i : Fin n,
        (∫ ω in {ω | ε < |X_arr n i ω|}, (X_arr n i ω) ^ 2 ∂P) ≤
          ε ^ (2 - r) * ((n : ℝ) ^ (-r / 2)) * C_r := by
      intro i
      have hXr_eq : ∀ ω : Ω, |X_arr n i ω| ^ r = ((n : ℝ) ^ (-r / 2)) * |U n i ω| ^ r := by
        intro ω
        dsimp [X_arr]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _)]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_rpos.le, ← Real.rpow_mul hn_rpos.le]
        congr 1; ring
      have hInt_Xr : Integrable (fun ω => ε ^ (2 - r) * |X_arr n i ω| ^ r) P := by
        have h := ((hU_rpow n i).1.const_mul ((n : ℝ) ^ (-r / 2))).const_mul (ε ^ (2 - r))
        refine h.congr (ae_of_all _ fun ω => ?_)
        dsimp only
        rw [hXr_eq ω]
      have hset_le : (∫ ω in {ω | ε < |X_arr n i ω|}, (X_arr n i ω) ^ 2 ∂P) ≤
          ∫ ω, ε ^ (2 - r) * |X_arr n i ω| ^ r ∂P := by
        calc (∫ ω in {ω | ε < |X_arr n i ω|}, (X_arr n i ω) ^ 2 ∂P)
            ≤ ∫ ω in {ω | ε < |X_arr n i ω|}, ε ^ (2 - r) * |X_arr n i ω| ^ r ∂P := by
              refine setIntegral_mono_on
                ((hX_L2 n i).integrable_sq.integrableOn) hInt_Xr.integrableOn
                (measurableSet_lt measurable_const (hX_meas n i).abs) fun ω hω => ?_
              simp only [Set.mem_ofPred_eq] at hω
              have hx_pos : 0 < |X_arr n i ω| := lt_trans hε hω
              have h1 := le_rpow_mul_rpow_of_lt (M := ε ^ (2 : ℝ))
                (w := |X_arr n i ω| ^ (2 : ℝ)) (s := r / 2)
                (Real.rpow_pos_of_pos hε 2)
                (Real.rpow_lt_rpow hε.le hω zero_lt_two) (by linarith)
              have hlhs_eq : |X_arr n i ω| ^ (2 : ℝ) = (X_arr n i ω) ^ 2 := by
                rw [Real.rpow_two, sq_abs]
              have hrhs_eq : (ε ^ (2 : ℝ)) ^ (1 - r / 2) * (|X_arr n i ω| ^ (2 : ℝ)) ^ (r / 2) =
                  ε ^ (2 - r) * |X_arr n i ω| ^ r := by
                rw [← Real.rpow_mul hε.le, ← Real.rpow_mul hx_pos.le,
                  show (2 : ℝ) * (1 - r / 2) = 2 - r from by ring,
                  show (2 : ℝ) * (r / 2) = r from by ring]
              rwa [hrhs_eq, hlhs_eq] at h1
          _ ≤ ∫ ω, ε ^ (2 - r) * |X_arr n i ω| ^ r ∂P :=
              setIntegral_le_integral hInt_Xr (ae_of_all _ fun ω => by positivity)
      have hfull_eq : (∫ ω, ε ^ (2 - r) * |X_arr n i ω| ^ r ∂P) =
          ε ^ (2 - r) * ((n : ℝ) ^ (-r / 2)) * ∫ ω, |U n i ω| ^ r ∂P := by
        simp_rw [hXr_eq, ← mul_assoc]
        rw [integral_const_mul]
      calc (∫ ω in {ω | ε < |X_arr n i ω|}, (X_arr n i ω) ^ 2 ∂P)
          ≤ ε ^ (2 - r) * ((n : ℝ) ^ (-r / 2)) * ∫ ω, |U n i ω| ^ r ∂P :=
            hset_le.trans hfull_eq.le
        _ ≤ ε ^ (2 - r) * ((n : ℝ) ^ (-r / 2)) * C_r :=
            mul_le_mul_of_nonneg_left (hU_rpow n i).2 (by positivity)
    calc (∑ i : Fin n, ∫ ω in {ω | ε < |X_arr n i ω|}, (X_arr n i ω) ^ 2 ∂P)
        ≤ ∑ _i : Fin n, ε ^ (2 - r) * ((n : ℝ) ^ (-r / 2)) * C_r :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = ε ^ (2 - r) * C_r * ((n : ℝ) * (n : ℝ) ^ (-r / 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = ε ^ (2 - r) * C_r * ((n : ℝ) ^ (-(r / 2 - 1))) := by
          congr 1
          nth_rw 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_rpos]
          congr 1; ring
  have hZ_std : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact StatLean.HypothesisTesting.lindeberg_clt
    hX_meas hX_indep hX_L2 hX_mean hX_var hX_lin hZ_std

private lemma standardized_array_wlln_sq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r C_r : ℝ} (hr : 2 < r) (_hCr_pos : 0 < C_r)
    (U : (n : ℕ) → Fin n → Ω → ℝ)
    (hU_meas : ∀ n i, Measurable (U n i))
    (hU_indep : ∀ n, iIndepFun (U n) P)
    (hU_L2 : ∀ n i, MemLp (U n i) 2 P)
    (hU_mean : ∀ n i, (∫ ω, U n i ω ∂P) = 0)
    (hU_var : ∀ n i, Var[U n i; P] = 1)
    (hU_rpow : ∀ n (i : Fin n),
      Integrable (fun ω => |U n i ω| ^ r) P ∧ (∫ ω, |U n i ω| ^ r ∂P) ≤ C_r) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) => if n = 0 then (1 : ℝ) else (n : ℝ)⁻¹ * ∑ i : Fin n, (U n i ω) ^ 2)
      atTop (fun _ => (1 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h0 : Tendsto (fun n : ℕ =>
      (P {ω | ε ≤ ‖(if n = 0 then (1 : ℝ) else (n : ℝ)⁻¹ * ∑ i : Fin n, (U n i ω) ^ 2) - 1‖}).toReal)
      atTop (𝓝 0) →
      Tendsto (fun n : ℕ =>
        P {ω | ε ≤ ‖(if n = 0 then (1 : ℝ) else (n : ℝ)⁻¹ * ∑ i : Fin n, (U n i ω) ^ 2) - 1‖})
        atTop (𝓝 0) := by
    intro hreal
    have hconv := ENNReal.tendsto_ofReal hreal
    rw [ENNReal.ofReal_zero] at hconv
    refine hconv.congr fun n => ?_
    exact ENNReal.ofReal_toReal (measure_ne_top P _)
  apply h0
  rw [Metric.tendsto_atTop]
  intro η hη
  set τ : ℝ := min (ε / 4) (ε * η / 4)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  have hM_lim : Tendsto (fun M : ℝ => M ^ (-(r / 2 - 1)) * C_r) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < r / 2 - 1)).mul_const C_r
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hM_lim.eventually_lt_const hτ_pos)
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_tail_lt : M ^ (1 - r / 2) * C_r < τ := by
    have h := hM₀ M (le_max_right _ _)
    rwa [show -(r / 2 - 1) = 1 - r / 2 from by ring] at h
  have hN_lim : Tendsto (fun n : ℕ => M ^ 2 / ((n : ℝ) * (ε / 4) ^ 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (M ^ 2 / (ε / 4) ^ 2)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hN_lim.eventually_lt_const (show (0 : ℝ) < η / 2 by positivity))
  refine ⟨max 1 N₁, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hn_ne0 : n ≠ 0 := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [ite_eq_right hn_ne0, Real.norm_eq_abs]
  let W : Fin n → Ω → ℝ := fun i ω => (U n i ω) ^ 2
  let W_bdd : Fin n → Ω → ℝ := fun i ω => if W i ω ≤ M then W i ω else 0
  let W_tail : Fin n → Ω → ℝ := fun i ω => if W i ω ≤ M then 0 else W i ω
  have hW_split : ∀ i ω, W i ω = W_bdd i ω + W_tail i ω := by
    intro i ω; dsimp [W_bdd, W_tail]; split_ifs <;> ring
  have hWbdd_meas : ∀ i, Measurable (W_bdd i) := fun i =>
    Measurable.ite (measurableSet_le ((hU_meas n i).pow_const 2) measurable_const)
      ((hU_meas n i).pow_const 2) measurable_const
  have hWbdd_indep : iIndepFun W_bdd P :=
    (hU_indep n).comp (fun _ u => if u ^ 2 ≤ M then u ^ 2 else 0)
      (fun _ => Measurable.ite (measurableSet_le (measurable_id.pow_const 2) measurable_const)
        (measurable_id.pow_const 2) measurable_const)
  have hWbdd_L2 : ∀ i, MemLp (W_bdd i) 2 P := fun i =>
    MemLp.of_bound (hWbdd_meas i).aestronglyMeasurable M (ae_of_all _ fun ω => by
      dsimp [W_bdd, W]
      split_ifs with hle
      · rwa [abs_of_nonneg (sq_nonneg (U n i ω))]
      · simp [hM_pos.le])
  have hW_int : ∀ i, Integrable (W i) P := fun i => (hU_L2 n i).integrable_sq
  have hWbdd_int : ∀ i, Integrable (W_bdd i) P := fun i => (hWbdd_L2 i).integrable one_le_two
  have hWtail_int : ∀ i, Integrable (W_tail i) P := fun i => by
    have heq : W_tail i = fun ω => W i ω - W_bdd i ω := by
      funext ω; linarith [hW_split i ω]
    rw [heq]; exact (hW_int i).sub (hWbdd_int i)
  have hW_mean1 : ∀ i, (∫ ω, W i ω ∂P) = 1 := by
    intro i
    have hv := (hU_var n i).symm
    rw [variance_eq_integral (hU_meas n i).aemeasurable, hU_mean n i] at hv
    simpa [W] using hv.symm
  have hWtail_mean_le : ∀ i, (∫ ω, W_tail i ω ∂P) ≤ M ^ (1 - r / 2) * C_r := by
    intro i
    have hpt : ∀ ω, W_tail i ω ≤ M ^ (1 - r / 2) * |U n i ω| ^ r := by
      intro ω
      dsimp [W_tail, W]
      split_ifs with hle
      · positivity
      · have hgt : M < (U n i ω) ^ 2 := not_le.mp hle
        have h1 := le_rpow_mul_rpow_of_lt hM_pos hgt (s := r / 2) (by linarith)
        have h2 : ((U n i ω) ^ 2) ^ (r / 2) = |U n i ω| ^ r := by
          rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; ring
        rwa [h2] at h1
    calc (∫ ω, W_tail i ω ∂P)
        ≤ ∫ ω, M ^ (1 - r / 2) * |U n i ω| ^ r ∂P :=
          integral_mono (hWtail_int i) ((hU_rpow n i).1.const_mul _) hpt
      _ = M ^ (1 - r / 2) * ∫ ω, |U n i ω| ^ r ∂P := integral_const_mul _ _
      _ ≤ M ^ (1 - r / 2) * C_r :=
          mul_le_mul_of_nonneg_left (hU_rpow n i).2 (by positivity)
  let S_bdd : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, W_bdd i ω
  let S_tail : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, W_tail i ω
  have hSbdd_L2 : MemLp S_bdd 2 P :=
    (memLp_finsetSum Finset.univ fun i _ => hWbdd_L2 i).const_mul _
  have hStail_int : Integrable S_tail P :=
    (integrable_finsetSum Finset.univ fun i _ => hWtail_int i).const_mul _
  have hStail_mean_le : (∫ ω, S_tail ω ∂P) ≤ M ^ (1 - r / 2) * C_r := by
    dsimp [S_tail]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hWtail_int i]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ ω, W_tail i ω ∂P)
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (M ^ (1 - r / 2) * C_r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hWtail_mean_le i)
            (inv_nonneg.mpr hn_rpos.le)
      _ = M ^ (1 - r / 2) * C_r := by simp [hn_rpos.ne']
  have hStail_mean_nn : 0 ≤ ∫ ω, S_tail ω ∂P :=
    integral_nonneg fun ω => mul_nonneg (inv_nonneg.mpr hn_rpos.le)
      (Finset.sum_nonneg fun i _ => by dsimp [W_tail, W]; split_ifs <;> positivity)
  have hsum_mean1 : (∫ ω, S_bdd ω ∂P) + (∫ ω, S_tail ω ∂P) = 1 := by
    rw [← integral_add (hSbdd_L2.integrable one_le_two) hStail_int]
    have hfn : (fun ω => S_bdd ω + S_tail ω) = fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω := by
      funext ω; dsimp [S_bdd, S_tail]; rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [← hW_split]
    rw [hfn, integral_const_mul, integral_finsetSum Finset.univ fun i _ => hW_int i]
    simp_rw [hW_mean1]
    simp [hn_rpos.ne']
  have hincl : {ω | ε ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, (U n i ω) ^ 2) - 1|} ⊆
      {ω | ε / 4 ≤ |S_bdd ω - ∫ ω', S_bdd ω' ∂P|} ∪ {ω | ε / 2 ≤ S_tail ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hsplit_ω : (n : ℝ)⁻¹ * ∑ i : Fin n, (U n i ω) ^ 2 = S_bdd ω + S_tail ω := by
      dsimp [S_bdd, S_tail, W]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => hW_split i ω
    have hStail_nn : 0 ≤ S_tail ω :=
      mul_nonneg (inv_nonneg.mpr hn_rpos.le)
        (Finset.sum_nonneg fun i _ => by dsimp [W_tail, W]; split_ifs <;> positivity)
    have hτ_le1 : τ ≤ ε / 4 := min_le_left _ _
    have habs_bdd := abs_lt.mp h1
    have hdiff_lt : |(S_bdd ω + S_tail ω) - 1| < ε := by
      rw [← hsum_mean1]
      rw [abs_lt]
      constructor <;> linarith [hM_tail_lt, hStail_mean_le]
    rw [hsplit_ω] at hω
    linarith
  have hVar_Sbdd : Var[S_bdd; P] ≤ M ^ 2 / (n : ℝ) := by
    dsimp [S_bdd]
    have hsum_fn : (fun ω => ∑ i : Fin n, W_bdd i ω) = ∑ i : Fin n, W_bdd i := by
      ext ω; simp
    rw [variance_const_mul, hsum_fn,
      ProbabilityTheory.IndepFun.variance_sum (s := Finset.univ)
        (fun i _ => hWbdd_L2 i) (fun i _ j _ hij => hWbdd_indep.indepFun hij)]
    have hterm_v : ∀ i : Fin n, Var[W_bdd i; P] ≤ M ^ 2 := by
      intro i
      calc Var[W_bdd i; P] ≤ ∫ ω, (W_bdd i ω) ^ 2 ∂P :=
            variance_le_expectation_sq (hWbdd_meas i).aestronglyMeasurable
        _ ≤ ∫ _ω, M ^ 2 ∂P := by
            refine integral_mono (hWbdd_L2 i).integrable_sq (integrable_const _) fun ω => ?_
            dsimp [W_bdd, W]
            split_ifs with hle
            · nlinarith [sq_nonneg (U n i ω)]
            · simp [sq_nonneg M]
        _ = M ^ 2 := by simp
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[W_bdd i; P]
        ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _i : Fin n, M ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_v i) (sq_nonneg _)
      _ = M ^ 2 / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_rpos.ne']
  have hcheb : P.real {ω | ε / 4 ≤ |S_bdd ω - ∫ ω', S_bdd ω' ∂P|} < η / 2 := by
    have hc := ProbabilityTheory.meas_ge_le_variance_div_sq hSbdd_L2 (c := ε / 4) (by positivity)
    have hc_real : P.real {ω | ε / 4 ≤ |S_bdd ω - P[S_bdd]|} ≤
        Var[S_bdd; P] / (ε / 4) ^ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
      rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
        ← measureReal_def] at h1
    have hlt_N := hN₁ n hnN₁
    have hbound : Var[S_bdd; P] / (ε / 4) ^ 2 ≤ M ^ 2 / ((n : ℝ) * (ε / 4) ^ 2) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hVar_Sbdd (sq_nonneg _)
    exact lt_of_le_of_lt (hc_real.trans hbound) hlt_N
  have hmarkov : P.real {ω | ε / 2 ≤ S_tail ω} < η / 2 := by
    have hnn_ae : 0 ≤ᵐ[P] S_tail := ae_of_all _ fun ω =>
      mul_nonneg (inv_nonneg.mpr hn_rpos.le)
        (Finset.sum_nonneg fun i _ => by dsimp [W_tail, W]; split_ifs <;> positivity)
    have hm := mul_meas_ge_le_integral_of_nonneg hnn_ae hStail_int (ε / 2)
    have hτ_le2 : τ ≤ ε * η / 4 := min_le_right _ _
    have hlt1 : (ε / 2) * P.real {ω | ε / 2 ≤ S_tail ω} < (ε / 2) * (η / 2) := by
      calc (ε / 2) * P.real {ω | ε / 2 ≤ S_tail ω}
          ≤ ∫ ω, S_tail ω ∂P := hm
        _ ≤ M ^ (1 - r / 2) * C_r := hStail_mean_le
        _ < τ := hM_tail_lt
        _ ≤ ε * η / 4 := hτ_le2
        _ = (ε / 2) * (η / 2) := by ring
    exact lt_of_mul_lt_mul_left hlt1 (by positivity)
  calc (P {ω | ε ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, (U n i ω) ^ 2) - 1|}).toReal
      = P.real {ω | ε ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, (U n i ω) ^ 2) - 1|} := rfl
    _ ≤ P.real ({ω | ε / 4 ≤ |S_bdd ω - ∫ ω', S_bdd ω' ∂P|} ∪ {ω | ε / 2 ≤ S_tail ω}) :=
        measureReal_mono hincl
    _ ≤ P.real {ω | ε / 4 ≤ |S_bdd ω - ∫ ω', S_bdd ω' ∂P|} +
        P.real {ω | ε / 2 ≤ S_tail ω} := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hcheb hmarkov
    _ = η := add_halves η

private lemma standardized_array_wlln_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : (n : ℕ) → Fin n → Ω → ℝ)
    (hU_indep : ∀ n, iIndepFun (U n) P)
    (hU_L2 : ∀ n i, MemLp (U n i) 2 P)
    (hU_mean : ∀ n i, (∫ ω, U n i ω ∂P) = 0)
    (hU_var : ∀ n i, Var[U n i; P] = 1) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) => (n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω) atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hdom : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) * ε ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (ε ^ 2)⁻¹
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Ubar : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω
  have hUbar_L2 : MemLp Ubar 2 P :=
    (memLp_finsetSum Finset.univ fun i _ => hU_L2 n i).const_mul _
  have hUbar_mean : P[Ubar] = 0 := by
    dsimp [Ubar]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hU_L2 n i).integrable one_le_two]
    simp_rw [hU_mean n]
    simp
  have hUbar_var : Var[Ubar; P] = (n : ℝ)⁻¹ := by
    dsimp [Ubar]
    have hsum_fn : (fun ω => ∑ i : Fin n, U n i ω) = ∑ i : Fin n, U n i := by
      ext ω; simp
    rw [variance_const_mul, hsum_fn,
      ProbabilityTheory.IndepFun.variance_sum (s := Finset.univ)
        (fun i _ => hU_L2 n i) (fun i _ j _ hij => (hU_indep n).indepFun hij)]
    simp_rw [hU_var n]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn_rpos.ne']
  have hc := ProbabilityTheory.meas_ge_le_variance_div_sq hUbar_L2 hε
  rw [hUbar_mean, hUbar_var] at hc
  have hrw : (n : ℝ)⁻¹ / ε ^ 2 = 1 / ((n : ℝ) * ε ^ 2) := by
    field_simp [hn_rpos.ne', hε.ne']
  rw [hrw] at hc
  simpa [Ubar, Real.norm_eq_abs] using hc

private lemma row_stdDev_tendstoInMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ₀ : ℝ) (σ : ℕ → ℝ) (hσ_pos : ∀ n, 0 < σ n)
    (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (hwlln_U2 : TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) =>
        if n = 0 then (1 : ℝ) else (n : ℝ)⁻¹ * ∑ i : Fin n, ((Y n i ω - θ₀) / σ n) ^ 2)
      atTop (fun _ => (1 : ℝ)))
    (hwlln_Ubar : TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) => (n : ℝ)⁻¹ * ∑ i : Fin n, (Y n i ω - θ₀) / σ n)
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) =>
        if n < 2 then (1 : ℝ) else Hansen_PSE.Ch06.sampleStdDev (Y n) ω / σ n)
      atTop (fun _ => (1 : ℝ)) := by
  let A : ℕ → Ω → ℝ := fun n ω =>
    if n = 0 then (1 : ℝ) else (n : ℝ)⁻¹ * ∑ i : Fin n, ((Y n i ω - θ₀) / σ n) ^ 2
  let B : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, (Y n i ω - θ₀) / σ n
  let R : ℕ → ℝ := fun n => if n < 2 then (1 : ℝ) else (n : ℝ) / ((n : ℝ) - 1)
  have hR_lim : Tendsto R atTop (𝓝 1) := by
    have hev : (fun n : ℕ => (1 - (n : ℝ)⁻¹)⁻¹) =ᶠ[atTop] R := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlt : ¬ n < 2 := not_lt.mpr hn
      dsimp only [R]
      rw [ite_eq_right hlt]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    refine Tendsto.congr' hev ?_
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using hinv.inv₀ (by norm_num)
  have hvar_inm : TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) => R n * (A n ω - (B n ω) ^ 2))
      atTop (fun _ => (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    set η : ℝ := min (1 / 4) (ε / 8)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hA := (tendstoInMeasure_iff_norm.mp hwlln_U2) η hη_pos
    have hB := (tendstoInMeasure_iff_norm.mp hwlln_Ubar) (Real.sqrt η) (Real.sqrt_pos.mpr hη_pos)
    have hsum : Tendsto (fun n => P {ω | η ≤ ‖A n ω - 1‖} +
        P {ω | Real.sqrt η ≤ ‖B n ω - 0‖}) atTop (𝓝 0) := by
      have h := hA.add hB
      rwa [add_zero] at h
    have hR_ev : ∀ᶠ n in atTop, |R n - 1| < η := by
      have h := (Metric.tendsto_nhds.mp hR_lim) η hη_pos
      filter_upwards [h] with n hn
      rwa [Real.dist_eq] at hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hR_ev] with n hnR
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot
    have hA_lt : |A n ω - 1| < η := by
      have h := not_le.mp fun hc => hnot (Or.inl hc)
      rwa [Real.norm_eq_abs] at h
    have hB_lt : |B n ω| < Real.sqrt η := by
      have h := not_le.mp fun hc => hnot (Or.inr hc)
      simpa [Real.norm_eq_abs] using h
    have hB2_lt : (B n ω) ^ 2 < η := by
      have h1 : |B n ω| ^ 2 < (Real.sqrt η) ^ 2 :=
        pow_lt_pow_left₀ hB_lt (abs_nonneg _) two_ne_zero
      rwa [sq_abs, Real.sq_sqrt hη_pos.le] at h1
    have hR_abs := abs_lt.mp hnR
    have hA_abs := abs_lt.mp hA_lt
    have hη_le1 : η ≤ 1 / 4 := min_le_left _ _
    have hη_le2 : η ≤ ε / 8 := min_le_right _ _
    have hR_pos : 0 < R n := by linarith
    have hR_le2 : R n ≤ 2 := by linarith
    have hdiff_id : R n * (A n ω - (B n ω) ^ 2) - 1 =
        R n * ((A n ω - 1) - (B n ω) ^ 2) + (R n - 1) := by ring
    have hprod_lt : |R n * ((A n ω - 1) - (B n ω) ^ 2)| < 4 * η := by
      rw [abs_mul, abs_of_pos hR_pos]
      have hsub_abs : |(A n ω - 1) - (B n ω) ^ 2| < 2 * η := by
        rw [abs_lt]
        constructor <;> linarith [sq_nonneg (B n ω)]
      nlinarith
    have htot_lt : |R n * (A n ω - (B n ω) ^ 2) - 1| < ε := by
      rw [hdiff_id]
      have htri := abs_add_le (R n * ((A n ω - 1) - (B n ω) ^ 2)) (R n - 1)
      linarith
    rw [Real.norm_eq_abs] at hω
    linarith
  have hsqrt_inm := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const
    Real.continuous_sqrt.continuousAt hvar_inm
  rw [Real.sqrt_one] at hsqrt_inm
  refine hsqrt_inm.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn_ge2
  refine ae_of_all _ fun ω => ?_
  have hn2 : ¬ n < 2 := not_lt.mpr hn_ge2
  have hn_ne0 : n ≠ 0 := by omega
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge2
    linarith
  dsimp only [R, A, B]
  rw [ite_eq_right hn2, ite_eq_right hn_ne0, ite_eq_right hn2]
  have hid_var := Hansen_PSE.Ch06.pluginSampleVar_eq_sub hn_pos (Y n) θ₀ ω
  unfold Hansen_PSE.Ch06.pluginSampleVar Hansen_PSE.Ch06.knownMeanSampleVar at hid_var
  have hU2_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ((Y n i ω - θ₀) / σ n) ^ 2 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y n i ω - θ₀) ^ 2) / (σ n) ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
    ring
  have hUbar_eq : ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y n i ω - θ₀) / σ n) =
      (Hansen_PSE.Ch06.sampleMean (Y n) ω - θ₀) / σ n := by
    unfold Hansen_PSE.Ch06.sampleMean
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_rpos.ne', (hσ_pos n).ne']
  have hsvar_eq : ((n : ℝ) / ((n : ℝ) - 1)) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ((Y n i ω - θ₀) / σ n) ^ 2 -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y n i ω - θ₀) / σ n) ^ 2) =
      Hansen_PSE.Ch06.sampleVar (Y n) ω / (σ n) ^ 2 := by
    rw [hU2_eq, hUbar_eq, div_pow, ← sub_div, ← hid_var]
    unfold Hansen_PSE.Ch06.sampleVar
    field_simp [hn_rpos.ne', hn1_pos.ne', (hσ_pos n).ne']
  rw [hsvar_eq, Real.sqrt_div (Hansen_PSE.Ch06.sampleVar_nonneg _ _),
    Real.sqrt_sq (hσ_pos n).le, ← Hansen_PSE.Ch06.sampleStdDev]

private theorem tStat_tendsto_alpha_of_row_array
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {θ₀ r δ B α : ℝ} (hr : 2 < r) (hδ : 0 < δ) (hB : (δ + θ₀ ^ 2) ^ (r / 2) ≤ B)
    (hα0 : 0 < α) (hα1 : α < 1)
    (F_seq : ℕ → momentBoundedNullClass θ₀ r δ B)
    (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (hY_meas : ∀ n i, Measurable (Y n i))
    (hY_indep : ∀ n, iIndepFun (Y n) P)
    (hY_law : ∀ n i, HasLaw (Y n i) (F_seq n).1 P) :
    let z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
    Tendsto (fun n : ℕ => P.real {ω | z < |tStat (Y n) θ₀ ω|})
      atTop (𝓝 α) := by
  dsimp only
  have hF_prob : ∀ n, IsProbabilityMeasure (F_seq n).1 := fun n => (F_seq n).2.1
  have hF_int : ∀ n, Integrable (fun x : ℝ => |x| ^ r) (F_seq n).1 := fun n => (F_seq n).2.2.1
  have hF_mom : ∀ n, (∫ x : ℝ, |x| ^ r ∂(F_seq n).1) ≤ B := fun n => (F_seq n).2.2.2.1
  have hF_var : ∀ n, δ ≤ Var[id; (F_seq n).1] := fun n => (F_seq n).2.2.2.2.1
  have hF_mean : ∀ n, (∫ x : ℝ, x ∂(F_seq n).1) = θ₀ := fun n => (F_seq n).2.2.2.2.2
  have hF_L2 : ∀ n, MemLp id 2 (F_seq n).1 :=
    fun n => memLp_two_of_mem_momentBoundedNullClass hr (F_seq n).2
  let σ : ℕ → ℝ := fun n => Real.sqrt (Var[id; (F_seq n).1])
  have hσ_ge : ∀ n, Real.sqrt δ ≤ σ n :=
    fun n => Real.sqrt_le_sqrt (hF_var n)
  have hσ_pos : ∀ n, 0 < σ n :=
    fun n => lt_of_lt_of_le (Real.sqrt_pos.mpr hδ) (hσ_ge n)
  let U : (n : ℕ) → Fin n → Ω → ℝ := fun n i ω => (Y n i ω - θ₀) / σ n
  have hU_meas : ∀ n i, Measurable (U n i) :=
    fun n i => ((hY_meas n i).sub_const θ₀).div_const (σ n)
  have hU_indep : ∀ n, iIndepFun (U n) P :=
    fun n => (hY_indep n).comp (fun _ x => (x - θ₀) / σ n)
      (fun _ => (measurable_id.sub_const θ₀).div_const (σ n))
  have hY_L2 : ∀ n i, MemLp (Y n i) 2 P := by
    intro n i
    have hid : IdentDistrib id (Y n i) (F_seq n).1 P :=
      ⟨aemeasurable_id, (hY_meas n i).aemeasurable,
        Measure.map_id.trans (hY_law n i).map_eq.symm⟩
    exact hid.memLp_snd (hF_L2 n)
  have hU_L2 : ∀ n i, MemLp (U n i) 2 P := by
    intro n i
    have h := ((hY_L2 n i).sub (memLp_const θ₀)).const_mul (σ n)⁻¹
    refine (memLp_congr_ae (ae_of_all _ fun ω => ?_)).mp h
    dsimp [U]; ring
  have hU_mean : ∀ n i, (∫ ω, U n i ω ∂P) = 0 := by
    intro n i
    have hY_int : Integrable (Y n i) P := (hY_L2 n i).integrable one_le_two
    have hYm : (∫ ω, Y n i ω ∂P) = θ₀ := by
      change (∫ ω, id (Y n i ω) ∂P) = θ₀
      rw [← integral_map (hY_meas n i).aemeasurable aestronglyMeasurable_id,
        (hY_law n i).map_eq]
      exact hF_mean n
    dsimp [U]
    rw [integral_div, integral_sub hY_int (integrable_const θ₀), hYm]
    simp
  have hU_var : ∀ n i, Var[U n i; P] = 1 := by
    intro n i
    have hY_var : Var[Y n i; P] = Var[id; (F_seq n).1] := by
      have hid : IdentDistrib (Y n i) id P (F_seq n).1 :=
        ⟨(hY_meas n i).aemeasurable, aemeasurable_id, (hY_law n i).map_eq.trans Measure.map_id.symm⟩
      exact hid.variance_eq
    have hdiv : U n i = fun ω => (σ n)⁻¹ * (Y n i ω + (-θ₀)) := by
      funext ω; dsimp [U]; ring
    rw [hdiv, variance_const_mul, variance_add_const (hY_meas n i).aestronglyMeasurable,
      hY_var, inv_pow]
    have hsq : (σ n) ^ 2 = Var[id; (F_seq n).1] :=
      Real.sq_sqrt (le_trans hδ.le (hF_var n))
    rw [hsq, inv_mul_cancel₀ (lt_of_lt_of_le hδ (hF_var n)).ne']
  set C_r : ℝ := (2 : ℝ) ^ r * (B + |θ₀| ^ r) / δ ^ (r / 2)
  have hCr_pos : 0 < C_r := by
    have : 0 < δ + θ₀ ^ 2 := by positivity
    have hB_pos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos this _) hB
    have : 0 < B + |θ₀| ^ r := add_pos_of_pos_of_nonneg hB_pos (Real.rpow_nonneg (abs_nonneg _) r)
    dsimp [C_r]
    positivity
  have hU_rpow : ∀ n (i : Fin n),
      Integrable (fun ω => |U n i ω| ^ r) P ∧ (∫ ω, |U n i ω| ^ r ∂P) ≤ C_r := by
    intro n i
    have hcont_g : Continuous (fun x : ℝ => |(x - θ₀) / σ n| ^ r) :=
      (((continuous_id.sub continuous_const).div_const (σ n)).abs).rpow_const
        fun _ => Or.inr (by linarith)
    have hInt_F : Integrable (fun x : ℝ => |(x - θ₀) / σ n| ^ r) (F_seq n).1 := by
      have hdom : Integrable (fun x : ℝ =>
          ((2 : ℝ) ^ r / (σ n) ^ r) * (|x| ^ r + |θ₀| ^ r)) (F_seq n).1 :=
        (((hF_int n).add (integrable_const _)).const_mul _)
      refine hdom.mono' hcont_g.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
        abs_div, abs_of_pos (hσ_pos n), div_eq_mul_inv,
        Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr (hσ_pos n).le),
        Real.inv_rpow (hσ_pos n).le]
      have h1 := abs_sub_rpow_le (x := x) (y := θ₀) (r := r) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.rpow_nonneg (hσ_pos n).le r))
      linarith [show (2 : ℝ) ^ r * (|x| ^ r + |θ₀| ^ r) * ((σ n) ^ r)⁻¹ =
          (2 : ℝ) ^ r / (σ n) ^ r * (|x| ^ r + |θ₀| ^ r) from by ring]
    have hInt_P : Integrable (fun ω => |U n i ω| ^ r) P := by
      change Integrable ((fun x : ℝ => |(x - θ₀) / σ n| ^ r) ∘ Y n i) P
      rw [← integrable_map_measure hcont_g.aestronglyMeasurable (hY_meas n i).aemeasurable,
        (hY_law n i).map_eq]
      exact hInt_F
    refine ⟨hInt_P, ?_⟩
    have hMap_int : (∫ ω, |U n i ω| ^ r ∂P) =
        ∫ x, |(x - θ₀) / σ n| ^ r ∂(F_seq n).1 := by
      change (∫ ω, (fun x : ℝ => |(x - θ₀) / σ n| ^ r) (Y n i ω) ∂P) = _
      rw [← integral_map (hY_meas n i).aemeasurable hcont_g.aestronglyMeasurable,
        (hY_law n i).map_eq]
    rw [hMap_int]
    have hle_int : (∫ x, |(x - θ₀) / σ n| ^ r ∂(F_seq n).1) ≤
        ∫ x, ((2 : ℝ) ^ r / (σ n) ^ r) * (|x| ^ r + |θ₀| ^ r) ∂(F_seq n).1 := by
      refine integral_mono hInt_F
        (((hF_int n).add (integrable_const _)).const_mul _) fun x => ?_
      rw [abs_div, abs_of_pos (hσ_pos n), div_eq_mul_inv,
        Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr (hσ_pos n).le),
        Real.inv_rpow (hσ_pos n).le]
      have h1 := abs_sub_rpow_le (x := x) (y := θ₀) (r := r) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.rpow_nonneg (hσ_pos n).le r))
      linarith [show (2 : ℝ) ^ r * (|x| ^ r + |θ₀| ^ r) * ((σ n) ^ r)⁻¹ =
          (2 : ℝ) ^ r / (σ n) ^ r * (|x| ^ r + |θ₀| ^ r) from by ring]
    have hrhs_val : (∫ x, ((2 : ℝ) ^ r / (σ n) ^ r) * (|x| ^ r + |θ₀| ^ r) ∂(F_seq n).1) =
        ((2 : ℝ) ^ r / (σ n) ^ r) * ((∫ x, |x| ^ r ∂(F_seq n).1) + |θ₀| ^ r) := by
      rw [integral_const_mul, integral_add (hF_int n) (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hσ_rpow : δ ^ (r / 2) ≤ (σ n) ^ r := by
      have h1 : (Real.sqrt δ) ^ r ≤ (σ n) ^ r :=
        Real.rpow_le_rpow (Real.sqrt_nonneg δ) (hσ_ge n) (by linarith)
      have h2 : (Real.sqrt δ) ^ r = δ ^ (r / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
        congr 1; ring
      rwa [h2] at h1
    have hc_nn : 0 ≤ (2 : ℝ) ^ r / (σ n) ^ r :=
      div_nonneg (Real.rpow_nonneg zero_le_two r) (Real.rpow_nonneg (hσ_pos n).le r)
    have hnum_nn : 0 ≤ (2 : ℝ) ^ r * (B + |θ₀| ^ r) := by
      have : 0 < δ + θ₀ ^ 2 := by positivity
      have hB_pos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos this _) hB
      have : 0 ≤ B + |θ₀| ^ r := add_nonneg hB_pos.le (Real.rpow_nonneg (abs_nonneg _) r)
      exact mul_nonneg (Real.rpow_nonneg zero_le_two r) this
    calc (∫ x, |(x - θ₀) / σ n| ^ r ∂(F_seq n).1)
        ≤ ((2 : ℝ) ^ r / (σ n) ^ r) * ((∫ x, |x| ^ r ∂(F_seq n).1) + |θ₀| ^ r) :=
          hle_int.trans hrhs_val.le
      _ ≤ ((2 : ℝ) ^ r / (σ n) ^ r) * (B + |θ₀| ^ r) :=
          mul_le_mul_of_nonneg_left (by linarith [hF_mom n]) hc_nn
      _ = (2 : ℝ) ^ r * (B + |θ₀| ^ r) / (σ n) ^ r := by ring
      _ ≤ C_r := div_le_div_of_nonneg_left hnum_nn
          (Real.rpow_pos_of_pos hδ _) hσ_rpow
  have hclt := standardized_array_clt P hr hCr_pos U hU_meas hU_indep hU_L2 hU_mean hU_var hU_rpow
  have hwlln_U2 := standardized_array_wlln_sq P hr hCr_pos U hU_meas hU_indep hU_L2 hU_mean hU_var hU_rpow
  have hwlln_Ubar := standardized_array_wlln_mean P U hU_indep hU_L2 hU_mean hU_var
  let V_den : ℕ → Ω → ℝ := fun (n : ℕ) (ω : Ω) =>
    if n < 2 then (1 : ℝ) else Hansen_PSE.Ch06.sampleStdDev (Y n) ω / σ n
  have hVden_meas : ∀ n, Measurable (V_den n) := fun n => by
    by_cases hn : n < 2
    · have hfn : V_den n = fun _ => 1 := funext fun _ => ite_eq_left hn
      rw [hfn]
      exact measurable_const
    · have hfn : V_den n = fun ω => Hansen_PSE.Ch06.sampleStdDev (Y n) ω / σ n :=
        funext fun _ => ite_eq_right hn
      rw [hfn]
      exact (Hansen_PSE.Ch06.measurable_sampleStdDev (hY_meas n)).div_const (σ n)
  have hVden_inm : TendstoInMeasure P V_den atTop (fun _ => (1 : ℝ)) :=
    row_stdDev_tendstoInMeasure_one P θ₀ σ hσ_pos Y hwlln_U2 hwlln_Ubar
  have hquot := tendstoInDistribution_div_of_tendstoInMeasure_one hclt hVden_inm
    (fun n => (hVden_meas n).aemeasurable)
  have hT_dist : TendstoInDistribution (fun n ω => tStat (Y n) θ₀ ω) atTop
      (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub
      (X := fun n ω => (∑ i : Fin n, (Real.sqrt (n : ℝ))⁻¹ * U n i ω) / V_den n ω)
      (Y := fun n ω => tStat (Y n) θ₀ ω)
      id hquot ?_ (fun n => by
        unfold tStat
        exact (((Hansen_PSE.Ch06.measurable_sampleMean (hY_meas n)).sub_const θ₀).const_mul _).div
          (Hansen_PSE.Ch06.measurable_sampleStdDev (hY_meas n)) |>.aemeasurable)
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn2_not : ¬ n < 2 := not_lt.mpr hn2
    have hn_pos : 0 < n := by omega
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
    have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_rpos.le
    have hpt_eq : ∀ ω : Ω,
        (∑ i : Fin n, (Real.sqrt (n : ℝ))⁻¹ * U n i ω) / V_den n ω = tStat (Y n) θ₀ ω := by
      intro ω
      have hsum_X : (∑ i : Fin n, (Real.sqrt (n : ℝ))⁻¹ * U n i ω) =
          (Real.sqrt n * (Hansen_PSE.Ch06.sampleMean (Y n) ω - θ₀)) / σ n := by
        dsimp [U, Hansen_PSE.Ch06.sampleMean]
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_rpos.ne', hsn_ne, (hσ_pos n).ne']
        rw [hsq_n]
      dsimp [V_den, tStat]
      rw [ite_eq_right hn2_not, hsum_X]
      exact div_div_div_cancel_right₀ (hσ_pos n).ne' _ _
    refine (measure_mono_null (fun x hx => ?_) measure_empty).symm
    have hx' : ε ≤ 0 := by simpa [hpt_eq x] using hx
    exact False.elim (not_le_of_gt hε hx')
  have hZ_std : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact (theorem_13_4 (fun _ => P) (gaussianReal 0 1) hT_dist hZ_std hα0 hα1).2.2

/-- PSE Result (13.17 uniform size control for the t-ratio).
Uniform asymptotic size control of the two-sided t-test under uniform `(2 + δ)`-type moments and
variance bounded away from zero: for `r > 2`, `δ > 0`, `B ≥ (δ + θ₀²)^{r/2}`, and `α ∈ (0, 1)`,
with `𝓕₀ = momentBoundedNullClass θ₀ r δ B` and `z = stdNormalQuantile (1 - α / 2)`,
`lim_{n → ∞} ⨆_{F ∈ 𝓕₀} (F^n).real {x | z < |sampleTStat n θ₀ x|} = α`. -/
theorem result_13_17_uniform_size_control_t_ratio (θ₀ : ℝ) {r δ B α : ℝ}
    (hr : 2 < r) (hδ : 0 < δ) (hB : (δ + θ₀ ^ 2) ^ (r / 2) ≤ B)
    (hα0 : 0 < α) (hα1 : α < 1) :
    let 𝓕₀ := momentBoundedNullClass θ₀ r δ B
    let z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
    Tendsto (fun n : ℕ =>
        ⨆ F : 𝓕₀, (Measure.pi fun _ : Fin n => F.1).real {x | z < |sampleTStat n θ₀ x|})
      atTop (𝓝 α) := by
  dsimp only
  set 𝓕₀ := momentBoundedNullClass θ₀ r δ B
  set z : ℝ := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
  have hne : Nonempty 𝓕₀ := (momentBoundedNullClass_nonempty θ₀ hr hδ hB).to_subtype
  have hT_meas : ∀ n : ℕ, Measurable (sampleTStat n θ₀) := fun n =>
    (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const θ₀).const_mul
      (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i)
  have hdrift : ∀ F_seq : ℕ → 𝓕₀,
      Tendsto (fun n : ℕ =>
        (Measure.pi fun _ : Fin n => (F_seq n).1).real {x | z < |sampleTStat n θ₀ x|})
        atTop (𝓝 α) := by
    intro F_seq
    have hF_prob : ∀ n, IsProbabilityMeasure (F_seq n).1 := fun n => (F_seq n).2.1
    let P_row : ∀ n : ℕ, Measure (Fin n → ℝ) := fun n => Measure.pi (fun _ : Fin n => (F_seq n).1)
    let P : Measure (∀ n : ℕ, Fin n → ℝ) := Measure.infinitePi P_row
    let Y : (n : ℕ) → Fin n → (∀ k : ℕ, Fin k → ℝ) → ℝ := fun n i ω => ω n i
    have hY_meas : ∀ n i, Measurable (Y n i) :=
      fun n i => (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hrow_mp : ∀ n : ℕ, MeasurePreserving (Function.eval n) P (P_row n) :=
      fun n => measurePreserving_eval_infinitePi P_row n
    have hY_law : ∀ n (i : Fin n), HasLaw (Y n i) (F_seq n).1 P := by
      intro n i
      refine ⟨(hY_meas n i).aemeasurable, ?_⟩
      change P.map (Function.eval i ∘ Function.eval n) = (F_seq n).1
      rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply n),
        (hrow_mp n).map_eq,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => (F_seq n).1) i).map_eq]
    have hY_indep : ∀ n : ℕ, iIndepFun (Y n) P := by
      intro n
      rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        (fun i => (hY_meas n i).aemeasurable)]
      simp_rw [(hY_law n _).map_eq]
      exact (hrow_mp n).map_eq
    have hlim := tStat_tendsto_alpha_of_row_array P hr hδ hB hα0 hα1 F_seq Y hY_meas hY_indep hY_law
    refine hlim.congr fun n => ?_
    have hE_open : IsOpen {t : ℝ | z < |t|} := isOpen_lt continuous_const continuous_abs
    have hpre : {ω : ∀ k : ℕ, Fin k → ℝ | z < |tStat (Y n) θ₀ ω|} =
        Function.eval n ⁻¹' {x : Fin n → ℝ | z < |sampleTStat n θ₀ x|} := rfl
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply n)
      (hT_meas n hE_open.measurableSet), (hrow_mp n).map_eq]
  let g : ℕ → 𝓕₀ → ℝ := fun n F =>
    (Measure.pi fun _ : Fin n => F.1).real {x | z < |sampleTStat n θ₀ x|}
  have hbdd_n : ∀ n, BddAbove (range (g n)) := by
    intro n; refine ⟨1, ?_⟩; rintro _ ⟨F, rfl⟩
    have : IsProbabilityMeasure F.1 := F.2.1
    exact measureReal_le_one
  have hex_seq : ∀ n : ℕ, ∃ F : 𝓕₀, (⨆ G : 𝓕₀, g n G) - ((n : ℝ) + 1)⁻¹ < g n F := by
    intro n
    have hlt : (⨆ G : 𝓕₀, g n G) - ((n : ℝ) + 1)⁻¹ < ⨆ G : 𝓕₀, g n G := by
      have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    exact exists_lt_of_lt_ciSup hlt
  choose F_seq hF_seq using hex_seq
  have hlim_low : Tendsto (fun n => g n (F_seq n)) atTop (𝓝 α) := hdrift F_seq
  have hlim_high : Tendsto (fun n => g n (F_seq n) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 α) := by
    have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa using hlim_low.add hinv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low hlim_high
    (fun n => le_ciSup (hbdd_n n) (F_seq n)) fun n => ?_
  linarith [hF_seq n]

/-- PSE Result (13.17 uniform size control for the t-ratio).
Consequently, the uniform asymptotic size (`uniformAsymptoticSize`) of the two-sided t-test over
`momentBoundedNullClass θ₀ r δ B` equals `α`. -/
theorem result_13_17_uniformAsymptoticSize_t_ratio (θ₀ : ℝ) {r δ B α : ℝ}
    (hr : 2 < r) (hδ : 0 < δ) (hB : (δ + θ₀ ^ 2) ^ (r / 2) ≤ B)
    (hα0 : 0 < α) (hα1 : α < 1) :
    let 𝓕₀ := momentBoundedNullClass θ₀ r δ B
    let z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
    let P_prod : ∀ n, Measure ℝ → Measure (Fin n → ℝ) :=
      fun n F => Measure.pi (fun _ : Fin n => F)
    uniformAsymptoticSize P_prod 𝓕₀
      (fun n => Set.indicator {x | z < |sampleTStat n θ₀ x|} 1) = α := by
  dsimp only
  set 𝓕₀ := momentBoundedNullClass θ₀ r δ B
  set z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
  have hT_meas : ∀ n : ℕ, Measurable (sampleTStat n θ₀) := fun n =>
    (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const θ₀).const_mul
      (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i)
  have hR_meas : ∀ n : ℕ, MeasurableSet {x : Fin n → ℝ | z < |sampleTStat n θ₀ x|} :=
    fun n => measurableSet_lt measurable_const (hT_meas n).abs
  have hlim := result_13_17_uniform_size_control_t_ratio θ₀ hr hδ hB hα0 hα1
  have heq : (fun n => uniformSize (fun F => Measure.pi (fun _ : Fin n => F)) 𝓕₀
      (Set.indicator {x | z < |sampleTStat n θ₀ x|} 1)) =
      fun n => ⨆ F : 𝓕₀, (Measure.pi fun _ : Fin n => F.1).real {x | z < |sampleTStat n θ₀ x|} := by
    funext n
    unfold uniformSize StatLean.HypothesisTesting.power
    simp_rw [integral_indicator_one (hR_meas n)]
  unfold uniformAsymptoticSize
  rw [heq]
  exact hlim.limsup_eq

end Hansen_PSE.Ch13
