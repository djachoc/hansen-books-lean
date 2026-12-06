import StatLean.HypothesisTesting.ForMathlib.LindebergCLT
import StatLean.AsymptoticStatistics.ForMathlib.CramerWoldEuclidean
import StatLean.AsymptoticStatistics.ForMathlib.GaussianMGF
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.TendstoInMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.LiminfLimsup

/-!
PSE Chapter 9, Part 1: Lindeberg, Lyapunov, Multivariate, and Uniform CLTs.

Formalizes Sections 9.2-9.4 of Hansen (2022), *Probability and Statistics for Economists*:
* `theorem_9_1` (+ `theorem_9_1_eventually`): Univariate Lindeberg Central Limit Theorem for
  row-wise mutually independent triangular arrays on possibly distinct probability spaces `(Ω n, P n)`.
* `result_9_2_lyapunov_condition_implies_clt` (+ `result_9_2_lyapunov_condition_implies_clt_eventually`):
  Lyapunov's condition implies Lindeberg's condition and the Central Limit Theorem.
* `result_9_2_moment_variance_bounds_imply`: Uniform `(2 + δ)`-moment bounds and positive lower
  average-variance `liminf` imply the centered Lyapunov condition.
* `theorem_9_2`: Heterogeneous-mean Central Limit Theorem (`σ² ≥ 0`, including `σ² = 0`).
* `theorem_9_3` (+ `theorem_9_3_factor`): Multivariate Lindeberg Central Limit Theorem, both for
  `CFC.sqrt Σ̄_n` and for any matrix square root `B_n` solving `B_n * B_nᵀ = Σ̄_n`.
* `theorem_9_4`: Multivariate Central Limit Theorem under uniform `(2 + δ)`-moment bounds and
  positive semidefinite limiting average covariance `Σ`.
* `momentVarClass`, `momentVarClass_nonempty`, `theorem_9_5`: Uniform Central Limit Theorem over
  the moment- and variance-bounded distribution class `𝓕(r, B, δ)`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

namespace Hansen_PSE.Ch09

open Hansen_PSE.Common

/-! ### Helper lemmas for moments, row-varying spaces, and centering -/

private lemma abs_sub_rpow_le_two_mul {x y p : ℝ} (hp : 0 < p) :
    |x - y| ^ p ≤ (2 : ℝ) ^ p * (|x| ^ p + |y| ^ p) := by
  set m : ℝ := max |x| |y|
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg x) (le_max_left _ _)
  have hsub_le : |x - y| ≤ 2 * m := by
    have h1 := abs_sub x y
    have h2 : |x| ≤ m := le_max_left _ _
    have h3 : |y| ≤ m := le_max_right _ _
    linarith
  have hrpow1 : |x - y| ^ p ≤ (2 * m) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hsub_le hp.le
  rw [Real.mul_rpow zero_le_two hm_nn] at hrpow1
  have hm_rpow : m ^ p ≤ |x| ^ p + |y| ^ p := by
    rcases max_cases |x| |y| with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (abs_nonneg y) p]
    · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (abs_nonneg x) p]
  exact hrpow1.trans (mul_le_mul_of_nonneg_left hm_rpow (Real.rpow_nonneg zero_le_two p))

private lemma sq_le_one_add_abs_rpow {x p : ℝ} (hp : 2 ≤ p) :
    x ^ 2 ≤ 1 + |x| ^ p := by
  by_cases hx1 : |x| ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    linarith [Real.rpow_nonneg (abs_nonneg x) p]
  · have hx_gt : 1 < |x| := not_le.mp hx1
    have hpow : |x| ^ (2 : ℝ) ≤ |x| ^ p :=
      Real.rpow_le_rpow_of_exponent_le hx_gt.le hp
    have h2 : x ^ 2 = |x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
    linarith

private lemma abs_le_one_add_abs_rpow {x p : ℝ} (hp : 1 ≤ p) :
    |x| ≤ 1 + |x| ^ p := by
  by_cases hx1 : |x| ≤ 1
  · linarith [Real.rpow_nonneg (abs_nonneg x) p]
  · have hx_gt : 1 < |x| := not_le.mp hx1
    have hpow : |x| ^ (1 : ℝ) ≤ |x| ^ p :=
      Real.rpow_le_rpow_of_exponent_le hx_gt.le hp
    rw [Real.rpow_one] at hpow
    linarith

private lemma memLp_two_of_integrable_abs_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p) (hX : AEMeasurable X P)
    (hInt : Integrable (fun ω => |X ω| ^ p) P) :
    MemLp X 2 P := by
  have hsq : Integrable (fun ω => (X ω) ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hInt).mono'
      (hX.aestronglyMeasurable.pow 2) (ae_of_all P fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_one_add_abs_rpow hp
  exact (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hsq

private lemma abs_mean_rpow_le_integral_abs_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hX : AEMeasurable X P)
    (hInt : Integrable (fun ω => |X ω| ^ p) P) :
    |∫ ω, X ω ∂P| ^ p ≤ ∫ ω, |X ω| ^ p ∂P := by
  have hInt1 : Integrable X P := by
    refine ((integrable_const (1 : ℝ)).add hInt).mono'
      hX.aestronglyMeasurable (ae_of_all P fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_one_add_abs_rpow hp
  have h1 : |∫ ω, X ω ∂P| ≤ ∫ ω, |X ω| ∂P := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm X
  have h2 : |∫ ω, X ω ∂P| ^ p ≤ (∫ ω, |X ω| ∂P) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ => u ^ p) :=
    convexOn_rpow hp
  have hcont : ContinuousOn (fun u : ℝ => u ^ p) (Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)
  have hjensen := ConvexOn.map_integral_le hconv hcont isClosed_Ici
    (ae_of_all P fun ω => abs_nonneg (X ω)) hInt1.abs hInt
  exact h2.trans hjensen

private lemma centered_abs_rpow_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hX : AEMeasurable X P)
    (hInt : Integrable (fun ω => |X ω| ^ p) P) :
    Integrable (fun ω => |X ω - ∫ ω', X ω' ∂P| ^ p) P ∧
      (∫ ω, |X ω - ∫ ω', X ω' ∂P| ^ p ∂P) ≤
        (2 : ℝ) ^ (p + 1) * ∫ ω, |X ω| ^ p ∂P := by
  set μ := ∫ ω, X ω ∂P
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hdom : Integrable (fun ω => (2 : ℝ) ^ p * (|X ω| ^ p + |μ| ^ p)) P :=
    (hInt.add (integrable_const _)).const_mul _
  have hmeas : AEStronglyMeasurable (fun ω => |X ω - μ| ^ p) P := by
    have hcont : Continuous (fun u : ℝ => |u| ^ p) :=
      continuous_abs.rpow_const fun _ => Or.inr hp0.le
    exact hcont.comp_aestronglyMeasurable (hX.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hInt_c : Integrable (fun ω => |X ω - μ| ^ p) P := by
    refine hdom.mono' hmeas (ae_of_all P fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact abs_sub_rpow_le_two_mul hp0
  refine ⟨hInt_c, ?_⟩
  have hle1 : (∫ ω, |X ω - μ| ^ p ∂P) ≤ ∫ ω, (2 : ℝ) ^ p * (|X ω| ^ p + |μ| ^ p) ∂P :=
    integral_mono hInt_c hdom fun ω => abs_sub_rpow_le_two_mul hp0
  have hval : (∫ ω, (2 : ℝ) ^ p * (|X ω| ^ p + |μ| ^ p) ∂P) =
      (2 : ℝ) ^ p * ((∫ ω, |X ω| ^ p ∂P) + |μ| ^ p) := by
    rw [integral_const_mul, integral_add hInt (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hμ_le := abs_mean_rpow_le_integral_abs_rpow hp hX hInt
  calc (∫ ω, |X ω - μ| ^ p ∂P)
      ≤ (2 : ℝ) ^ p * ((∫ ω, |X ω| ^ p ∂P) + |μ| ^ p) := hle1.trans hval.le
    _ ≤ (2 : ℝ) ^ p * (2 * ∫ ω, |X ω| ^ p ∂P) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two p)
    _ = (2 : ℝ) ^ (p + 1) * ∫ ω, |X ω| ^ p ∂P := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one]
        ring

/-- Lift a row-independent triangular array on varying probability spaces `(Ω n, P n)` to a single
product probability space `(∀ n, Fin (r n) → ℝ, Measure.infinitePi ...)` preserving all marginal
and row-sum distributions. -/
private lemma lindeberg_clt_varying_spaces
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ℕ → ℕ} {Y : ∀ n, Fin (r n) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hmeas : ∀ n i, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n i, MemLp (Y n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, Y n i ω ∂(P n)) = 0)
    (hvar : Tendsto (fun n => ∑ i : Fin (r n), Var[Y n i; P n]) atTop (𝓝 1))
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∑ i : Fin (r n),
        ∫ ω in {ω | ε < |Y n i ω|}, (Y n i ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω => ∑ i : Fin (r n), Y n i ω) atTop Z P P' := by
  have hprob_ij : ∀ n (i : Fin (r n)), IsProbabilityMeasure ((P n).map (Y n i)) :=
    fun n i => isProbabilityMeasure_map_of_aemeasurable (hmeas n i).aemeasurable
  let P_row : ∀ n : ℕ, Measure (Fin (r n) → ℝ) :=
    fun n => Measure.pi (fun i : Fin (r n) => (P n).map (Y n i))
  let Q : Measure (∀ n : ℕ, Fin (r n) → ℝ) := Measure.infinitePi P_row
  let W : ∀ n : ℕ, Fin (r n) → (∀ k : ℕ, Fin (r k) → ℝ) → ℝ := fun n i q => q n i
  have hW_meas : ∀ n i, Measurable (W n i) :=
    fun n i => (measurable_pi_apply i).comp (measurable_pi_apply n)
  have hrow_mp : ∀ n : ℕ, MeasurePreserving (Function.eval n) Q (P_row n) :=
    fun n => measurePreserving_eval_infinitePi P_row n
  have hW_map : ∀ n (i : Fin (r n)), Q.map (W n i) = (P n).map (Y n i) := by
    intro n i
    change Q.map (Function.eval i ∘ Function.eval n) = (P n).map (Y n i)
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply n),
      (hrow_mp n).map_eq,
      (MeasureTheory.measurePreserving_eval (fun j : Fin (r n) => (P n).map (Y n j)) i).map_eq]
  have hW_id : ∀ n (i : Fin (r n)), IdentDistrib (W n i) (Y n i) Q (P n) :=
    fun n i => ⟨(hW_meas n i).aemeasurable, (hmeas n i).aemeasurable, hW_map n i⟩
  have hW_indep : ∀ n : ℕ, iIndepFun (W n) Q := by
    intro n
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (hW_meas n i).aemeasurable)]
    simp_rw [hW_map n]
    exact (hrow_mp n).map_eq
  have hW_L2 : ∀ n i, MemLp (W n i) 2 Q :=
    fun n i => (hW_id n i).symm.memLp_snd (hL2 n i)
  have hW_mean : ∀ n i, (∫ q, W n i q ∂Q) = 0 := by
    intro n i
    rw [(hW_id n i).integral_eq]
    exact hmean n i
  have hW_var : Tendsto (fun n => ∑ i : Fin (r n), Var[W n i; Q]) atTop (𝓝 1) := by
    refine hvar.congr fun n => Finset.sum_congr rfl fun i _ => ?_
    exact (hW_id n i).variance_eq.symm
  have hW_lin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∑ i : Fin (r n),
        ∫ q in {q | ε < |W n i q|}, (W n i q) ^ 2 ∂Q) atTop (𝓝 0) := by
    intro ε hε
    refine (hlin ε hε).congr fun n => Finset.sum_congr rfl fun i _ => ?_
    have hset : MeasurableSet {x : ℝ | ε < |x|} :=
      measurableSet_lt measurable_const measurable_id.abs
    have hcont : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
    have h1 : (∫ q in {q | ε < |W n i q|}, (W n i q) ^ 2 ∂Q) =
        ∫ x in {x : ℝ | ε < |x|}, x ^ 2 ∂(Q.map (W n i)) := by
      rw [setIntegral_map hset hcont.aestronglyMeasurable (hW_meas n i).aemeasurable]
      rfl
    have h2 : (∫ ω in {ω | ε < |Y n i ω|}, (Y n i ω) ^ 2 ∂(P n)) =
        ∫ x in {x : ℝ | ε < |x|}, x ^ 2 ∂((P n).map (Y n i)) := by
      rw [setIntegral_map hset hcont.aestronglyMeasurable (hmeas n i).aemeasurable]
      rfl
    rw [h1, h2, hW_map n i]
  have hclt_Q := StatLean.HypothesisTesting.lindeberg_clt
    hW_meas hW_indep hW_L2 hW_mean hW_var hW_lin hZ
  refine ⟨fun n => Finset.aemeasurable_fun_sum _ fun i _ => (hmeas n i).aemeasurable,
    hZ.aemeasurable, ?_⟩
  refine hclt_Q.tendsto.congr fun n => ?_
  ext s hs
  change (Q.map (fun q => ∑ i : Fin (r n), W n i q)) s =
    ((P n).map (fun ω => ∑ i : Fin (r n), Y n i ω)) s
  have hsum_meas : Measurable (fun v : Fin (r n) → ℝ => ∑ i : Fin (r n), v i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have htuple_Y : Measurable (fun ω : Ω n => fun i : Fin (r n) => Y n i ω) :=
    Measurable.of_eval (hmeas n)
  have hmap_Y : (P n).map (fun ω : Ω n => fun i : Fin (r n) => Y n i ω) = P_row n :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (hmeas n i).aemeasurable)).mp (hindep n)
  have hcomp_W : (fun q : ∀ k : ℕ, Fin (r k) → ℝ => ∑ i : Fin (r n), W n i q) =
      (fun v : Fin (r n) → ℝ => ∑ i : Fin (r n), v i) ∘ Function.eval n := rfl
  have hcomp_Y : (fun ω : Ω n => ∑ i : Fin (r n), Y n i ω) =
      (fun v : Fin (r n) → ℝ => ∑ i : Fin (r n), v i) ∘
        (fun ω : Ω n => fun i : Fin (r n) => Y n i ω) := rfl
  rw [hcomp_W, ← Measure.map_map hsum_meas (measurable_pi_apply n), (hrow_mp n).map_eq,
    hcomp_Y, ← Measure.map_map hsum_meas htuple_Y, hmap_Y]

/-! ### Section 9.2: Lindeberg and Lyapunov Central Limit Theorems -/

/-- PSE Theorem 9.1.
Eventual-positivity version of the Lindeberg Central Limit Theorem on row-varying probability
spaces `(Ω n, P n)`: if `σ̄_n² = ∑_{i < r_n} Var[X_{n,i}] > 0` eventually and Lindeberg's
condition holds, then `(∑_{i < r_n} X_{n,i}) / σ̄_n →_d N(0, 1)`. -/
theorem theorem_9_1_eventually
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ℕ → ℕ} {X : ∀ n, Fin (r n) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hσ_pos : ∀ᶠ n in atTop, 0 < ∑ i : Fin (r n), Var[X n i; P n])
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (∑ j : Fin (r n), Var[X n j; P n])⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (∑ j : Fin (r n), Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω => (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n]))⁻¹ *
        ∑ i : Fin (r n), X n i ω)
      atTop Z P P' := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hσ_pos
  let σ2 : ℕ → ℝ := fun n => ∑ j : Fin (r n), Var[X n j; P n]
  let σ : ℕ → ℝ := fun n => Real.sqrt (σ2 n)
  let Y : ∀ k : ℕ, Fin (r (k + N)) → Ω (k + N) → ℝ :=
    fun k i ω => (σ (k + N))⁻¹ * X (k + N) i ω
  have hσ2_pos : ∀ k : ℕ, 0 < σ2 (k + N) := fun k => hN (k + N) (Nat.le_add_left N k)
  have hσ_pos_k : ∀ k : ℕ, 0 < σ (k + N) := fun k => Real.sqrt_pos.mpr (hσ2_pos k)
  have hY_meas : ∀ k i, Measurable (Y k i) :=
    fun k i => (hmeas (k + N) i).const_mul _
  have hY_indep : ∀ k, iIndepFun (Y k) (P (k + N)) :=
    fun k => (hindep (k + N)).comp (fun _ u => (σ (k + N))⁻¹ * u)
      (fun _ => measurable_const_mul _)
  have hY_L2 : ∀ k i, MemLp (Y k i) 2 (P (k + N)) :=
    fun k i => (hL2 (k + N) i).const_mul _
  have hY_mean : ∀ k i, (∫ ω, Y k i ω ∂(P (k + N))) = 0 := by
    intro k i
    dsimp [Y]
    rw [integral_const_mul, hmean (k + N) i, mul_zero]
  have hY_var : Tendsto (fun k => ∑ i : Fin (r (k + N)), Var[Y k i; P (k + N)]) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun k => ?_
    have hsum : (∑ i : Fin (r (k + N)), Var[Y k i; P (k + N)]) =
        (σ (k + N))⁻¹ ^ 2 * σ2 (k + N) := by
      dsimp [Y, σ2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [variance_const_mul]
    rw [hsum, inv_pow, Real.sq_sqrt (hσ2_pos k).le, inv_mul_cancel₀ (hσ2_pos k).ne']
  have hY_lin : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k => ∑ i : Fin (r (k + N)),
        ∫ ω in {ω | δ < |Y k i ω|}, (Y k i ω) ^ 2 ∂(P (k + N))) atTop (𝓝 0) := by
    intro δ hδ
    have hlin_shift := (tendsto_add_atTop_iff_nat N).mpr (hlin (δ ^ 2) (sq_pos_of_pos hδ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlin_shift
      (fun k => Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
      fun k => ?_
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : {ω : Ω (k + N) | δ < |Y k i ω|} ⊆
        {ω : Ω (k + N) | δ ^ 2 * σ2 (k + N) ≤ (X (k + N) i ω) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Y, abs_mul,
        abs_of_pos (inv_pos.mpr (hσ_pos_k k))] at hω ⊢
      have h1 : δ * σ (k + N) < |X (k + N) i ω| := by
        have hmul := mul_lt_mul_of_pos_left hω (hσ_pos_k k)
        rw [← mul_assoc, mul_inv_cancel₀ (hσ_pos_k k).ne', one_mul, mul_comm] at hmul
        exact hmul
      have h2 : (δ * σ (k + N)) ^ 2 ≤ |X (k + N) i ω| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1.le 2
      rwa [mul_pow, Real.sq_sqrt (hσ2_pos k).le, sq_abs] at h2
    have hsq_eq : ∀ ω : Ω (k + N), (Y k i ω) ^ 2 = (σ2 (k + N))⁻¹ * (X (k + N) i ω) ^ 2 := by
      intro ω
      dsimp [Y, σ]
      rw [mul_pow, inv_pow, Real.sq_sqrt (hσ2_pos k).le]
    simp_rw [hsq_eq]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hσ2_pos k).le)
    exact setIntegral_mono_set (hL2 (k + N) i).integrable_sq.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
  have hclt_shift := lindeberg_clt_varying_spaces
    hY_meas hY_indep hY_L2 hY_mean hY_var hY_lin hZ
  refine ⟨fun n => ((Finset.measurable_sum _ fun i _ => hmeas n i).const_mul _).aemeasurable,
    hZ.aemeasurable, ?_⟩
  let μ_full : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(P n).map (fun ω => (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n]))⁻¹ *
      ∑ i : Fin (r n), X n i ω),
      isProbabilityMeasure_map_of_aemeasurable
        ((Finset.measurable_sum _ fun i _ => hmeas n i).const_mul _).aemeasurable⟩
  let μ_lim : ProbabilityMeasure ℝ :=
    ⟨P'.map Z, isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable⟩
  change Tendsto μ_full atTop (𝓝 μ_lim)
  rw [← tendsto_add_atTop_iff_nat N]
  refine hclt_shift.tendsto.congr fun k => ?_
  ext s hs
  change ((P (k + N)).map (fun ω => ∑ i : Fin (r (k + N)), Y k i ω)) s = (μ_full (k + N) : Measure ℝ) s
  dsimp [μ_full]
  congr 1
  refine Measure.map_congr (ae_of_all _ fun ω => ?_)
  dsimp [Y, σ, σ2]
  rw [Finset.mul_sum]

/-- PSE Theorem 9.1.
Lindeberg Central Limit Theorem: for a row-wise mutually independent, mean-zero, square-integrable
triangular array `X n : Fin (r n) → Ω n → ℝ` with positive row variance sums
`σ̄_n² = ∑_{i < r_n} Var[X_{n,i}] > 0` satisfying Lindeberg's condition `(9.1)`, the standardized
row sums `(∑_{i < r_n} X_{n,i}) / σ̄_n` converge in distribution to `N(0, 1)`. -/
theorem theorem_9_1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ℕ → ℕ} {X : ∀ n, Fin (r n) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hσ_pos : ∀ n, 0 < ∑ i : Fin (r n), Var[X n i; P n])
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (∑ j : Fin (r n), Var[X n j; P n])⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (∑ j : Fin (r n), Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω => (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n]))⁻¹ *
        ∑ i : Fin (r n), X n i ω)
      atTop Z P P' :=
  theorem_9_1_eventually hmeas hindep hL2 hmean (Eventually.of_forall hσ_pos) hlin hZ

/-- PSE Result (9.2 Lyapunov condition implies the CLT).
Eventual-positivity version of Lyapunov's CLT: if `δ > 0`, `|X_{n,i}|^{2+δ}` is integrable,
`σ̄_n² > 0` eventually, and `σ̄_n^{-(2+δ)} ∑_i E|X_{n,i}|^{2+δ} → 0`, then Lindeberg's condition
`(9.1)` holds and `(∑_i X_{n,i}) / σ̄_n →_d N(0, 1)`. -/
theorem result_9_2_lyapunov_condition_implies_clt_eventually
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ℕ → ℕ} {X : ∀ n, Fin (r n) → Ω n → ℝ} {Z : Ω' → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => |X n i ω| ^ (2 + δ)) (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hσ_pos : ∀ᶠ n in atTop, 0 < ∑ i : Fin (r n), Var[X n i; P n])
    (hlyap : Tendsto (fun n =>
      (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n])) ^ (-(2 + δ)) *
        ∑ i : Fin (r n), ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (∑ j : Fin (r n), Var[X n j; P n])⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (∑ j : Fin (r n), Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun n ω => (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n]))⁻¹ *
        ∑ i : Fin (r n), X n i ω)
      atTop Z P P' := by
  have hL2 : ∀ n i, MemLp (X n i) 2 (P n) :=
    fun n i => memLp_two_of_integrable_abs_rpow (by linarith) (hmeas n i).aemeasurable (hint n i)
  have hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (∑ j : Fin (r n), Var[X n j; P n])⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (∑ j : Fin (r n), Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
    intro ε hε
    have hmaj : Tendsto (fun n => ε ^ (-δ / 2) *
        ((Real.sqrt (∑ j : Fin (r n), Var[X n j; P n])) ^ (-(2 + δ)) *
          ∑ i : Fin (r n), ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n))) atTop (𝓝 0) := by
      simpa using hlyap.const_mul (ε ^ (-δ / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun n => mul_nonneg
        (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => variance_nonneg _ _))
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) ?_
    filter_upwards [hσ_pos] with n hn_pos
    set σ2 := ∑ j : Fin (r n), Var[X n j; P n]
    set σ := Real.sqrt σ2
    have hσ : 0 < σ := Real.sqrt_pos.mpr hn_pos
    have hterm : ∀ i : Fin (r n),
        (∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)) ≤
          (ε ^ (-δ / 2) * σ ^ (-δ)) * ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n) := by
      intro i
      have hset : MeasurableSet {ω : Ω n | ε * σ2 ≤ (X n i ω) ^ 2} :=
        measurableSet_le measurable_const ((hmeas n i).pow_const 2)
      have hdom := (hint n i).const_mul (ε ^ (-δ / 2) * σ ^ (-δ))
      calc (∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n))
          ≤ ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2},
              (ε ^ (-δ / 2) * σ ^ (-δ)) * |X n i ω| ^ (2 + δ) ∂(P n) := by
            refine setIntegral_mono_on (hL2 n i).integrable_sq.integrableOn hdom.integrableOn
              hset fun ω hω => ?_
            simp only [Set.mem_ofPred_eq] at hω
            have hpos_x2 : 0 < (X n i ω) ^ 2 := lt_of_lt_of_le (mul_pos hε hn_pos) hω
            have hpos_x : 0 < |X n i ω| := by
              rw [abs_pos]
              intro hx0
              apply ne_of_gt hpos_x2
              simp [hx0]
            have hge_abs : Real.sqrt ε * σ ≤ |X n i ω| := by
              have h1 : (Real.sqrt ε * σ) ^ 2 ≤ |X n i ω| ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hn_pos.le, sq_abs]
                exact hω
              exact le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) h1
            have hrpow_ge : (Real.sqrt ε * σ) ^ δ ≤ |X n i ω| ^ δ :=
              Real.rpow_le_rpow (by positivity) hge_abs hδ.le
            have hinv_le : |X n i ω| ^ (-δ) ≤ (Real.sqrt ε * σ) ^ (-δ) := by
              rw [Real.rpow_neg hpos_x.le, Real.rpow_neg (by positivity)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) δ) hrpow_ge
            have hsplit : (X n i ω) ^ 2 = |X n i ω| ^ (-δ) * |X n i ω| ^ (2 + δ) := by
              rw [← Real.rpow_add hpos_x, show -δ + (2 + δ) = (2 : ℝ) from by ring,
                Real.rpow_two, sq_abs]
            have hcoef : (Real.sqrt ε * σ) ^ (-δ) = ε ^ (-δ / 2) * σ ^ (-δ) := by
              rw [Real.mul_rpow (Real.sqrt_nonneg _) hσ.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul hε.le, show (1 / 2 : ℝ) * -δ = -δ / 2 from by ring]
            rw [hsplit, ← hcoef]
            exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hpos_x.le _)
        _ ≤ ∫ ω, (ε ^ (-δ / 2) * σ ^ (-δ)) * |X n i ω| ^ (2 + δ) ∂(P n) :=
            setIntegral_le_integral hdom (ae_of_all _ fun _ => by positivity)
        _ = (ε ^ (-δ / 2) * σ ^ (-δ)) * ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n) :=
            integral_const_mul _ _
    calc σ2⁻¹ * ∑ i : Fin (r n), ∫ ω in {ω | ε * σ2 ≤ (X n i ω) ^ 2}, (X n i ω) ^ 2 ∂(P n)
        ≤ σ2⁻¹ * ∑ i : Fin (r n),
            (ε ^ (-δ / 2) * σ ^ (-δ)) * ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (inv_nonneg.mpr hn_pos.le)
      _ = (σ2⁻¹ * σ ^ (-δ)) * ε ^ (-δ / 2) *
            ∑ i : Fin (r n), ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n) := by
          rw [← Finset.mul_sum]; ring
      _ = ε ^ (-δ / 2) * (σ ^ (-(2 + δ)) *
            ∑ i : Fin (r n), ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n)) := by
          have hσ2_inv : σ2⁻¹ * σ ^ (-δ) = σ ^ (-(2 + δ)) := by
            have h1 : σ2⁻¹ = σ ^ (-2 : ℝ) := by
              have hsq : σ2 = σ ^ (2 : ℝ) := by
                dsimp [σ]; rw [Real.rpow_two, Real.sq_sqrt hn_pos.le]
              rw [hsq, ← Real.rpow_neg hσ.le]
            rw [h1, ← Real.rpow_add hσ]
            congr 1; ring
          rw [hσ2_inv]; ring
  exact ⟨hlin, theorem_9_1_eventually hmeas hindep hL2 hmean hσ_pos hlin hZ⟩

/-- PSE Result (9.2 Lyapunov condition implies the CLT).
Lyapunov's Central Limit Theorem: if `δ > 0`, `|X_{n,i}|^{2+δ}` is integrable, `σ̄_n² > 0`, and
`σ̄_n^{-(2+δ)} ∑_i E|X_{n,i}|^{2+δ} → 0`, then Lindeberg's condition `(9.1)` holds and
`(∑_i X_{n,i}) / σ̄_n →_d N(0, 1)`. -/
theorem result_9_2_lyapunov_condition_implies_clt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ℕ → ℕ} {X : ∀ n, Fin (r n) → Ω n → ℝ} {Z : Ω' → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => |X n i ω| ^ (2 + δ)) (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hσ_pos : ∀ n, 0 < ∑ i : Fin (r n), Var[X n i; P n])
    (hlyap : Tendsto (fun n =>
      (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n])) ^ (-(2 + δ)) *
        ∑ i : Fin (r n), ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (∑ j : Fin (r n), Var[X n j; P n])⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (∑ j : Fin (r n), Var[X n j; P n]) ≤ (X n i ω) ^ 2},
          (X n i ω) ^ 2 ∂(P n)) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun n ω => (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n]))⁻¹ *
        ∑ i : Fin (r n), X n i ω)
      atTop Z P P' :=
  result_9_2_lyapunov_condition_implies_clt_eventually hδ hmeas hindep hint hmean
    (Eventually.of_forall hσ_pos) hlyap hZ

/-- PSE Result (9.2 moment and variance bounds imply Lyapunov's condition).
If `δ > 0`, `X n : Fin n → Ω n → ℝ` satisfies `sup_{n,i} E|X_{n,i}|^{2+δ} ≤ B`, and
`liminf_{n → ∞} σ̄_n² / n > 0`, then the centered array `X_{n,i} - E[X_{n,i}]` satisfies Lyapunov's
condition `σ̄_n^{-(2+δ)} ∑_{i < n} E|X_{n,i} - E[X_{n,i}]|^{2+δ} → 0`. -/
theorem result_9_2_moment_variance_bounds_imply
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n : ℕ, Fin n → Ω n → ℝ} {δ B : ℝ}
    (hδ : 0 < δ)
    (hmeas : ∀ n i, AEMeasurable (X n i) (P n))
    (hint : ∀ n i, Integrable (fun ω => |X n i ω| ^ (2 + δ)) (P n))
    (hB : ∀ n (i : Fin n), (∫ ω, |X n i ω| ^ (2 + δ) ∂(P n)) ≤ B)
    (hvar_liminf : 0 < Filter.liminf
      (fun n : ℕ => (∑ j : Fin n, Var[X n j; P n]) / (n : ℝ)) atTop) :
    Tendsto (fun n : ℕ =>
      (Real.sqrt (∑ j : Fin n, Var[X n j; P n])) ^ (-(2 + δ)) *
        ∑ i : Fin n, ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n))
      atTop (𝓝 0) := by
  set c := Filter.liminf (fun n : ℕ => (∑ j : Fin n, Var[X n j; P n]) / (n : ℝ)) atTop / 2
  have hc_pos : 0 < c := half_pos hvar_liminf
  have hc_lt : c < Filter.liminf (fun n : ℕ => (∑ j : Fin n, Var[X n j; P n]) / (n : ℝ)) atTop :=
    half_lt_self hvar_liminf
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (∑ j : Fin n, Var[X n j; P n]) / (n : ℝ)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n =>
      div_nonneg (Finset.sum_nonneg fun _ _ => variance_nonneg _ _) (Nat.cast_nonneg n))⟩
  have hev_c : ∀ᶠ n : ℕ in atTop, c < (∑ j : Fin n, Var[X n j; P n]) / (n : ℝ) :=
    eventually_lt_of_lt_liminf hc_lt hbdd_below
  set B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hlim_rhs : Tendsto (fun n : ℕ =>
      (c ^ (-(1 + δ / 2)) * ((2 : ℝ) ^ (3 + δ) * B')) * (n : ℝ) ^ (-(δ / 2)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul (c ^ (-(1 + δ / 2)) * ((2 : ℝ) ^ (3 + δ) * B'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun n => mul_nonneg
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [eventually_ge_atTop 1, hev_c] with n hn1 hnc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set σ2 := ∑ j : Fin n, Var[X n j; P n]
  have hσ2_ge : c * (n : ℝ) ≤ σ2 := by
    have hlt := mul_lt_mul_of_pos_right hnc hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hlt
    exact hlt.le
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (mul_pos hc_pos hn_pos) hσ2_ge
  have hpow_le : (Real.sqrt σ2) ^ (-(2 + δ)) ≤ (c * (n : ℝ)) ^ (-(1 + δ / 2)) := by
    have h1 : (Real.sqrt σ2) ^ (-(2 + δ)) = σ2 ^ (-(1 + δ / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσ2_pos.le]
      congr 1; ring
    rw [h1, Real.rpow_neg hσ2_pos.le, Real.rpow_neg (mul_pos hc_pos hn_pos).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hc_pos hn_pos) _)
      (Real.rpow_le_rpow (mul_pos hc_pos hn_pos).le hσ2_ge (by linarith))
  have hsum_le : (∑ i : Fin n, ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n)) ≤
      (n : ℝ) * ((2 : ℝ) ^ (3 + δ) * B') := by
    calc (∑ i : Fin n, ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n))
        ≤ ∑ _i : Fin n, (2 : ℝ) ^ (3 + δ) * B' := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci := (centered_abs_rpow_bound (by linarith : 1 ≤ 2 + δ) (hmeas n i) (hint n i)).2
          have hexp : (2 : ℝ) ^ (2 + δ + 1) = (2 : ℝ) ^ (3 + δ) := by congr 1; ring
          rw [hexp] at hci
          exact hci.trans (mul_le_mul_of_nonneg_left
            ((hB n i).trans (le_max_left B 0)) (Real.rpow_nonneg zero_le_two _))
      _ = (n : ℝ) * ((2 : ℝ) ^ (3 + δ) * B') := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (Real.sqrt σ2) ^ (-(2 + δ)) *
        ∑ i : Fin n, ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n)
      ≤ (c * (n : ℝ)) ^ (-(1 + δ / 2)) * ((n : ℝ) * ((2 : ℝ) ^ (3 + δ) * B')) := by
        refine mul_le_mul hpow_le hsum_le
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (mul_pos hc_pos hn_pos).le _)
    _ = (c ^ (-(1 + δ / 2)) * ((2 : ℝ) ^ (3 + δ) * B')) *
          ((n : ℝ) ^ (-(1 + δ / 2)) * (n : ℝ)) := by
        rw [Real.mul_rpow hc_pos.le hn_pos.le]
        ring
    _ = (c ^ (-(1 + δ / 2)) * ((2 : ℝ) ^ (3 + δ) * B')) * (n : ℝ) ^ (-(δ / 2)) := by
        congr 1
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; ring

/-- PSE Result (9.2 moment and variance bounds imply Lyapunov's condition).
General row lengths: if `r n → ∞`, `δ > 0`,
`sup_{n,i} E|X_{n,i}|^{2+δ} ≤ B`, and `liminf_{n → ∞} σ̄_n² / r_n > 0`, then the centered Lyapunov
ratio `σ̄_n^{-(2+δ)} ∑_{i < r_n} E|X_{n,i} - E[X_{n,i}]|^{2+δ}` tends to `0`. -/
theorem result_9_2_moment_variance_bounds_imply_rowLength
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {r : ℕ → ℕ} {X : ∀ n : ℕ, Fin (r n) → Ω n → ℝ} {δ B : ℝ}
    (hδ : 0 < δ) (hr : Tendsto r atTop atTop)
    (hmeas : ∀ n i, AEMeasurable (X n i) (P n))
    (hint : ∀ n i, Integrable (fun ω => |X n i ω| ^ (2 + δ)) (P n))
    (hB : ∀ n (i : Fin (r n)), (∫ ω, |X n i ω| ^ (2 + δ) ∂(P n)) ≤ B)
    (hvar_liminf : 0 < Filter.liminf
      (fun n : ℕ => (∑ j : Fin (r n), Var[X n j; P n]) / (r n : ℝ)) atTop) :
    Tendsto (fun n : ℕ =>
      (Real.sqrt (∑ j : Fin (r n), Var[X n j; P n])) ^ (-(2 + δ)) *
        ∑ i : Fin (r n), ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n))
      atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) ≤ 2 + δ := by linarith
  set c := Filter.liminf
    (fun n : ℕ => (∑ j : Fin (r n), Var[X n j; P n]) / (r n : ℝ)) atTop / 2
  have hc_pos : 0 < c := half_pos hvar_liminf
  have hc_lt : c < Filter.liminf
      (fun n : ℕ => (∑ j : Fin (r n), Var[X n j; P n]) / (r n : ℝ)) atTop :=
    half_lt_self hvar_liminf
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (∑ j : Fin (r n), Var[X n j; P n]) / (r n : ℝ)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n =>
      div_nonneg (Finset.sum_nonneg fun _ _ => variance_nonneg _ _) (Nat.cast_nonneg _))⟩
  have hev_c : ∀ᶠ n : ℕ in atTop, c < (∑ j : Fin (r n), Var[X n j; P n]) / (r n : ℝ) :=
    eventually_lt_of_lt_liminf hc_lt hbdd_below
  set B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  set K : ℝ := (2 : ℝ) ^ (2 + δ) * (B' + (1 + B') ^ (2 + δ))
  have hone : ∀ x : ℝ, |x| ≤ 1 + |x| ^ (2 + δ) := by
    intro x
    by_cases h1 : |x| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg x) (2 + δ)]
    · have hgt : 1 ≤ |x| := (not_le.mp h1).le
      have h2 := Real.rpow_le_rpow_of_exponent_le hgt hp1
      rw [Real.rpow_one] at h2
      linarith
  have hcent : ∀ n (i : Fin (r n)),
      (∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n)) ≤ K := by
    intro n i
    set μ := ∫ ω', X n i ω' ∂(P n)
    have hX1 : Integrable (X n i) (P n) := by
      refine ((integrable_const (1 : ℝ)).add (hint n i)).mono' (hmeas n i).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      exact hone _
    have hμ_le : |μ| ≤ 1 + B' := by
      calc |μ| ≤ ∫ ω, |X n i ω| ∂(P n) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (X n i)
        _ ≤ ∫ ω, (1 + |X n i ω| ^ (2 + δ)) ∂(P n) :=
            integral_mono hX1.abs ((integrable_const _).add (hint n i)) fun ω => hone _
        _ = 1 + ∫ ω, |X n i ω| ^ (2 + δ) ∂(P n) := by
            rw [integral_add (integrable_const _) (hint n i), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
        _ ≤ 1 + B' := by linarith [hB n i, le_max_left B 0]
    have hpt : ∀ ω, |X n i ω - μ| ^ (2 + δ) ≤
        (2 : ℝ) ^ (2 + δ) * (|X n i ω| ^ (2 + δ) + |μ| ^ (2 + δ)) := by
      intro ω
      set m : ℝ := max |X n i ω| |μ|
      have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
      have hsub : |X n i ω - μ| ≤ 2 * m := by
        have h1 := abs_sub (X n i ω) μ
        have h2 : |X n i ω| ≤ m := le_max_left _ _
        have h3 : |μ| ≤ m := le_max_right _ _
        linarith
      have hr1 : |X n i ω - μ| ^ (2 + δ) ≤ (2 * m) ^ (2 + δ) :=
        Real.rpow_le_rpow (abs_nonneg _) hsub (by linarith)
      rw [Real.mul_rpow zero_le_two hm_nn] at hr1
      have hm : m ^ (2 + δ) ≤ |X n i ω| ^ (2 + δ) + |μ| ^ (2 + δ) := by
        rcases max_cases |X n i ω| |μ| with ⟨heq, _⟩ | ⟨heq, _⟩
        · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (abs_nonneg μ) (2 + δ)]
        · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (abs_nonneg (X n i ω)) (2 + δ)]
      exact hr1.trans (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg zero_le_two _))
    have hdom : Integrable
        (fun ω => (2 : ℝ) ^ (2 + δ) * (|X n i ω| ^ (2 + δ) + |μ| ^ (2 + δ))) (P n) :=
      ((hint n i).add (integrable_const _)).const_mul _
    have hInt_c : Integrable (fun ω => |X n i ω - μ| ^ (2 + δ)) (P n) := by
      refine hdom.mono' ?_ (ae_of_all _ fun ω => ?_)
      · exact (continuous_abs.rpow_const fun _ => Or.inr (by linarith)).comp_aestronglyMeasurable
          ((hmeas n i).aestronglyMeasurable.sub aestronglyMeasurable_const)
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpt ω
    calc (∫ ω, |X n i ω - μ| ^ (2 + δ) ∂(P n))
        ≤ ∫ ω, (2 : ℝ) ^ (2 + δ) * (|X n i ω| ^ (2 + δ) + |μ| ^ (2 + δ)) ∂(P n) :=
          integral_mono hInt_c hdom hpt
      _ = (2 : ℝ) ^ (2 + δ) * ((∫ ω, |X n i ω| ^ (2 + δ) ∂(P n)) + |μ| ^ (2 + δ)) := by
          rw [integral_const_mul, integral_add (hint n i) (integrable_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ ≤ K := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add ((hB n i).trans (le_max_left _ _)) ?_) (Real.rpow_nonneg zero_le_two _)
          exact Real.rpow_le_rpow (abs_nonneg _) hμ_le (by linarith)
  have hlim_rhs : Tendsto (fun n : ℕ =>
      (c ^ (-(1 + δ / 2)) * K) * ((r n : ℕ) : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop).comp hr
    simpa using h1.const_mul (c ^ (-(1 + δ / 2)) * K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun n => mul_nonneg
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [hr.eventually_ge_atTop 1, hev_c] with n hn1 hnc
  have hn_pos : (0 : ℝ) < (r n : ℝ) := Nat.cast_pos.mpr hn1
  set σ2 := ∑ j : Fin (r n), Var[X n j; P n]
  have hσ2_ge : c * (r n : ℝ) ≤ σ2 := by
    have hlt := mul_lt_mul_of_pos_right hnc hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hlt
    exact hlt.le
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (mul_pos hc_pos hn_pos) hσ2_ge
  have hpow_le : (Real.sqrt σ2) ^ (-(2 + δ)) ≤ (c * (r n : ℝ)) ^ (-(1 + δ / 2)) := by
    have h1 : (Real.sqrt σ2) ^ (-(2 + δ)) = σ2 ^ (-(1 + δ / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσ2_pos.le]
      congr 1; ring
    rw [h1, Real.rpow_neg hσ2_pos.le, Real.rpow_neg (mul_pos hc_pos hn_pos).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hc_pos hn_pos) _)
      (Real.rpow_le_rpow (mul_pos hc_pos hn_pos).le hσ2_ge (by linarith))
  have hsum_le : (∑ i : Fin (r n), ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n)) ≤
      (r n : ℝ) * K := by
    calc (∑ i : Fin (r n), ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n))
        ≤ ∑ _i : Fin (r n), K := Finset.sum_le_sum fun i _ => hcent n i
      _ = (r n : ℝ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (Real.sqrt σ2) ^ (-(2 + δ)) *
        ∑ i : Fin (r n), ∫ ω, |X n i ω - ∫ ω', X n i ω' ∂(P n)| ^ (2 + δ) ∂(P n)
      ≤ (c * (r n : ℝ)) ^ (-(1 + δ / 2)) * ((r n : ℝ) * K) := by
        refine mul_le_mul hpow_le hsum_le
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (mul_pos hc_pos hn_pos).le _)
    _ = (c ^ (-(1 + δ / 2)) * K) * ((r n : ℝ) ^ (-(1 + δ / 2)) * (r n : ℝ)) := by
        rw [Real.mul_rpow hc_pos.le hn_pos.le]
        ring
    _ = (c ^ (-(1 + δ / 2)) * K) * (r n : ℝ) ^ (-(δ / 2)) := by
        congr 1
        nth_rw 2 [← Real.rpow_one (r n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; ring

/-- Helper: deterministic scalar rescaling of `TendstoInDistribution` across varying probability
spaces via `Measure.infinitePi` and Slutsky's product lemma. -/
private lemma tendstoInDistribution_const_mul_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_seq : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hZ : TendstoInDistribution Z_seq atTop Z₀ P P')
    (ha : Tendsto a atTop (𝓝 a₀)) :
    TendstoInDistribution (fun n ω => a n * Z_seq n ω) atTop (fun ω' => a₀ * Z₀ ω') P P' := by
  have hprob : ∀ n, IsProbabilityMeasure ((P n).map (Z_seq n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hZ.forall_aemeasurable n)
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi (fun n => (P n).map (Z_seq n))
  let W : ℕ → (ℕ → ℝ) → ℝ := fun n q => q n
  have hW_mp : ∀ n, MeasurePreserving (W n) Q ((P n).map (Z_seq n)) :=
    fun n => measurePreserving_eval_infinitePi _ n
  have hW_dist : TendstoInDistribution W atTop Z₀ (fun _ => Q) P' := by
    refine ⟨fun n => (measurable_pi_apply n).aemeasurable, hZ.aemeasurable_limit, ?_⟩
    refine hZ.tendsto.congr fun n => ?_
    ext s hs
    change ((P n).map (Z_seq n)) s = (Q.map (W n)) s
    rw [(hW_mp n).map_eq]
  have ha_inm : TendstoInMeasure Q (fun n _ => a n) atTop (fun _ => a₀) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hev : ∀ᶠ n in atTop, ‖a n - a₀‖ < ε :=
      (tendsto_iff_norm_sub_tendsto_zero.mp ha).eventually (Iio_mem_nhds hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hempty : {q : ℕ → ℝ | ε ≤ ‖a n - a₀‖} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_le.mpr hn
    change (0 : ℝ≥0∞) = Q {q : ℕ → ℝ | ε ≤ ‖a n - a₀‖}
    rw [hempty, measure_empty]
  have hprod := hW_dist.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (continuous_snd.mul continuous_fst)
    ha_inm (fun _ => aemeasurable_const)
  refine ⟨fun n => (hZ.forall_aemeasurable n).const_mul (a n),
    hZ.aemeasurable_limit.const_mul a₀, ?_⟩
  refine hprod.tendsto.congr fun n => ?_
  ext s hs
  change (Q.map (fun q => a n * W n q)) s = ((P n).map (fun ω => a n * Z_seq n ω)) s
  have hm : Measurable (fun u : ℝ => a n * u) := measurable_const_mul (a n)
  have h1 : Q.map (fun q => a n * W n q) = (Q.map (W n)).map (fun u => a n * u) :=
    (Measure.map_map hm (measurable_pi_apply n)).symm
  have h2 : (P n).map (fun ω => a n * Z_seq n ω) = ((P n).map (Z_seq n)).map (fun u => a n * u) :=
    (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hZ.forall_aemeasurable n)).symm
  rw [h1, h2, (hW_mp n).map_eq]

/-- PSE Theorem 9.2.
Central Limit Theorem for heterogeneous means: for row-wise mutually independent `X n : Fin n → Ω n → ℝ`
satisfying `sup_{n,i} E|X_{n,i}|^{2+δ} ≤ B` (`δ > 0`) and `n⁻¹ ∑_{i < n} Var[X_{n,i}] → σ²`
(`σ² ≥ 0`), `√n (X̄_n - E[X̄_n]) →_d N(0, σ²)` (including the degenerate case `σ² = 0`, where
`gaussianReal 0 0 = dirac 0`). -/
theorem theorem_9_2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n : ℕ, Fin n → Ω n → ℝ} {Z : Ω' → ℝ} {δ B σ_sq : ℝ}
    (hδ : 0 < δ) (hσ_nn : 0 ≤ σ_sq)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => |X n i ω| ^ (2 + δ)) (P n))
    (hB : ∀ n (i : Fin n), (∫ ω, |X n i ω| ^ (2 + δ) ∂(P n)) ≤ B)
    (hvar_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, Var[X n i; P n])
      atTop (𝓝 σ_sq))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ_sq, hσ_nn⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) *
        (((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω) -
          ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n)))
      atTop Z P P' := by
  let Y : ∀ n : ℕ, Fin n → Ω n → ℝ := fun n i ω => X n i ω - ∫ ω', X n i ω' ∂(P n)
  let W : ∀ n : ℕ, Ω n → ℝ := fun n ω =>
    Real.sqrt (n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω) -
      ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n))
  have hX_L2 : ∀ n i, MemLp (X n i) 2 (P n) :=
    fun n i => memLp_two_of_integrable_abs_rpow (by linarith) (hmeas n i).aemeasurable (hint n i)
  have hX_int : ∀ n i, Integrable (X n i) (P n) :=
    fun n i => (hX_L2 n i).integrable one_le_two
  have hW_eq : ∀ n ω, W n ω = (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, Y n i ω := by
    intro n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [W]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmean_sum : (∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, X n i ω') ∂(P n)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', X n i ω' ∂(P n) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hX_int n i]
      dsimp [W, Y]
      rw [hmean_sum, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc]
      congr 1
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      linarith
  have hW_meas : ∀ n, Measurable (W n) := fun n => by
    have : W n = fun ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, Y n i ω := funext (hW_eq n)
    rw [this]
    exact (Finset.measurable_sum _ fun i _ => (hmeas n i).sub_const _).const_mul _
  have hY_meas : ∀ n i, Measurable (Y n i) := fun n i => (hmeas n i).sub_const _
  have hY_indep : ∀ n, iIndepFun (Y n) (P n) :=
    fun n => (hindep n).comp (fun i u => u - ∫ ω', X n i ω' ∂(P n))
      (fun _ => measurable_id.sub_const _)
  have hY_L2 : ∀ n i, MemLp (Y n i) 2 (P n) :=
    fun n i => (hX_L2 n i).sub (memLp_const _)
  have hY_mean : ∀ n i, (∫ ω, Y n i ω ∂(P n)) = 0 := by
    intro n i
    dsimp [Y]
    rw [integral_sub (hX_int n i) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hY_var : ∀ n i, Var[Y n i; P n] = Var[X n i; P n] := by
    intro n i
    have : Y n i = fun ω => X n i ω + (-∫ ω', X n i ω' ∂(P n)) := funext fun _ => sub_eq_add_neg _ _
    rw [this, variance_add_const (hmeas n i).aestronglyMeasurable]
  rcases eq_or_lt_of_le hσ_nn with rfl | hσ_pos
  · -- Case `σ² = 0`
    have hZ_dirac : P'.map Z = Measure.dirac 0 := by
      have h0nn : (⟨0, hσ_nn⟩ : ℝ≥0) = (0 : ℝ≥0) := NNReal.eq rfl
      rw [hZ.map_eq, h0nn, gaussianReal_zero_var]
    have hW_mean : ∀ n, (∫ ω, W n ω ∂(P n)) = 0 := by
      intro n
      simp_rw [hW_eq n]
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hY_L2 n i).integrable one_le_two]
      simp [hY_mean]
    have hW_var : Tendsto (fun n => Var[W n; P n]) atTop (𝓝 0) := by
      refine hvar_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hfn : W n = fun ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, Y n i ω := funext (hW_eq n)
      have hsum_fn : (fun ω => ∑ i : Fin n, Y n i ω) = ∑ i : Fin n, Y n i := by ext ω; simp
      rw [hfn, variance_const_mul, inv_pow, Real.sq_sqrt hn_pos.le, hsum_fn,
        IndepFun.variance_sum (fun i _ => hY_L2 n i)
          (fun i _ j _ hij => (hY_indep n).indepFun hij)]
      simp_rw [hY_var]
    have htail : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n) {ω | ε ≤ |W n ω|}) atTop (𝓝 0) := by
      intro ε hε
      have hlim_r : Tendsto (fun n => ENNReal.ofReal (Var[W n; P n] / ε ^ 2)) atTop (𝓝 0) := by
        have h1 := hW_var.div_const (ε ^ 2)
        rw [zero_div] at h1
        simpa using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_r
        (fun _ => zero_le) fun n => ?_
      have hW_L2 : MemLp (W n) 2 (P n) := by
        have hfn : W n = fun ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, Y n i ω := funext (hW_eq n)
        rw [hfn]
        exact (memLp_finsetSum _ fun i _ => hY_L2 n i).const_mul _
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hW_L2 hε
      simpa [hW_mean n] using hcheb
    refine ⟨fun n => (hW_meas n).aemeasurable, hZ.aemeasurable, ?_⟩
    let μs : ℕ → ProbabilityMeasure ℝ :=
      fun n => ⟨(P n).map (W n), isProbabilityMeasure_map_of_aemeasurable (hW_meas n).aemeasurable⟩
    let μ₀ : ProbabilityMeasure ℝ :=
      ⟨P'.map Z, isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable⟩
    change Tendsto μs atTop (𝓝 μ₀)
    refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le fun F hF => ?_
    by_cases h0 : (0 : ℝ) ∈ F
    · rw [← ENNReal.coe_le_coe,
        ENNReal.ofNNReal_limsup (isBoundedUnder_of_eventually_le (a := 1)
          (Eventually.of_forall fun _ => by simp)),
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      have hm : (μ₀ : Measure ℝ) F = 1 := by
        change (P'.map Z) F = 1
        rw [hZ_dirac, Measure.dirac_apply' 0 hF.measurableSet]
        simp [h0]
      rw [hm]
      have hall : ∀ n, (ENNReal.ofNNReal ∘ fun j => μs j F) n ≤ 1 := by
        intro n
        simp only [Function.comp_apply, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        exact prob_le_one
      exact (limsup_le_limsup (Eventually.of_forall hall)).trans (by simp)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl 0 h0
      have hsub : F ⊆ {z : ℝ | ε ≤ |z|} := by
        intro z hzF
        by_contra hlt
        have hzb : z ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact not_le.mp hlt
        exact hball hzb hzF
      have hlim0 : Tendsto (fun n => μs n F) atTop (𝓝 0) := by
        have hF_en : Tendsto (fun n => (μs n : Measure ℝ) F) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail ε hε)
            (fun _ => zero_le) fun n => ?_
          calc (μs n : Measure ℝ) F
              ≤ (μs n : Measure ℝ) {z : ℝ | ε ≤ |z|} := measure_mono hsub
            _ = (P n) {ω | ε ≤ |W n ω|} :=
                Measure.map_apply (hW_meas n) (isClosed_le continuous_const continuous_abs).measurableSet
        have hnn := (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hF_en
        rw [ENNReal.toNNReal_zero] at hnn
        exact hnn.congr fun _ => rfl
      rw [hlim0.limsup_eq]
      exact zero_le
  · -- Case `σ² > 0`: R9.2b + R9.2a + Slutsky scaling
    have hvar_div : Tendsto (fun n : ℕ => (∑ i : Fin n, Var[X n i; P n]) / (n : ℝ))
        atTop (𝓝 σ_sq) := by
      refine hvar_lim.congr fun n => ?_
      ring
    have hliminf : 0 < Filter.liminf
        (fun n : ℕ => (∑ j : Fin n, Var[X n j; P n]) / (n : ℝ)) atTop := by
      rw [hvar_div.liminf_eq]
      exact hσ_pos
    have hlyap_X := result_9_2_moment_variance_bounds_imply hδ
      (fun n i => (hmeas n i).aemeasurable) hint hB hliminf
    have hlyap_Y : Tendsto (fun n : ℕ =>
        (Real.sqrt (∑ j : Fin n, Var[Y n j; P n])) ^ (-(2 + δ)) *
          ∑ i : Fin n, ∫ ω, |Y n i ω| ^ (2 + δ) ∂(P n)) atTop (𝓝 0) := by
      refine hlyap_X.congr fun n => ?_
      simp_rw [hY_var]
      rfl
    have hY_int : ∀ n i, Integrable (fun ω => |Y n i ω| ^ (2 + δ)) (P n) :=
      fun n i => (centered_abs_rpow_bound (by linarith) (hmeas n i).aemeasurable (hint n i)).1
    have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < ∑ i : Fin n, Var[Y n i; P n] := by
      filter_upwards [eventually_ge_atTop 1, hvar_div.eventually (lt_mem_nhds hσ_pos)] with n hn1 hn
      simp_rw [hY_var]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hmul := mul_lt_mul_of_pos_right hn hn_pos
      rwa [zero_mul, div_mul_cancel₀ _ hn_pos.ne'] at hmul
    have hZ0 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hclt_std := (result_9_2_lyapunov_condition_implies_clt_eventually hδ
      hY_meas hY_indep hY_int hY_mean hev_pos hlyap_Y hZ0).2
    let a : ℕ → ℝ := fun (n : ℕ) => Real.sqrt ((n : ℝ)⁻¹ * ∑ j : Fin n, Var[Y n j; P n])
    have ha_lim : Tendsto a atTop (𝓝 (Real.sqrt σ_sq)) := by
      have h1 : Tendsto (fun (n : ℕ) => (n : ℝ)⁻¹ * ∑ j : Fin n, Var[Y n j; P n])
          atTop (𝓝 σ_sq) := by
        refine hvar_lim.congr fun n => ?_
        simp_rw [hY_var]
      exact (Real.continuous_sqrt.tendsto σ_sq).comp h1
    have hscaled := tendstoInDistribution_const_mul_varying hclt_std ha_lim
    have hlim_law : (gaussianReal 0 1).map (fun u : ℝ => Real.sqrt σ_sq * u) = P'.map Z := by
      have hg := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt σ_sq)
      have hv_eq : NNReal.mk ((Real.sqrt σ_sq) ^ 2) (sq_nonneg _) * 1 = ⟨σ_sq, hσ_nn⟩ := by
        ext
        change (Real.sqrt σ_sq) ^ 2 * 1 = σ_sq
        rw [mul_one, Real.sq_sqrt hσ_pos.le]
      rw [mul_zero, hv_eq] at hg
      exact hg.trans hZ.map_eq.symm
    refine ⟨fun n => (hW_meas n).aemeasurable, hZ.aemeasurable, ?_⟩
    have htend : Tendsto (β := ProbabilityMeasure ℝ)
        (fun n => ⟨(P n).map (fun ω => a n * ((Real.sqrt (∑ j : Fin n, Var[Y n j; P n]))⁻¹ *
          ∑ i : Fin n, Y n i ω)), inferInstance⟩)
        atTop (𝓝 ⟨P'.map Z, isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable⟩) := by
      have htarget : (⟨(gaussianReal 0 1).map (fun u : ℝ => Real.sqrt σ_sq * u), inferInstance⟩ :
          ProbabilityMeasure ℝ) =
          ⟨P'.map Z, isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable⟩ := by
        ext s hs; exact congrArg (fun μ => μ s) hlim_law
      rw [← htarget]
      exact hscaled.tendsto
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hev_pos] with n hn1 hpos_n
    ext s hs
    change ((P n).map (fun ω => a n * ((Real.sqrt (∑ j : Fin n, Var[Y n j; P n]))⁻¹ *
      ∑ i : Fin n, Y n i ω))) s = ((P n).map (W n)) s
    congr 1
    refine Measure.map_congr (ae_of_all _ fun ω => ?_)
    rw [hW_eq n ω]
    dsimp [a]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv, ← mul_assoc,
      mul_assoc (Real.sqrt (n : ℝ))⁻¹,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos_n).ne', mul_one]

/-! ### Section 9.3: Multivariate Heterogeneous CLTs -/

/-- PSE Theorem 9.3.
Factor-invariant Multivariate Lindeberg Central Limit Theorem (covering Definition 9.11 matrix
square roots `B_n B_nᵀ = Σ̄_n`, symmetric or non-symmetric): if `X n : Fin (r n) → Ω n → ℝ^k` are
row-wise mutually independent with mean `0`, `MemLp 2`, positive minimum quadratic-form bound
`∀ v, ν_n² ‖v‖² ≤ vᵀ Σ̄_n v` (`ν_n > 0`), and norm Lindeberg condition `(9.6)`, then
`B_n⁻¹ *ᵥ ∑_{i < r_n} X_{n,i} →_d N(0, I_k)` for every matrix square root `B_n` solving
`B_n * B_nᵀ = Σ̄_n`. -/
theorem theorem_9_3_factor
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {r : ℕ → ℕ}
    {X : ∀ n, Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {ν : ℕ → ℝ} {B : ℕ → Matrix (Fin k) (Fin k) ℝ}
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hν_pos : ∀ n, 0 < ν n)
    (hν_eig : ∀ n (v : EuclideanSpace ℝ (Fin k)),
      (ν n) ^ 2 * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (X n j) (P n)) *ᵥ v.ofLp)
    (hB : ∀ n, B n * (B n)ᵀ = ∑ j : Fin (r n), covMatrix (X n j) (P n))
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖X n i ω‖ ^ 2},
          ‖X n i ω‖ ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P') :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2 ((B n)⁻¹ *ᵥ (∑ i : Fin (r n), X n i ω).ofLp))
      atTop Z P P' := by
  let S_vec : ∀ n, Ω n → EuclideanSpace ℝ (Fin k) :=
    fun n ω => WithLp.toLp 2 ((B n)⁻¹ *ᵥ (∑ i : Fin (r n), X n i ω).ofLp)
  have hS_meas : ∀ n, Measurable (S_vec n) := by
    intro n
    change Measurable (fun ω =>
      ProbabilityTheory.matrixToEuclideanCLMRect (B n)⁻¹ (∑ i : Fin (r n), X n i ω))
    exact (ProbabilityTheory.matrixToEuclideanCLMRect (B n)⁻¹).continuous.measurable.comp
      (Finset.measurable_sum _ fun i _ => hmeas n i)
  have hB_unit : ∀ n, IsUnit (B n) := by
    intro n
    have hinj : Function.Injective (B n)ᵀ.mulVec := by
      intro x y hxy
      have hsub : (B n)ᵀ *ᵥ (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (x - y)
      have hquad : v.ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (X n j) (P n)) *ᵥ v.ofLp = 0 := by
        rw [← hB n, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero]
      have hle := hν_eig n v
      rw [hquad] at hle
      have hv0 : ‖v‖ ^ 2 ≤ 0 := by
        nlinarith [sq_pos_of_pos (hν_pos n), sq_nonneg ‖v‖]
      have hnorm0 : ‖v‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg _))
      have hv_eq0 : v = 0 := norm_eq_zero.mp hnorm0
      exact sub_eq_zero.mp (congrArg WithLp.ofLp hv_eq0)
    have hdetT : IsUnit (B n)ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    rw [Matrix.det_transpose] at hdetT
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdetT
  rw [tendstoInDistribution_iff_weakConverges (fun n => (hS_meas n).aemeasurable) hZ.aemeasurable,
    hZ.map_eq]
  have : ∀ n, IsProbabilityMeasure ((P n).map (S_vec n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hS_meas n).aemeasurable
  refine AsymptoticStatistics.ForMathlib.cramerWold_weakConverges_euclidean fun lam => ?_
  have hproj_meas : Measurable (fun v : EuclideanSpace ℝ (Fin k) => ⟪lam, v⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hmap_n : ∀ n, ((P n).map (S_vec n)).map (fun v => ⟪lam, v⟫) =
      (P n).map (fun ω => ⟪lam, S_vec n ω⟫) :=
    fun n => Measure.map_map hproj_meas (hS_meas n)
  have hone_psd : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hmap_lim : (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).map (fun v => ⟪lam, v⟫) =
      gaussianReal 0 ⟨‖lam‖ ^ 2, sq_nonneg _⟩ := by
    rw [ProbabilityTheory.multivariateGaussian_map_inner_eq_gaussianReal lam hone_psd]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by
      rw [Matrix.one_mulVec]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
    change lam.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ lam.ofLp = ‖lam‖ ^ 2
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  simp_rw [hmap_n, hmap_lim]
  rcases eq_or_ne lam 0 with rfl | hlam_ne
  · have h0_eq : (fun n => (P n).map (fun ω => ⟪(0 : EuclideanSpace ℝ (Fin k)), S_vec n ω⟫)) =
        fun _ => Measure.dirac 0 := by
      ext n s hs
      simp [inner_zero_left]
    have h0_gauss : gaussianReal 0 ⟨‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2, sq_nonneg _⟩ =
        Measure.dirac 0 := by
      have h0nn : (⟨‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2, sq_nonneg _⟩ : ℝ≥0) = (0 : ℝ≥0) :=
        NNReal.eq (by change ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0; simp)
      rw [h0nn, gaussianReal_zero_var]
    rw [h0_eq, h0_gauss]
    intro f
    exact tendsto_const_nhds
  · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    let lam0 : EuclideanSpace ℝ (Fin k) := ‖lam‖⁻¹ • lam
    have hlam0_norm : ‖lam0‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hlam_pos.ne']
    let u : ℕ → EuclideanSpace ℝ (Fin k) :=
      fun n => WithLp.toLp 2 (((B n)⁻¹)ᵀ *ᵥ lam0.ofLp)
    have hBT_u : ∀ n, (B n)ᵀ *ᵥ (u n).ofLp = lam0.ofLp := by
      intro n
      dsimp [u]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hB_unit n)),
        Matrix.transpose_one, Matrix.one_mulVec]
    have hu_quad : ∀ n, (u n).ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (X n j) (P n)) *ᵥ (u n).ofLp = 1 := by
      intro n
      rw [← hB n, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hBT_u n]
      have hsq : ‖lam0‖ ^ 2 = lam0.ofLp ⬝ᵥ lam0.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      linarith [hsq, show ‖lam0‖ ^ 2 = 1 from by rw [hlam0_norm]; norm_num]
    have hu_norm_sq : ∀ n, ‖u n‖ ^ 2 ≤ ((ν n) ^ 2)⁻¹ := by
      intro n
      have h1 := hν_eig n (u n)
      rw [hu_quad n, mul_comm] at h1
      rw [← one_div]
      exact (le_div_iff₀ (sq_pos_of_pos (hν_pos n))).mpr h1
    let U : ∀ n, Fin (r n) → Ω n → ℝ := fun n i ω => ⟪u n, X n i ω⟫
    have hU_meas : ∀ n i, Measurable (U n i) :=
      fun n i => (continuous_const.inner continuous_id).measurable.comp (hmeas n i)
    have hU_indep : ∀ n, iIndepFun (U n) (P n) :=
      fun n => (hindep n).comp (fun _ v => ⟪u n, v⟫)
        (fun _ => (continuous_const.inner continuous_id).measurable)
    have hU_L2 : ∀ n i, MemLp (U n i) 2 (P n) := by
      intro n i
      refine ((hL2 n i).norm.const_mul ‖u n‖).mono
        (hU_meas n i).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      simp only [Real.norm_eq_abs, U]
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact abs_real_inner_le_norm (u n) (X n i ω)
    have hU_mean : ∀ n i, (∫ ω, U n i ω ∂(P n)) = 0 := by
      intro n i
      have hInt_X : Integrable (X n i) (P n) := (hL2 n i).integrable one_le_two
      have hlin_u : (fun ω => ⟪u n, X n i ω⟫) = fun ω => (innerSL ℝ (u n)) (X n i ω) := rfl
      dsimp [U]
      rw [hlin_u, ContinuousLinearMap.integral_comp_comm _ hInt_X, hmean n i, map_zero]
    have hU_var_sum : ∀ n, (∑ i : Fin (r n), Var[U n i; P n]) = 1 := by
      intro n
      simp_rw [U, variance_inner_eq_dotProduct_covMatrix (hL2 n _)]
      have hsum_dot : (∑ i : Fin (r n), (u n).ofLp ⬝ᵥ covMatrix (X n i) (P n) *ᵥ (u n).ofLp) =
          (u n).ofLp ⬝ᵥ (∑ i : Fin (r n), covMatrix (X n i) (P n)) *ᵥ (u n).ofLp := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
      rw [hsum_dot, hu_quad n]
    have hU_lin : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (∑ j : Fin (r n), Var[U n j; P n])⁻¹ *
          ∑ i : Fin (r n), ∫ ω in {ω | ε * (∑ j : Fin (r n), Var[U n j; P n]) ≤ (U n i ω) ^ 2},
            (U n i ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlin ε hε)
        (fun n => mul_nonneg
          (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => variance_nonneg _ _))
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) fun n => ?_
      rw [hU_var_sum n, inv_one, one_mul, mul_one, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcs : ∀ ω, (U n i ω) ^ 2 ≤ ((ν n) ^ 2)⁻¹ * ‖X n i ω‖ ^ 2 := by
        intro ω
        calc (U n i ω) ^ 2 = |⟪u n, X n i ω⟫| ^ 2 := (sq_abs _).symm
          _ ≤ (‖u n‖ * ‖X n i ω‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          _ = ‖u n‖ ^ 2 * ‖X n i ω‖ ^ 2 := mul_pow _ _ 2
          _ ≤ ((ν n) ^ 2)⁻¹ * ‖X n i ω‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hu_norm_sq n) (sq_nonneg _)
      have hsub : {ω : Ω n | ε ≤ (U n i ω) ^ 2} ⊆
          {ω : Ω n | ε * (ν n) ^ 2 ≤ ‖X n i ω‖ ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have h1 := hω.trans (hcs ω)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (ν n))
        rwa [mul_comm (((ν n) ^ 2)⁻¹), mul_assoc,
          inv_mul_cancel₀ (sq_pos_of_pos (hν_pos n)).ne', mul_one] at h2
      have hsetU : MeasurableSet {ω : Ω n | ε ≤ (U n i ω) ^ 2} :=
        measurableSet_le measurable_const ((hU_meas n i).pow_const 2)
      have hnorm_sq_int : Integrable (fun ω => ‖X n i ω‖ ^ 2) (P n) :=
        (hL2 n i).norm.integrable_sq
      calc (∫ ω in {ω | ε ≤ (U n i ω) ^ 2}, (U n i ω) ^ 2 ∂(P n))
          ≤ ∫ ω in {ω | ε ≤ (U n i ω) ^ 2}, ((ν n) ^ 2)⁻¹ * ‖X n i ω‖ ^ 2 ∂(P n) :=
            setIntegral_mono_on (hU_L2 n i).integrable_sq.integrableOn
              (hnorm_sq_int.const_mul _).integrableOn hsetU fun ω _ => hcs ω
        _ = ((ν n) ^ 2)⁻¹ * ∫ ω in {ω | ε ≤ (U n i ω) ^ 2}, ‖X n i ω‖ ^ 2 ∂(P n) :=
            integral_const_mul _ _
        _ ≤ ((ν n) ^ 2)⁻¹ * ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖X n i ω‖ ^ 2},
              ‖X n i ω‖ ^ 2 ∂(P n) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hnorm_sq_int.integrableOn
                (ae_of_all _ fun _ => sq_nonneg _)
                (Eventually.of_forall hsub))
              (inv_nonneg.mpr (sq_nonneg _))
    have hZ0 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hclt_u := theorem_9_1 hU_meas hU_indep hU_L2 hU_mean
      (fun n => by rw [hU_var_sum n]; exact zero_lt_one) hU_lin hZ0
    have hscaled := hclt_u.continuous_comp (g := fun z : ℝ => ‖lam‖ * z)
      (continuous_const.mul continuous_id)
    have hproj_eq : ∀ n ω, ((fun z : ℝ => ‖lam‖ * z) ∘
        fun ω' => (Real.sqrt (∑ j : Fin (r n), Var[U n j; P n]))⁻¹ *
          ∑ i : Fin (r n), U n i ω') ω = ⟪lam, S_vec n ω⟫ := by
      intro n ω
      dsimp only [Function.comp_apply, U, S_vec]
      rw [hU_var_sum n, Real.sqrt_one, inv_one, one_mul, ← inner_sum]
      set s := ∑ i : Fin (r n), X n i ω
      have hdot : ⟪u n, s⟫ = ⟪lam0, WithLp.toLp 2 ((B n)⁻¹ *ᵥ s.ofLp)⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        change (∑ j : Fin k, s.ofLp j * (((B n)⁻¹)ᵀ *ᵥ lam0.ofLp) j) =
          ∑ j : Fin k, ((B n)⁻¹ *ᵥ s.ofLp) j * lam0.ofLp j
        have h1 : (∑ j : Fin k, s.ofLp j * (((B n)⁻¹)ᵀ *ᵥ lam0.ofLp) j) =
            (((B n)⁻¹)ᵀ *ᵥ lam0.ofLp) ⬝ᵥ s.ofLp := by
          simp [dotProduct, mul_comm]
        have h2 : (∑ j : Fin k, ((B n)⁻¹ *ᵥ s.ofLp) j * lam0.ofLp j) =
            lam0.ofLp ⬝ᵥ ((B n)⁻¹ *ᵥ s.ofLp) := by
          simp [dotProduct, mul_comm]
        rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hdot]
      dsimp [lam0]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
    have hlim_eq : (gaussianReal 0 1).map ((fun z : ℝ => ‖lam‖ * z) ∘ id) =
        gaussianReal 0 ⟨‖lam‖ ^ 2, sq_nonneg _⟩ := by
      have hg := gaussianReal_map_const_mul (μ := 0) (v := 1) ‖lam‖
      have hv_eq : NNReal.mk (‖lam‖ ^ 2) (sq_nonneg _) * 1 = ⟨‖lam‖ ^ 2, sq_nonneg _⟩ := by
        ext
        change ‖lam‖ ^ 2 * 1 = ‖lam‖ ^ 2
        exact mul_one _
      rw [mul_zero, hv_eq] at hg
      exact hg
    have hw := (tendstoInDistribution_iff_weakConverges
      (fun n => hscaled.forall_aemeasurable n) hscaled.aemeasurable_limit).mp hscaled
    rw [hlim_eq] at hw
    have hmap_congr : (fun n => (P n).map ((fun z : ℝ => ‖lam‖ * z) ∘
        fun ω' => (Real.sqrt (∑ j : Fin (r n), Var[U n j; P n]))⁻¹ *
          ∑ i : Fin (r n), U n i ω')) = fun n => (P n).map (fun ω => ⟪lam, S_vec n ω⟫) := by
      ext n t ht
      congr 1
      exact Measure.map_congr (ae_of_all _ (hproj_eq n))
    rwa [hmap_congr] at hw

/-- PSE Theorem 9.3.
Multivariate Lindeberg Central Limit Theorem (using the symmetric positive semidefinite square root
`CFC.sqrt Σ̄_n`): for row-wise mutually independent, mean-zero, square-integrable random vectors
`X n : Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)` satisfying `∀ v, ν_n² ‖v‖² ≤ vᵀ Σ̄_n v`
(`ν_n > 0`) and `(9.6)`, `(CFC.sqrt Σ̄_n)⁻¹ *ᵥ ∑_{i < r_n} X_{n,i} →_d N(0, I_k)`. -/
theorem theorem_9_3
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {r : ℕ → ℕ}
    {X : ∀ n, Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {ν : ℕ → ℝ}
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hν_pos : ∀ n, 0 < ν n)
    (hν_eig : ∀ n (v : EuclideanSpace ℝ (Fin k)),
      (ν n) ^ 2 * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (X n j) (P n)) *ᵥ v.ofLp)
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖X n i ω‖ ^ 2},
          ‖X n i ω‖ ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P') :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2
        ((CFC.sqrt (∑ j : Fin (r n), covMatrix (X n j) (P n)))⁻¹ *ᵥ
          (∑ i : Fin (r n), X n i ω).ofLp))
      atTop Z P P' := by
  refine theorem_9_3_factor hmeas hindep hL2 hmean hν_pos hν_eig (fun n => ?_) hlin hZ
  set A := ∑ j : Fin (r n), covMatrix (X n j) (P n)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ => (covMatrix_posSemidef (hL2 n j)).nonneg
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hsqrt_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    have hherm := hsqrt_psd.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hherm
  rw [hsqrt_symm, ← sq, CFC.sq_sqrt A]

/-- PSE Theorem 9.4.
Multivariate Central Limit Theorem under uniform `(2 + δ)`-moment bounds (allowing singular
positive semidefinite `Σ`): if `X n : Fin n → Ω n → EuclideanSpace ℝ (Fin k)` are row-wise
mutually independent with mean `0`, `sup_{n,i} E‖X_{n,i}‖^{2+δ} ≤ B` (`δ > 0`), and
`n⁻¹ ∑_{i < n} covMatrix (X n i) (P n) → Σ` (`Σ.PosSemidef`), then
`√n • X̄_n →_d multivariateGaussian 0 Σ`. -/
theorem theorem_9_4
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ∀ n : ℕ, Fin n → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {δ B : ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hδ : 0 < δ) (hS : S.PosSemidef)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => ‖X n i ω‖ ^ (2 + δ)) (P n))
    (hB : ∀ n (i : Fin n), (∫ ω, ‖X n i ω‖ ^ (2 + δ) ∂(P n)) ≤ B)
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hcov_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i : Fin n, covMatrix (X n i) (P n))
      atTop (𝓝 S))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω))
      atTop Z P P' := by
  let W_vec : ∀ n : ℕ, Ω n → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω)
  have hW_meas : ∀ n, Measurable (W_vec n) := by
    intro n
    have hsum_m : Measurable (fun ω : Ω n => ∑ i : Fin n, X n i ω) :=
      Finset.measurable_sum _ fun i _ => hmeas n i
    have h1 : Measurable (fun ω : Ω n => (n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω) :=
      (continuous_const_smul ((n : ℝ)⁻¹)).measurable.comp hsum_m
    exact (continuous_const_smul (Real.sqrt (n : ℝ))).measurable.comp h1
  have hX_L2 : ∀ n i, MemLp (X n i) 2 (P n) := by
    intro n i
    have hnorm_int : Integrable (fun ω => |‖X n i ω‖| ^ (2 + δ)) (P n) := by
      refine (hint n i).congr (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [abs_norm]
    have hnorm_L2 := memLp_two_of_integrable_abs_rpow (by linarith)
      (hmeas n i).norm.aemeasurable hnorm_int
    exact (memLp_norm_iff (hmeas n i).aestronglyMeasurable).mp hnorm_L2
  rw [tendstoInDistribution_iff_weakConverges (fun n => (hW_meas n).aemeasurable) hZ.aemeasurable,
    hZ.map_eq]
  have : ∀ n, IsProbabilityMeasure ((P n).map (W_vec n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW_meas n).aemeasurable
  refine AsymptoticStatistics.ForMathlib.cramerWold_weakConverges_euclidean fun lam => ?_
  have hproj_meas : Measurable (fun v : EuclideanSpace ℝ (Fin k) => ⟪lam, v⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hmap_n : ∀ n, ((P n).map (W_vec n)).map (fun v => ⟪lam, v⟫) =
      (P n).map (fun ω => ⟪lam, W_vec n ω⟫) :=
    fun n => Measure.map_map hproj_meas (hW_meas n)
  set σ_lam : ℝ := lam.ofLp ⬝ᵥ S *ᵥ lam.ofLp
  have hσ_lam_nn : 0 ≤ σ_lam := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hS
    exact hS.2 lam.ofLp
  have hmap_lim : (multivariateGaussian 0 S).map (fun v => ⟪lam, v⟫) =
      gaussianReal 0 σ_lam.toNNReal :=
    ProbabilityTheory.multivariateGaussian_map_inner_eq_gaussianReal lam hS
  simp_rw [hmap_n, hmap_lim]
  let U : ∀ n : ℕ, Fin n → Ω n → ℝ := fun n i ω => ⟪lam, X n i ω⟫
  have hU_meas : ∀ n i, Measurable (U n i) :=
    fun n i => hproj_meas.comp (hmeas n i)
  have hU_indep : ∀ n, iIndepFun (U n) (P n) :=
    fun n => (hindep n).comp (fun _ v => ⟪lam, v⟫) (fun _ => hproj_meas)
  have hU_int : ∀ n i, Integrable (fun ω => |U n i ω| ^ (2 + δ)) (P n) := by
    intro n i
    have hdom := (hint n i).const_mul (‖lam‖ ^ (2 + δ))
    have hcont : Continuous (fun u : ℝ => |u| ^ (2 + δ)) :=
      continuous_abs.rpow_const fun _ => Or.inr (by linarith)
    refine hdom.mono' (hcont.comp_aestronglyMeasurable (hU_meas n i).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc |U n i ω| ^ (2 + δ) ≤ (‖lam‖ * ‖X n i ω‖) ^ (2 + δ) :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) (by linarith)
      _ = ‖lam‖ ^ (2 + δ) * ‖X n i ω‖ ^ (2 + δ) :=
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  set B_lam : ℝ := ‖lam‖ ^ (2 + δ) * max B 0
  have hU_B : ∀ n (i : Fin n), (∫ ω, |U n i ω| ^ (2 + δ) ∂(P n)) ≤ B_lam := by
    intro n i
    have hle : (∫ ω, |U n i ω| ^ (2 + δ) ∂(P n)) ≤
        ∫ ω, ‖lam‖ ^ (2 + δ) * ‖X n i ω‖ ^ (2 + δ) ∂(P n) := by
      refine integral_mono (hU_int n i) ((hint n i).const_mul _) fun ω => ?_
      calc |U n i ω| ^ (2 + δ) ≤ (‖lam‖ * ‖X n i ω‖) ^ (2 + δ) :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) (by linarith)
        _ = ‖lam‖ ^ (2 + δ) * ‖X n i ω‖ ^ (2 + δ) :=
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left ((hB n i).trans (le_max_left B 0)) (by positivity))
  have hU_mean : ∀ n i, (∫ ω, U n i ω ∂(P n)) = 0 := by
    intro n i
    have hInt_X : Integrable (X n i) (P n) := (hX_L2 n i).integrable one_le_two
    have hlin_l : (fun ω => ⟪lam, X n i ω⟫) = fun ω => (innerSL ℝ lam) (X n i ω) := rfl
    dsimp [U]
    rw [hlin_l, ContinuousLinearMap.integral_comp_comm _ hInt_X, hmean n i, map_zero]
  have hU_var_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, Var[U n i; P n])
      atTop (𝓝 (σ_lam.toNNReal : ℝ)) := by
    rw [Real.coe_toNNReal σ_lam hσ_lam_nn]
    have hquad_cont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => lam.ofLp ⬝ᵥ M *ᵥ lam.ofLp) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    have hlim := (hquad_cont.tendsto S).comp hcov_lim
    refine hlim.congr fun n => ?_
    dsimp only [Function.comp_apply, U]
    simp_rw [variance_inner_eq_dotProduct_covMatrix (hX_L2 n _)]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hnn_eq : (⟨(σ_lam.toNNReal : ℝ), NNReal.coe_nonneg _⟩ : ℝ≥0) = σ_lam.toNNReal :=
    NNReal.eq rfl
  have hZ_lam : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨(σ_lam.toNNReal : ℝ), NNReal.coe_nonneg _⟩)
      (gaussianReal 0 σ_lam.toNNReal) :=
    ⟨measurable_id.aemeasurable, by rw [Measure.map_id, hnn_eq]⟩
  have hclt_lam := theorem_9_2 hδ (NNReal.coe_nonneg σ_lam.toNNReal)
    hU_meas hU_indep hU_int hU_B hU_var_lim hZ_lam
  have hw := (tendstoInDistribution_iff_weakConverges
    hclt_lam.forall_aemeasurable hclt_lam.aemeasurable_limit).mp hclt_lam
  rw [Measure.map_id] at hw
  have hcongr : (fun n => (P n).map (fun ω => Real.sqrt (n : ℝ) *
      (((n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω) -
        ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω') ∂(P n)))) =
      fun n => (P n).map (fun ω => ⟪lam, W_vec n ω⟫) := by
    ext n s hs
    congr 1
    refine Measure.map_congr (ae_of_all _ fun ω => ?_)
    dsimp only
    have hm0 : (∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω') ∂(P n)) = 0 := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ =>
        (memLp_two_of_integrable_abs_rpow (by linarith) (hU_meas n i).aemeasurable
          (hU_int n i)).integrable one_le_two]
      simp [hU_mean]
    rw [hm0, sub_zero]
    dsimp [W_vec, U]
    rw [real_inner_smul_right, real_inner_smul_right, inner_sum]
  rwa [hcongr] at hw

/-- PSE Theorem 9.4.
Version without the separate `Σ.PosSemidef` hypothesis: the limit `Σ`
of the average covariance matrices `n⁻¹ ∑_{i < n} covMatrix (X n i) (P n)` is automatically positive
semidefinite, because each average is positive semidefinite and the positive semidefinite cone is
closed. Hence `Σ.PosSemidef` and `√n • X̄_n →_d multivariateGaussian 0 Σ`. -/
theorem theorem_9_4_of_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ∀ n : ℕ, Fin n → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {δ B : ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hδ : 0 < δ)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => ‖X n i ω‖ ^ (2 + δ)) (P n))
    (hB : ∀ n (i : Fin n), (∫ ω, ‖X n i ω‖ ^ (2 + δ) ∂(P n)) ≤ B)
    (hmean : ∀ n i, (∫ ω, X n i ω ∂(P n)) = 0)
    (hcov_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i : Fin n, covMatrix (X n i) (P n))
      atTop (𝓝 S))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    S.PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω))
        atTop Z P P' := by
  have hX_L2 : ∀ n i, MemLp (X n i) 2 (P n) := by
    intro n i
    have hsq : Integrable (fun ω => ‖X n i ω‖ ^ 2) (P n) := by
      refine ((integrable_const (1 : ℝ)).add (hint n i)).mono'
        ((hmeas n i).norm.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ ‖X n i ω‖ ^ (2 + δ) := Real.rpow_nonneg (norm_nonneg _) _
      by_cases h1 : ‖X n i ω‖ ≤ 1
      · have h2 : ‖X n i ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
        simp only [Pi.add_apply]
        linarith
      · have hgt : 1 ≤ ‖X n i ω‖ := (not_le.mp h1).le
        have hp : ‖X n i ω‖ ^ (2 : ℝ) ≤ ‖X n i ω‖ ^ (2 + δ) :=
          Real.rpow_le_rpow_of_exponent_le hgt (by linarith)
        rw [Real.rpow_two] at hp
        simp only [Pi.add_apply]
        linarith
    exact (memLp_two_iff_integrable_sq_norm (hmeas n i).aestronglyMeasurable).mpr hsq
  have hS : S.PosSemidef := by
    have hpsd : ∀ n : ℕ,
        ((n : ℝ)⁻¹ • ∑ i : Fin n, covMatrix (X n i) (P n)).PosSemidef := by
      intro n
      have hsum : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ ∑ i : Fin n, covMatrix (X n i) (P n) :=
        Finset.sum_nonneg fun i _ => (covMatrix_posSemidef (hX_L2 n i)).nonneg
      exact hsum.posSemidef.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
    exact Matrix.posSemidef_is_closed.mem_of_tendsto hcov_lim (Eventually.of_forall hpsd)
  exact ⟨hS, theorem_9_4 hδ hS hmeas hindep hint hB hmean hcov_lim hZ⟩

/-- PSE Theorem 9.4.
General-means version: without `E[X_{n,i}] = 0`, if
`X n : Fin n → Ω n → ℝ^k` are row-wise mutually independent with `sup_{n,i} E‖X_{n,i}‖^{2+δ} ≤ B`
(`δ > 0`) and `n⁻¹ ∑_{i < n} covMatrix (X n i) (P n) → Σ` (`Σ.PosSemidef`), then
`√n • (X̄_n - E[X̄_n]) →_d multivariateGaussian 0 Σ`. -/
theorem theorem_9_4_centered
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ∀ n : ℕ, Fin n → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {δ B : ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hδ : 0 < δ) (hS : S.PosSemidef)
    (hmeas : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hint : ∀ n i, Integrable (fun ω => ‖X n i ω‖ ^ (2 + δ)) (P n))
    (hB : ∀ n (i : Fin n), (∫ ω, ‖X n i ω‖ ^ (2 + δ) ∂(P n)) ≤ B)
    (hcov_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i : Fin n, covMatrix (X n i) (P n))
      atTop (𝓝 S))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω -
        ∫ ω', (n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω' ∂(P n)))
      atTop Z P P' := by
  have hp1 : (1 : ℝ) ≤ 2 + δ := by linarith
  have hX_int : ∀ n i, Integrable (X n i) (P n) := by
    intro n i
    refine ((integrable_const (1 : ℝ)).add (hint n i)).mono' (hmeas n i).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply]
    by_cases h1 : ‖X n i ω‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg (X n i ω)) (2 + δ)]
    · have hgt : 1 ≤ ‖X n i ω‖ := (not_le.mp h1).le
      have h2 := Real.rpow_le_rpow_of_exponent_le hgt hp1
      rw [Real.rpow_one] at h2
      linarith
  let c : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin k) := fun n i => ∫ ω, X n i ω ∂(P n)
  let U : ∀ n : ℕ, Fin n → Ω n → EuclideanSpace ℝ (Fin k) := fun n i ω => X n i ω - c n i
  have hU_meas : ∀ n i, Measurable (U n i) := fun n i => (hmeas n i).sub_const _
  have hU_indep : ∀ n, iIndepFun (U n) (P n) :=
    fun n => (hindep n).comp (fun i v => v - c n i) (fun i => measurable_id.sub_const _)
  have hc_le : ∀ n i, ‖c n i‖ ≤ 1 + max B 0 := by
    intro n i
    have hdom : Integrable (fun ω => 1 + ‖X n i ω‖ ^ (2 + δ)) (P n) :=
      (integrable_const _).add (hint n i)
    calc ‖c n i‖ ≤ ∫ ω, ‖X n i ω‖ ∂(P n) := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (1 + ‖X n i ω‖ ^ (2 + δ)) ∂(P n) := by
          refine integral_mono (hX_int n i).norm hdom fun ω => ?_
          by_cases h1 : ‖X n i ω‖ ≤ 1
          · linarith [Real.rpow_nonneg (norm_nonneg (X n i ω)) (2 + δ)]
          · have hgt : 1 ≤ ‖X n i ω‖ := (not_le.mp h1).le
            have h2 := Real.rpow_le_rpow_of_exponent_le hgt hp1
            rw [Real.rpow_one] at h2
            linarith
      _ = 1 + ∫ ω, ‖X n i ω‖ ^ (2 + δ) ∂(P n) := by
          rw [integral_add (integrable_const _) (hint n i), integral_const, probReal_univ,
            one_smul]
      _ ≤ 1 + max B 0 := by linarith [hB n i, le_max_left B 0]
  have hpt : ∀ x y : EuclideanSpace ℝ (Fin k),
      ‖x - y‖ ^ (2 + δ) ≤ (2 : ℝ) ^ (2 + δ) * (‖x‖ ^ (2 + δ) + ‖y‖ ^ (2 + δ)) := by
    intro x y
    set m : ℝ := max ‖x‖ ‖y‖
    have hm_nn : 0 ≤ m := le_trans (norm_nonneg x) (le_max_left _ _)
    have hsub : ‖x - y‖ ≤ 2 * m := by
      have h1 := norm_sub_le x y
      have h2 : ‖x‖ ≤ m := le_max_left _ _
      have h3 : ‖y‖ ≤ m := le_max_right _ _
      linarith
    have hr : ‖x - y‖ ^ (2 + δ) ≤ (2 * m) ^ (2 + δ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsub (by linarith)
    rw [Real.mul_rpow zero_le_two hm_nn] at hr
    have hm : m ^ (2 + δ) ≤ ‖x‖ ^ (2 + δ) + ‖y‖ ^ (2 + δ) := by
      rcases max_cases ‖x‖ ‖y‖ with ⟨heq, _⟩ | ⟨heq, _⟩
      · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (norm_nonneg y) (2 + δ)]
      · dsimp [m]; rw [heq]; linarith [Real.rpow_nonneg (norm_nonneg x) (2 + δ)]
    exact hr.trans (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg zero_le_two _))
  have hdomU : ∀ n i, Integrable
      (fun ω => (2 : ℝ) ^ (2 + δ) * (‖X n i ω‖ ^ (2 + δ) + ‖c n i‖ ^ (2 + δ))) (P n) :=
    fun n i => ((hint n i).add (integrable_const _)).const_mul _
  have hU_int : ∀ n i, Integrable (fun ω => ‖U n i ω‖ ^ (2 + δ)) (P n) := by
    intro n i
    refine (hdomU n i).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (continuous_norm.rpow_const fun _ => Or.inr (by linarith)).comp_aestronglyMeasurable
        (hU_meas n i).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpt _ _
  have hU_B : ∀ n (i : Fin n), (∫ ω, ‖U n i ω‖ ^ (2 + δ) ∂(P n)) ≤
      (2 : ℝ) ^ (2 + δ) * (max B 0 + (1 + max B 0) ^ (2 + δ)) := by
    intro n i
    calc (∫ ω, ‖U n i ω‖ ^ (2 + δ) ∂(P n))
        ≤ ∫ ω, (2 : ℝ) ^ (2 + δ) * (‖X n i ω‖ ^ (2 + δ) + ‖c n i‖ ^ (2 + δ)) ∂(P n) :=
          integral_mono (hU_int n i) (hdomU n i) fun ω => hpt _ _
      _ = (2 : ℝ) ^ (2 + δ) * ((∫ ω, ‖X n i ω‖ ^ (2 + δ) ∂(P n)) + ‖c n i‖ ^ (2 + δ)) := by
          rw [integral_const_mul, integral_add (hint n i) (integrable_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ ≤ (2 : ℝ) ^ (2 + δ) * (max B 0 + (1 + max B 0) ^ (2 + δ)) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add ((hB n i).trans (le_max_left _ _)) ?_) (Real.rpow_nonneg zero_le_two _)
          exact Real.rpow_le_rpow (norm_nonneg _) (hc_le n i) (by linarith)
  have hU_mean : ∀ n i, (∫ ω, U n i ω ∂(P n)) = 0 := by
    intro n i
    change (∫ ω, (X n i ω - c n i) ∂(P n)) = 0
    rw [integral_sub (hX_int n i) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have hU_cov : ∀ n i, covMatrix (U n i) (P n) = covMatrix (X n i) (P n) := by
    intro n i
    ext a b
    have hXa : Integrable (fun ω => X n i ω a) (P n) := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hX_int n i)
    have hXb : Integrable (fun ω => X n i ω b) (P n) := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) b).integrable_comp (hX_int n i)
    simp only [covMatrix, Matrix.of_apply, U, PiLp.sub_apply]
    rw [covariance_sub_const_left hXa, covariance_sub_const_right hXb]
  have hcovU : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i : Fin n, covMatrix (U n i) (P n))
      atTop (𝓝 S) := by
    simp_rw [hU_cov]
    exact hcov_lim
  have hmain := theorem_9_4 hδ hS hU_meas hU_indep hU_int hU_B hU_mean hcovU hZ
  have hfun : (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω -
        ∫ ω', (n : ℝ)⁻¹ • ∑ i : Fin n, X n i ω' ∂(P n))) =
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, U n i ω)) := by
    funext n ω
    congr 1
    rw [integral_smul, integral_finsetSum _ fun i _ => hX_int n i]
    simp only [U, c, Finset.sum_sub_distrib, smul_sub]
  rw [hfun]
  exact hmain

/-! ### Section 9.4: Uniform Central Limit Theorem -/

/-- PSE Theorem 9.5.
Moment- and variance-bounded distribution class
`𝓕(r, B, δ) = {F : ProbabilityMeasure ℝ | Integrable |x|^r F ∧ ∫ |x|^r ∂F ≤ B ∧ δ ≤ Var_F[X]}`. -/
def momentVarClass (r B δ : ℝ) : Set (ProbabilityMeasure ℝ) :=
  {F : ProbabilityMeasure ℝ |
    Integrable (fun x : ℝ => |x| ^ r) (F : Measure ℝ) ∧
    (∫ x : ℝ, |x| ^ r ∂(F : Measure ℝ)) ≤ B ∧
    δ ≤ Var[id; (F : Measure ℝ)]}

/-- PSE Theorem 9.5.
Nonemptiness of `momentVarClass r B δ` whenever `r > 2`, `δ > 0`, and `δ ^ (r / 2) ≤ B`, witnessed
by the symmetric two-point distribution `(1/2) δ_{√δ} + (1/2) δ_{-√δ}`. -/
theorem momentVarClass_nonempty {r B δ : ℝ} (_hr : 2 < r) (hδ : 0 < δ)
    (hB : δ ^ (r / 2) ≤ B) :
    (momentVarClass r B δ).Nonempty := by
  set a : ℝ := Real.sqrt δ
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hδ
  let μ : Measure ℝ :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac a +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-a)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let F : ProbabilityMeasure ℝ := ⟨μ, hprob⟩
  have hint_μ : ∀ g : ℝ → ℝ, Integrable g μ ∧ (∫ x, g x ∂μ) = (g a + g (-a)) / 2 := by
    intro g
    have hi1 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-a)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨hi1.add_measure hi2, ?_⟩
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac _ a, integral_dirac _ (-a)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  obtain ⟨hInt_r, hVal_r⟩ := hint_μ (fun x => |x| ^ r)
  have hMom_r : (∫ x : ℝ, |x| ^ r ∂μ) ≤ B := by
    rw [hVal_r, abs_neg, abs_of_pos ha_pos]
    have har : (a ^ r + a ^ r) / 2 = δ ^ (r / 2) := by
      have : (a ^ r + a ^ r) / 2 = a ^ r := by ring
      rw [this]
      dsimp [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
      congr 1; ring
    rw [har]; exact hB
  obtain ⟨_, hVal_mean⟩ := hint_μ id
  have hMean0 : (∫ x : ℝ, x ∂μ) = 0 := by
    dsimp [id] at hVal_mean; rw [hVal_mean]; ring
  obtain ⟨hInt_sq, hVal_sq⟩ := hint_μ (fun x => x ^ 2)
  have hL2 : MemLp id 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hInt_sq
  have hVar : δ ≤ Var[id; μ] := by
    rw [variance_eq_integral hL2.aemeasurable]
    change δ ≤ ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ
    rw [hMean0]
    simp only [sub_zero]
    rw [hVal_sq, neg_sq]
    have : (a ^ 2 + a ^ 2) / 2 = δ := by
      have h1 : (a ^ 2 + a ^ 2) / 2 = a ^ 2 := by ring
      rw [h1, Real.sq_sqrt hδ.le]
    linarith
  exact ⟨F, hInt_r, hMom_r, hVar⟩

/-- PSE Theorem 9.5.
Uniform Central Limit Theorem over `momentVarClass r B δ`: for fixed `r > 2`, `B : ℝ`, and `δ > 0`,
and every `x : ℝ`,
`⨆ F : momentVarClass r B δ, |P_F(√n(X̄_n - μ_F)/σ_F ≤ x) - Φ(x)| → 0` as `n → ∞`. -/
theorem theorem_9_5 {r B δ : ℝ} (hr : 2 < r) (hδ : 0 < δ) (x : ℝ) :
    let 𝓕 := momentVarClass r B δ
    Tendsto (fun n : ℕ =>
      ⨆ F : 𝓕,
        |(Measure.pi fun _ : Fin n => (F.1 : Measure ℝ)).real
          {ω : Fin n → ℝ |
            Real.sqrt (n : ℝ) *
              (((n : ℝ)⁻¹ * ∑ i : Fin n, ω i) - ∫ y : ℝ, y ∂(F.1 : Measure ℝ)) /
              Real.sqrt (Var[id; (F.1 : Measure ℝ)]) ≤ x} -
          cdf (gaussianReal 0 1) x|)
      atTop (𝓝 0) := by
  dsimp only
  set 𝓕 := momentVarClass r B δ
  by_cases hne : Nonempty 𝓕
  · let g : ℕ → 𝓕 → ℝ := fun n F =>
      |(Measure.pi fun _ : Fin n => (F.1 : Measure ℝ)).real
        {ω : Fin n → ℝ |
          Real.sqrt (n : ℝ) *
            (((n : ℝ)⁻¹ * ∑ i : Fin n, ω i) - ∫ y : ℝ, y ∂(F.1 : Measure ℝ)) /
            Real.sqrt (Var[id; (F.1 : Measure ℝ)]) ≤ x} -
        cdf (gaussianReal 0 1) x|
    have hbdd : ∀ n, BddAbove (range (g n)) := by
      intro n
      refine ⟨2, ?_⟩
      rintro _ ⟨F, rfl⟩
      dsimp [g]
      set ev : Set (Fin n → ℝ) :=
        {ω : Fin n → ℝ |
          Real.sqrt (n : ℝ) *
            (((n : ℝ)⁻¹ * ∑ i : Fin n, ω i) - ∫ y : ℝ, y ∂(F.1 : Measure ℝ)) /
            Real.sqrt (Var[id; (F.1 : Measure ℝ)]) ≤ x}
      have hp1 : 0 ≤ (Measure.pi fun _ : Fin n => (F.1 : Measure ℝ)).real ev := measureReal_nonneg
      have hp2 : (Measure.pi fun _ : Fin n => (F.1 : Measure ℝ)).real ev ≤ 1 := measureReal_le_one
      have hc1 : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ _
      have hc2 : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
      rw [abs_le]
      constructor <;> linarith
    have hex_seq : ∀ n : ℕ, ∃ F : 𝓕, (⨆ G : 𝓕, g n G) - ((n : ℝ) + 1)⁻¹ < g n F := by
      intro n
      have hlt : (⨆ G : 𝓕, g n G) - ((n : ℝ) + 1)⁻¹ < ⨆ G : 𝓕, g n G := by
        have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      exact exists_lt_of_lt_ciSup hlt
    choose F_seq hF_seq using hex_seq
    -- Apply `theorem_9_2` along `F_seq`
    let P_seq : ∀ n : ℕ, Measure (Fin n → ℝ) :=
      fun n => Measure.pi (fun _ : Fin n => ((F_seq n).1 : Measure ℝ))
    let μ_n : ℕ → ℝ := fun n => ∫ y : ℝ, y ∂((F_seq n).1 : Measure ℝ)
    let σ_n : ℕ → ℝ := fun n => Real.sqrt (Var[id; ((F_seq n).1 : Measure ℝ)])
    have hσ_ge : ∀ n, Real.sqrt δ ≤ σ_n n :=
      fun n => Real.sqrt_le_sqrt (F_seq n).2.2.2
    have hσ_pos : ∀ n, 0 < σ_n n :=
      fun n => lt_of_lt_of_le (Real.sqrt_pos.mpr hδ) (hσ_ge n)
    let U : ∀ n : ℕ, Fin n → (Fin n → ℝ) → ℝ :=
      fun n i ω => (ω i - μ_n n) / σ_n n
    have hU_meas : ∀ n i, Measurable (U n i) :=
      fun n i => ((measurable_pi_apply i).sub_const _).div_const _
    have hU_indep : ∀ n, iIndepFun (U n) (P_seq n) := by
      intro n
      have hid_indep : iIndepFun (fun i (ω : Fin n → ℝ) => ω i) (P_seq n) :=
        iIndepFun_pi fun _ => aemeasurable_id
      exact hid_indep.comp (fun _ u => (u - μ_n n) / σ_n n)
        (fun _ => (measurable_id.sub_const _).div_const _)
    have hδ_r : 0 < r - 2 := sub_pos.mpr hr
    have h2δ : 2 + (r - 2) = r := by ring
    have hF_cent : ∀ n, Integrable (fun y : ℝ => |y - μ_n n| ^ r) ((F_seq n).1 : Measure ℝ) ∧
        (∫ y : ℝ, |y - μ_n n| ^ r ∂((F_seq n).1 : Measure ℝ)) ≤
          (2 : ℝ) ^ (r + 1) * max B 0 := by
      intro n
      obtain ⟨hI, hle⟩ := centered_abs_rpow_bound (by linarith : 1 ≤ r)
        aemeasurable_id (F_seq n).2.1
      refine ⟨hI, hle.trans (mul_le_mul_of_nonneg_left
        ((F_seq n).2.2.1.trans (le_max_left B 0)) (Real.rpow_nonneg zero_le_two _))⟩
    have hU_int_B : ∀ n (i : Fin n),
        Integrable (fun ω => |U n i ω| ^ (2 + (r - 2))) (P_seq n) ∧
        (∫ ω, |U n i ω| ^ (2 + (r - 2)) ∂(P_seq n)) ≤
          (2 : ℝ) ^ (r + 1) * max B 0 / δ ^ (r / 2) := by
      intro n i
      rw [h2δ]
      have hemp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin n => ((F_seq n).1 : Measure ℝ)) i
      have hcont_g : Continuous (fun y : ℝ => |(y - μ_n n) / σ_n n| ^ r) :=
        (((continuous_id.sub continuous_const).div_const _).abs).rpow_const
          fun _ => Or.inr (by linarith)
      have hpoint : ∀ y : ℝ, |(y - μ_n n) / σ_n n| ^ r =
          ((σ_n n) ^ r)⁻¹ * |y - μ_n n| ^ r := by
        intro y
        rw [abs_div, abs_of_pos (hσ_pos n), div_eq_mul_inv,
          Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr (hσ_pos n).le),
          Real.inv_rpow (hσ_pos n).le, mul_comm]
      have hI_F : Integrable (fun y : ℝ => |(y - μ_n n) / σ_n n| ^ r) ((F_seq n).1 : Measure ℝ) := by
        refine ((hF_cent n).1.const_mul ((σ_n n) ^ r)⁻¹).congr (ae_of_all _ fun y => ?_)
        exact (hpoint y).symm
      have hI_P : Integrable (fun ω => |U n i ω| ^ r) (P_seq n) := by
        change Integrable ((fun y : ℝ => |(y - μ_n n) / σ_n n| ^ r) ∘ Function.eval i) (P_seq n)
        rw [← integrable_map_measure hcont_g.aestronglyMeasurable
          (measurable_pi_apply i).aemeasurable, hemp.map_eq]
        exact hI_F
      refine ⟨hI_P, ?_⟩
      have hval : (∫ ω, |U n i ω| ^ r ∂(P_seq n)) =
          ((σ_n n) ^ r)⁻¹ * ∫ y : ℝ, |y - μ_n n| ^ r ∂((F_seq n).1 : Measure ℝ) := by
        have hid_P : IdentDistrib (Function.eval i) id (P_seq n) ((F_seq n).1 : Measure ℝ) :=
          ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id,
            hemp.map_eq.trans Measure.map_id.symm⟩
        have hid_g := hid_P.comp hcont_g.measurable
        have heq_int : (∫ ω, |U n i ω| ^ r ∂(P_seq n)) =
            ∫ y : ℝ, |(y - μ_n n) / σ_n n| ^ r ∂((F_seq n).1 : Measure ℝ) :=
          hid_g.integral_eq
        rw [heq_int]
        simp_rw [hpoint]
        exact integral_const_mul _ _
      rw [hval]
      have hσ_r : δ ^ (r / 2) ≤ (σ_n n) ^ r := by
        have h1 : (Real.sqrt δ) ^ r ≤ (σ_n n) ^ r :=
          Real.rpow_le_rpow (Real.sqrt_nonneg δ) (hσ_ge n) (by linarith)
        have h2 : (Real.sqrt δ) ^ r = δ ^ (r / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]; congr 1; ring
        rwa [h2] at h1
      calc ((σ_n n) ^ r)⁻¹ * ∫ y : ℝ, |y - μ_n n| ^ r ∂((F_seq n).1 : Measure ℝ)
          ≤ ((σ_n n) ^ r)⁻¹ * ((2 : ℝ) ^ (r + 1) * max B 0) :=
            mul_le_mul_of_nonneg_left (hF_cent n).2
              (inv_nonneg.mpr (Real.rpow_nonneg (hσ_pos n).le r))
        _ = (2 : ℝ) ^ (r + 1) * max B 0 / (σ_n n) ^ r := by ring
        _ ≤ (2 : ℝ) ^ (r + 1) * max B 0 / δ ^ (r / 2) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (le_max_right B 0))
              (Real.rpow_pos_of_pos hδ _) hσ_r
    have hU_mean0 : ∀ n (i : Fin n), (∫ ω, U n i ω ∂(P_seq n)) = 0 := by
      intro n i
      have hemp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin n => ((F_seq n).1 : Measure ℝ)) i
      have hF_L2 := memLp_two_of_integrable_abs_rpow hr.le aemeasurable_id (F_seq n).2.1
      have hF_int : Integrable id ((F_seq n).1 : Measure ℝ) := hF_L2.integrable one_le_two
      have hid_P : IdentDistrib (Function.eval i) id (P_seq n) ((F_seq n).1 : Measure ℝ) :=
        ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, hemp.map_eq.trans Measure.map_id.symm⟩
      have hω_int : Integrable (fun ω : Fin n → ℝ => ω i) (P_seq n) := hid_P.symm.integrable_snd hF_int
      dsimp [U]
      rw [integral_div, integral_sub hω_int (integrable_const _), hid_P.integral_eq]
      dsimp [μ_n, id]
      simp
    have hU_var1 : ∀ n (i : Fin n), Var[U n i; P_seq n] = 1 := by
      intro n i
      have hemp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin n => ((F_seq n).1 : Measure ℝ)) i
      have hid_P : IdentDistrib (Function.eval i) id (P_seq n) ((F_seq n).1 : Measure ℝ) :=
        ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, hemp.map_eq.trans Measure.map_id.symm⟩
      have hfn : U n i = fun ω => (σ_n n)⁻¹ * (ω i + (-μ_n n)) := by
        ext ω; dsimp [U]; ring
      rw [hfn, variance_const_mul, variance_add_const (measurable_pi_apply i).aestronglyMeasurable,
        hid_P.variance_eq, inv_pow]
      have hsq : (σ_n n) ^ 2 = Var[id; ((F_seq n).1 : Measure ℝ)] :=
        Real.sq_sqrt (hδ.le.trans (F_seq n).2.2.2)
      rw [hsq, inv_mul_cancel₀ (lt_of_lt_of_le hδ (F_seq n).2.2.2).ne']
    have hvar_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, Var[U n i; P_seq n])
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      simp_rw [hU_var1 n]
      simp [hn_pos.ne']
    have hZ0 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨1, zero_le_one⟩) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hclt := theorem_9_2 hδ_r zero_le_one hU_meas hU_indep
      (fun n i => (hU_int_B n i).1) (fun n i => (hU_int_B n i).2) hvar_lim hZ0
    -- Portmanteau CDF convergence at `x`
    have : NullSingletonClass (gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    have hbdry : ((⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) :
        Measure ℝ) (frontier (Iic x)) = 0 := by
      change ((gaussianReal 0 1).map id) (frontier (Iic x)) = 0
      rw [Measure.map_id, frontier_Iic, measure_singleton]
    have hpm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto hbdry
    change Tendsto (fun n => ((P_seq n).map _) (Iic x)) atTop
      (𝓝 (((gaussianReal 0 1).map id) (Iic x))) at hpm
    rw [Measure.map_id] at hpm
    have hreal := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Iic x))).comp hpm
    rw [← measureReal_def, ← cdf_eq_real] at hreal
    have hg_seq_lim : Tendsto (fun n => g n (F_seq n)) atTop (𝓝 0) := by
      have hsub := (hreal.sub_const (cdf (gaussianReal 0 1) x)).abs
      rw [sub_self, abs_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      dsimp only [Function.comp_apply, g]
      congr 2
      rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) measurableSet_Iic,
        measureReal_def]
      congr 2
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      have hm0 : (∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω') ∂(P_seq n)) = 0 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ =>
          (memLp_two_of_integrable_abs_rpow hr.le (hU_meas n i).aemeasurable
            (by simpa [h2δ] using (hU_int_B n i).1)).integrable one_le_two]
        simp [hU_mean0]
      change Real.sqrt (n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω) -
        ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω') ∂(P_seq n)) ≤ x ↔ _
      rw [hm0, sub_zero]
      have heq_stat : Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, U n i ω) =
          Real.sqrt (n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, ω i) - μ_n n) / σ_n n := by
        dsimp [U]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne', (hσ_pos n).ne']
      rw [heq_stat]
    have hhigh : Tendsto (fun n => g n (F_seq n) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      simpa using hg_seq_lim.add hinv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh
      (fun n => by
        obtain ⟨F₀⟩ := hne
        exact le_trans (abs_nonneg _) (le_ciSup (hbdd n) F₀))
      fun n => by linarith [hF_seq n]
  · rw [not_nonempty_iff] at hne
    refine tendsto_const_nhds.congr fun n => ?_
    simp

/-- PSE Theorem 9.5.
Helper for `theorem_9_5_uniform_in_x`: the distribution function of an atomless
probability measure on `ℝ` is continuous. Right-continuity is built into `cdf`, and left-continuity
is the vanishing of the atom at each point. -/
theorem ch09_continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hmono : Monotone (cdf μ) := monotone_cdf μ
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
  have hright : Function.rightLim (cdf μ) t = cdf μ t :=
    (hmono.continuousWithinAt_Ioi_iff_rightLim_eq).1
      (((cdf μ).right_continuous t).mono Set.Ioi_subset_Ici_self)
  have hle : Function.leftLim (cdf μ) t ≤ cdf μ t := hmono.leftLim_le le_rfl
  have hge : cdf μ t ≤ Function.leftLim (cdf μ) t := by
    have h0 := (cdf μ).measure_singleton t
    rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
    exact h0
  rw [le_antisymm hle hge, hright]

/-- PSE Theorem 9.5.
Helper for `theorem_9_5_uniform_in_x`: grid arithmetic for Pólya's argument. If
`N > 0`, `2 / N ≤ η` and `t ≤ 1`, then either `t ≤ η` or some level `k / N` with `0 < k < N`
satisfies `k / N < t ≤ k / N + η`. -/
theorem ch09_grid_lower {N : ℕ} {η t : ℝ} (hN : 0 < N) (hNη : 2 / (N : ℝ) ≤ η)
    (ht1 : t ≤ 1) :
    t ≤ η ∨ ∃ k : ℕ, 0 < k ∧ k < N ∧ (k : ℝ) / N < t ∧ t - (k : ℝ) / N ≤ η := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfl1 : (N : ℝ) * t < (⌊(N : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases hj2 : ⌊(N : ℝ) * t⌋₊ ≤ 1
  · left
    have h2 : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ 1 := by exact_mod_cast hj2
    have h3 : t * N < 2 := by linarith
    have h4 : t < 2 / N := (lt_div_iff₀ hNpos).mpr h3
    linarith
  · right
    replace hj2 : 1 < ⌊(N : ℝ) * t⌋₊ := not_le.mp hj2
    have hNt1 : 1 ≤ (N : ℝ) * t := by
      by_contra hcon
      have := Nat.floor_eq_zero.mpr (not_le.mp hcon)
      omega
    have hfl0 : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (by linarith)
    have hjN : ⌊(N : ℝ) * t⌋₊ ≤ N := by
      have : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
    have hk : ((⌊(N : ℝ) * t⌋₊ - 1 : ℕ) : ℝ) = (⌊(N : ℝ) * t⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    refine ⟨⌊(N : ℝ) * t⌋₊ - 1, by omega, by omega, ?_, ?_⟩
    · rw [hk, div_lt_iff₀ hNpos]
      linarith
    · rw [hk]
      have key : (t - ((⌊(N : ℝ) * t⌋₊ : ℝ) - 1) / N) * N ≤ 2 := by
        rw [sub_mul, div_mul_cancel₀ _ hNpos.ne']
        linarith
      have : t - ((⌊(N : ℝ) * t⌋₊ : ℝ) - 1) / N ≤ 2 / N := (le_div_iff₀ hNpos).mpr key
      linarith

/-- PSE Theorem 9.5.
Helper for `theorem_9_5_uniform_in_x`: the upper half of the Pólya grid. If
`N > 0`, `2 / N ≤ η` and `0 ≤ t`, then either `1 - t ≤ η` or some level `k / N` with `0 < k < N`
satisfies `t < k / N ≤ t + η`. -/
theorem ch09_grid_upper {N : ℕ} {η t : ℝ} (hN : 0 < N) (hNη : 2 / (N : ℝ) ≤ η)
    (ht0 : 0 ≤ t) :
    1 - t ≤ η ∨ ∃ k : ℕ, 0 < k ∧ k < N ∧ t < (k : ℝ) / N ∧ (k : ℝ) / N - t ≤ η := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases ch09_grid_lower (t := 1 - t) hN hNη (by linarith) with h | ⟨k, hk0, hkN, hlt, hle⟩
  · exact Or.inl h
  · right
    have hc : ((N - k : ℕ) : ℝ) / N = 1 - (k : ℝ) / N := by
      rw [Nat.cast_sub hkN.le, sub_div, div_self hNpos.ne']
    refine ⟨N - k, by omega, by omega, ?_, ?_⟩
    · rw [hc]; linarith
    · rw [hc]; linarith

/-- PSE Theorem 9.5.
Helper for `theorem_9_5_uniform_in_x`: Pólya's argument with a uniformity index.
Let `G n i` be monotone functions with values in `[0, 1]` and `Φ` a continuous distribution
function. If `G n i x → Φ x` uniformly in `i` for each fixed `x`, then the convergence is uniform
in `(i, x)` jointly. -/
theorem ch09_polya {ι : Type*} {G : ℕ → ι → ℝ → ℝ} {Φ : ℝ → ℝ}
    (hG_mono : ∀ n i, Monotone (G n i))
    (hG0 : ∀ n i x, 0 ≤ G n i x) (hG1 : ∀ n i x, G n i x ≤ 1)
    (hΦ_mono : Monotone Φ) (hΦ_cont : Continuous Φ)
    (hΦ_bot : Tendsto Φ atBot (𝓝 0)) (hΦ_top : Tendsto Φ atTop (𝓝 1))
    (hpt : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |G n i x - Φ x| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i x, |G n i x - Φ x| ≤ ε := by
  intro ε hε
  set η : ℝ := ε / 2 with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hNη : 2 / (N : ℝ) ≤ η := by
    rw [div_le_iff₀ hNpos]
    have h4 := (div_lt_iff₀ hε).mp hN
    rw [hη_def]
    nlinarith
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x =>
    le_of_tendsto hΦ_bot ((eventually_le_atBot x).mono fun y hy => hΦ_mono hy)
  have hΦ1 : ∀ x, Φ x ≤ 1 := fun x =>
    ge_of_tendsto hΦ_top ((eventually_ge_atTop x).mono fun y hy => hΦ_mono hy)
  have hq : ∀ k : ℕ, ∃ y : ℝ, 0 < k → k < N → Φ y = (k : ℝ) / N := by
    intro k
    by_cases hk : 0 < k ∧ k < N
    · have hc0 : 0 < (k : ℝ) / N := div_pos (by exact_mod_cast hk.1) hNpos
      have hc1 : (k : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hk.2)
      obtain ⟨a, ha⟩ := (hΦ_bot.eventually (gt_mem_nhds hc0)).exists
      obtain ⟨b, hb⟩ := (hΦ_top.eventually (lt_mem_nhds hc1)).exists
      obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hΦ_cont ⟨a, ha.le⟩ ⟨b, hb.le⟩
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose q hq using hq
  have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N, ∀ i, |G n i (q k) - Φ (q k)| ≤ η :=
    (eventually_all_finset _).2 fun k _ => hpt (q k) η hη
  filter_upwards [hev] with n hn i x
  have hlow : Φ x - ε ≤ G n i x := by
    rcases ch09_grid_lower hN0 hNη (hΦ1 x) with h | ⟨k, hk0, hkN, hlt, hle⟩
    · linarith [hG0 n i x]
    · have hqk := hq k hk0 hkN
      have hqx : q k ≤ x := by
        by_contra hcon
        have := hΦ_mono (not_le.mp hcon).le
        linarith
      have h1 := hG_mono n i hqx
      have h2 := (abs_le.mp (hn k (Finset.mem_range.mpr hkN) i)).1
      linarith
  have hupp : G n i x ≤ Φ x + ε := by
    rcases ch09_grid_upper hN0 hNη (hΦ0 x) with h | ⟨k, hk0, hkN, hlt, hle⟩
    · linarith [hG1 n i x]
    · have hqk := hq k hk0 hkN
      have hxq : x ≤ q k := by
        by_contra hcon
        have := hΦ_mono (not_le.mp hcon).le
        linarith
      have h1 := hG_mono n i hxq
      have h2 := (abs_le.mp (hn k (Finset.mem_range.mpr hkN) i)).2
      linarith
  rw [abs_le]
  constructor <;> linarith

/-- PSE Theorem 9.5.
Joint uniformity in `x` (without a rate): for fixed `r > 2`, `B` and `δ > 0`,
`⨆ F ∈ 𝓕(r, B, δ), ⨆ x : ℝ, |P_F(√n(X̄_n - μ_F)/σ_F ≤ x) - Φ(x)| → 0`. It follows from the
pointwise-in-`x` statement `theorem_9_5` by Pólya's argument (monotone CDFs, continuous `Φ`). -/
theorem theorem_9_5_uniform_in_x {r B δ : ℝ} (hr : 2 < r) (hδ : 0 < δ) :
    let 𝓕 := momentVarClass r B δ
    Tendsto (fun n : ℕ =>
      ⨆ F : 𝓕, ⨆ x : ℝ,
        |(Measure.pi fun _ : Fin n => (F.1 : Measure ℝ)).real
          {ω : Fin n → ℝ |
            Real.sqrt (n : ℝ) *
              (((n : ℝ)⁻¹ * ∑ i : Fin n, ω i) - ∫ y : ℝ, y ∂(F.1 : Measure ℝ)) /
              Real.sqrt (Var[id; (F.1 : Measure ℝ)]) ≤ x} -
          cdf (gaussianReal 0 1) x|)
      atTop (𝓝 0) := by
  dsimp only
  set 𝓕 := momentVarClass r B δ
  let G : ℕ → 𝓕 → ℝ → ℝ := fun n F x =>
    (Measure.pi fun _ : Fin n => (F.1 : Measure ℝ)).real
      {ω : Fin n → ℝ |
        Real.sqrt (n : ℝ) *
          (((n : ℝ)⁻¹ * ∑ i : Fin n, ω i) - ∫ y : ℝ, y ∂(F.1 : Measure ℝ)) /
          Real.sqrt (Var[id; (F.1 : Measure ℝ)]) ≤ x}
  have hG_mono : ∀ n F, Monotone (G n F) := by
    intro n F x y hxy
    exact measureReal_mono fun ω hω => le_trans hω hxy
  have hG0 : ∀ n F x, 0 ≤ G n F x := fun _ _ _ => measureReal_nonneg
  have hG1 : ∀ n F x, G n F x ≤ 1 := fun _ _ _ => measureReal_le_one
  have : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hpt : ∀ x, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ F, |G n F x - cdf (gaussianReal 0 1) x| ≤ ε := by
    intro x ε hε
    have h := theorem_9_5 (B := B) hr hδ x
    dsimp only at h
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn F
    have hbdd : BddAbove (Set.range fun F : 𝓕 => |G n F x - cdf (gaussianReal 0 1) x|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨F, rfl⟩
      have h1 := hG0 n F x
      have h2 := hG1 n F x
      have h3 := cdf_nonneg (gaussianReal 0 1) x
      have h4 := cdf_le_one (gaussianReal 0 1) x
      rw [abs_le]
      constructor <;> linarith
    exact (le_ciSup hbdd F).trans hn.le
  have hunif := ch09_polya hG_mono hG0 hG1 (monotone_cdf _)
    (ch09_continuous_cdf_of_noAtoms _) (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) hpt
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha ?_, fun a ha => ?_⟩
  · exact Real.iSup_nonneg fun F => Real.iSup_nonneg fun x => abs_nonneg _
  · filter_upwards [hunif (a / 2) (by positivity)] with n hn
    refine lt_of_le_of_lt (Real.iSup_le (fun F => Real.iSup_le (fun x => hn F x)
      (by positivity)) (by positivity)) (by linarith)

/-- The multivariate Lindeberg CLT with a covariance lower bound on sufficiently large rows. -/
theorem theorem_9_3_eventually
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {r : ℕ → ℕ}
    {Y : ∀ n, Fin (r n) → Ω n → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {ν : ℕ → ℝ}
    (hmeas : ∀ n i, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n i, MemLp (Y n i) 2 (P n))
    (hmean : ∀ n i, (∫ ω, Y n i ω ∂(P n)) = 0)
    (hν : ∀ᶠ n in atTop, 0 < ν n ∧ ∀ v : EuclideanSpace ℝ (Fin k),
      (ν n) ^ 2 * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (∑ j : Fin (r n), covMatrix (Y n j) (P n)) *ᵥ v.ofLp)
    (hlin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        ∑ i : Fin (r n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖Y n i ω‖ ^ 2},
          ‖Y n i ω‖ ^ 2 ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P') :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2
        ((CFC.sqrt (∑ j : Fin (r n), covMatrix (Y n j) (P n)))⁻¹ *ᵥ
          (∑ i : Fin (r n), Y n i ω).ofLp))
      atTop Z P P' := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hν
  have hshift := theorem_9_3 (Ω := fun n => Ω (n + N)) (P := fun n => P (n + N))
    (r := fun n => r (n + N)) (X := fun n => Y (n + N)) (ν := fun n => ν (n + N))
    (fun n i => hmeas (n + N) i) (fun n => hindep (n + N)) (fun n i => hL2 (n + N) i)
    (fun n i => hmean (n + N) i) (fun n => (hN (n + N) (Nat.le_add_left N n)).1)
    (fun n v => (hN (n + N) (Nat.le_add_left N n)).2 v)
    (fun ε hε => (hlin ε hε).comp (tendsto_add_atTop_nat N)) hZ
  refine
    { forall_aemeasurable := fun n => ?_
      aemeasurable_limit := hshift.aemeasurable_limit
      tendsto := ?_ }
  · have hS : Measurable (fun ω => ∑ i : Fin (r n), Y n i ω) :=
      Finset.measurable_sum Finset.univ (fun i _ => hmeas n i)
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin k) =>
        WithLp.toLp 2 ((CFC.sqrt (∑ j : Fin (r n), covMatrix (Y n j) (P n)))⁻¹ *ᵥ v.ofLp)) := by
      fun_prop
    exact (hc.measurable.comp hS).aemeasurable
  · refine (tendsto_add_atTop_iff_nat N).mp ?_
    exact hshift.tendsto

end Hansen_PSE.Ch09
