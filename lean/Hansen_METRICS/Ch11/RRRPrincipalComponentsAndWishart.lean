import Hansen_METRICS.Ch11.SystemsAndSUR
import Hansen_PSE.Common.FisherF
import Hansen_PSE.Ch05.MultivariateNormal
import Hansen_PSE.Ch05.QuadraticFormsAndRatios
import Hansen_PSE.Ch06.SampleVarianceAndVector
import StatLean.StatisticalModels.FactorModels.FactorScores
import StatLean.StatisticalModels.FactorModels.Identifiability
import StatLean.HypothesisTesting.Randomization.MultivariateQuadratic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
ECON Chapter 11, Part 2: Reduced Rank Regression, Principal Components, Factor Models, Wishart & Hotelling `T²` (Sections 11.10-11.17).

Formalizes results from Bruce E. Hansen (2022), *Econometrics*, Chapter 11:
`theorem_11_7`, `theorem_11_8`, `result_11_12_covariance_matrix_variance_shares`,
`result_11_13_mean_variance_idealized_bartlett`, `result_11_13_bias_mse_idealized_regression`,
`result_11_13_rotational_non_identification_factor`, `theorem_11_9`,
`result_11_14_fixed_k_inconsistency_principal`, `Assumption11_1`,
`result_11_14_large_k_consistency_idealized`, `result_11_16_fixed_k_probability_limit`,
`result_11_16_sequential_consistency_factor_augmented`, `theorem_11_10`, `theorem_11_11` and
`theorem_11_12`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal NNReal Topology Kronecker MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch11

open Hansen_PSE.Common

/-! ### Algebraic & Orthonormal-Extension Helpers -/

private lemma mulVec_dotProduct_eq_transpose {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (x : k → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma rrr_euclidean_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih => simp [Finset.sum_insert hj, ih]

private lemma measurable_matrix_entry {ι κ : Type*} (a : ι) (b : κ) :
    Measurable (fun S : Matrix ι κ ℝ => S a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

private lemma continuous_matrix_entry {d₁ d₂ : ℕ} (a : Fin d₁) (b : Fin d₂) :
    Continuous (fun A : Matrix (Fin d₁) (Fin d₂) ℝ => A a b) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun A B => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖(A - B) a b‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
    have hnorm : ‖A - B‖ ^ 2 = ∑ r : Fin d₁, ∑ c : Fin d₂, ‖(A - B) r c‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp_rw [Real.rpow_two]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hnorm]
    have h1 := Finset.single_le_sum
      (f := fun r : Fin d₁ => ∑ c : Fin d₂, ‖(A - B) r c‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 := Finset.single_le_sum
      (f := fun c : Fin d₂ => ‖(A - B) a c‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    exact h2.trans h1
  rw [← Matrix.sub_apply, ← Real.sqrt_sq (norm_nonneg ((A - B) a b)),
    ← Real.sqrt_sq (norm_nonneg (A - B))]
  exact Real.sqrt_le_sqrt hsq

private lemma tendsto_matrix_of_entry {α : Type*} {l : Filter α} {d₁ d₂ : ℕ}
    {M : α → Matrix (Fin d₁) (Fin d₂) ℝ} {M₀ : Matrix (Fin d₁) (Fin d₂) ℝ}
    (h : ∀ (a : Fin d₁) (b : Fin d₂), Tendsto (fun x => M x a b) l (𝓝 (M₀ a b))) :
    Tendsto M l (𝓝 M₀) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  simp_rw [dist_eq_norm]
  have hsq0 : Tendsto (fun x => ∑ a : Fin d₁, ∑ b : Fin d₂, ‖(M x - M₀) a b‖ ^ 2) l (𝓝 0) := by
    have h1 : Tendsto (fun x => ∑ a : Fin d₁, ∑ b : Fin d₂, ‖M x a b - M₀ a b‖ ^ 2) l
        (𝓝 (∑ _a : Fin d₁, ∑ _b : Fin d₂, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun b _ => by
          have hab := tendsto_iff_dist_tendsto_zero.mp (h a b)
          simp_rw [dist_eq_norm] at hab
          simpa using hab.pow 2
    simpa using h1
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun x => ?_
  dsimp only [Function.comp_apply]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Real.rpow_two _).symm

private lemma quad_single_one {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (a : Fin r) :
    (Pi.single a (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single a 1) = M a a := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma mat_mul_diag_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (v : κ → ℝ) (i : ι) (j : κ) :
    (A * Matrix.diagonal v) i j = A i j * v j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma integral_add4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    (∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂P) =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + (∫ ω, f₄ ω ∂P) := by
  have h₁₂ : Integrable (fun ω => f₁ ω + f₂ ω) P := h₁.add h₂
  have h₁₂₃ : Integrable (fun ω => f₁ ω + f₂ ω + f₃ ω) P := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma rrr_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i : ι, Integrable (f i) P) :
    (∫ ω, ∑ i : ι, f i ω ∂P) = ∑ i : ι, ∫ ω, f i ω ∂P :=
  integral_finsetSum Finset.univ fun i _ => hf i

private lemma memLp2_integrable_mul_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₁ g₂ : Ω → ℝ} (h₁ : MemLp g₁ 2 P) (h₂ : MemLp g₂ 2 P) :
    Integrable (fun ω => g₁ ω * g₂ ω) P :=
  h₁.integrable_mul h₂

private lemma rrr_tendstoInMeasure_const_fn {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] (c : E) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hempty : {ω : Ω | ε ≤ ‖c - c‖} = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    change ¬ (ε ≤ ‖c - c‖)
    rw [sub_self, norm_zero]
    exact hε.not_ge
  rw [hempty, measure_empty]
  exact tendsto_const_nhds

private lemma rrr_tendstoInMeasure_add_const {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E]
    {X Y : ℕ → Ω → E} {a b : E}
    (hX : TendstoInMeasure P X atTop (fun _ => a))
    (hY : TendstoInMeasure P Y atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hzero : (0 : ℝ≥0∞) = 0 + 0 := (zero_add 0).symm
  have hsum : Tendsto (fun n => P {ω | ε / 2 ≤ ‖X n ω - a‖} + P {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    rw [hzero]
    exact (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ ‖(X n ω + Y n ω) - (a + b)‖ at hω
  rw [Set.mem_union]
  change ε / 2 ≤ ‖X n ω - a‖ ∨ ε / 2 ≤ ‖Y n ω - b‖
  by_contra hnot
  push Not at hnot
  have htri : ‖(X n ω + Y n ω) - (a + b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    rw [add_sub_add_comm]; exact norm_add_le _ _
  linarith [hnot.1, hnot.2]

private lemma rrr_tendstoInMeasure_sub_const {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E]
    {X Y : ℕ → Ω → E} {a b : E}
    (hX : TendstoInMeasure P X atTop (fun _ => a))
    (hY : TendstoInMeasure P Y atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop (fun _ => a - b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hzero : (0 : ℝ≥0∞) = 0 + 0 := (zero_add 0).symm
  have hsum : Tendsto (fun n => P {ω | ε / 2 ≤ ‖X n ω - a‖} + P {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    rw [hzero]
    exact (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ ‖(X n ω - Y n ω) - (a - b)‖ at hω
  rw [Set.mem_union]
  change ε / 2 ≤ ‖X n ω - a‖ ∨ ε / 2 ≤ ‖Y n ω - b‖
  by_contra hnot
  push Not at hnot
  have htri : ‖(X n ω - Y n ω) - (a - b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    have heq : (X n ω - Y n ω) - (a - b) = (X n ω - a) - (Y n ω - b) := by abel
    rw [heq]; exact norm_sub_le _ _
  linarith [hnot.1, hnot.2]

private lemma rrr_tendstoInMeasure_finset_sum_const {Ω ι E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SeminormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℕ → Ω → E} {c : ι → E}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (fun _ => c i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun _ => ∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using rrr_tendstoInMeasure_const_fn (P := P) (0 : E)
  | cons a s has ih =>
    have ha := hf a (Finset.mem_cons_self a s)
    have hs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simpa [Finset.sum_cons] using rrr_tendstoInMeasure_add_const ha hs

private lemma rrr_tendstoInMeasure_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => a))
    (hY : TendstoInMeasure P Y atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => X n ω * Y n ω) atTop (fun _ => a * b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  let M : ℝ := |a| + |b| + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := min 1 (ε / (3 * M))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hzero : (0 : ℝ≥0∞) = 0 + 0 := (zero_add 0).symm
  have hsum : Tendsto (fun n => P {ω | η ≤ ‖X n ω - a‖} + P {ω | η ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    rw [hzero]
    exact (hX η hη_pos).add (hY η hη_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ ‖X n ω * Y n ω - a * b‖ at hω
  rw [Set.mem_union]
  change η ≤ ‖X n ω - a‖ ∨ η ≤ ‖Y n ω - b‖
  by_contra hnot
  push Not at hnot
  rw [Real.norm_eq_abs] at hω hnot
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_leM : 3 * M * η ≤ ε := by
    have h1 : η ≤ ε / (3 * M) := min_le_right _ _
    have h3M : 0 < 3 * M := by positivity
    have h2 : η * (3 * M) ≤ ε := (le_div_iff₀ h3M).mp h1
    linarith
  have hdecomp : X n ω * Y n ω - a * b =
      (X n ω - a) * (Y n ω - b) + a * (Y n ω - b) + (X n ω - a) * b := by ring
  have htri : |X n ω * Y n ω - a * b| ≤
      |X n ω - a| * |Y n ω - b| + |a| * |Y n ω - b| + |X n ω - a| * |b| := by
    rw [hdecomp]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    simp only [abs_mul, le_refl]
  have hprod_lt : |X n ω - a| * |Y n ω - b| < 1 * η :=
    mul_lt_mul'' (hnot.1.trans_le hη_le1) hnot.2 (abs_nonneg _) (abs_nonneg _)
  have ha_le : |a| * |Y n ω - b| ≤ |a| * η :=
    mul_le_mul_of_nonneg_left hnot.2.le (abs_nonneg _)
  have hb_le : |X n ω - a| * |b| ≤ η * |b| :=
    mul_le_mul_of_nonneg_right hnot.1.le (abs_nonneg _)
  have htot_lt : |X n ω * Y n ω - a * b| < (1 + |a| + |b|) * η := by
    linarith [htri, hprod_lt, ha_le, hb_le]
  have h1M : (1 + |a| + |b|) * η ≤ 3 * M * η := by
    have hcoeff : 1 + |a| + |b| ≤ 3 * M := by dsimp [M]; linarith [abs_nonneg a, abs_nonneg b]
    exact mul_le_mul_of_nonneg_right hcoeff hη_pos.le
  linarith [hω, htot_lt, h1M, hη_leM]

private lemma rrr_tendstoInMeasure_matrix_mul_const {Ω : Type*} {d₁ d₂ d₃ : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {B : ℕ → Ω → Matrix (Fin d₂) (Fin d₃) ℝ}
    {A₀ : Matrix (Fin d₁) (Fin d₂) ℝ} {B₀ : Matrix (Fin d₂) (Fin d₃) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hB : TendstoInMeasure P B atTop (fun _ => B₀)) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop (fun _ => A₀ * B₀) := by
  rw [Ch07.tendstoInMeasure_matrix_iff_entry] at hA hB ⊢
  intro i k
  simp only [Matrix.mul_apply]
  exact rrr_tendstoInMeasure_finset_sum_const Finset.univ fun j _ =>
    rrr_tendstoInMeasure_mul_const (hA i j) (hB j k)

private lemma frob_norm_sq_eq_trace {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have hnn : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma frob_norm_sq_eq_trace_transpose {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frob_norm_sq_eq_trace, Matrix.trace_mul_comm]

/-- Any `k × r` matrix (`r ≤ k`) factors as `U * R` where `U : Matrix (Fin k) (Fin r) ℝ` has
orthonormal columns (`Uᵀ * U = 1`). This handles arbitrary (possibly rank-deficient) reduced-rank
factors without rank case splits. -/
private lemma exists_orthonormal_col_factor {k r : ℕ} (hrk : r ≤ k)
    (B : Matrix (Fin k) (Fin r) ℝ) :
    ∃ (U : Matrix (Fin k) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      Uᵀ * U = 1 ∧ B = U * R := by
  classical
  let colFn : Fin r → EuclideanSpace ℝ (Fin k) := fun j => WithLp.toLp 2 (fun i => B i j)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    Submodule.span ℝ (Set.range colFn)
  let p : ℕ := Module.finrank ℝ S
  have hp_le : p ≤ r := by
    have hS_eq : S = Submodule.span ℝ ↑(Finset.univ.image colFn) := by simp [S]
    dsimp [p]
    rw [hS_eq]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
  have hdim_sum : p + Module.finrank ℝ (Sᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) = k := by
    simpa [p, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
  have hdim_perp : Module.finrank ℝ (Sᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) = k - p := by omega
  let bS : OrthonormalBasis (Fin p) ℝ S := stdOrthonormalBasis ℝ S
  let bP : OrthonormalBasis (Fin (k - p)) ℝ (Sᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :=
    (stdOrthonormalBasis ℝ (Sᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin k)))).reindex (finCongr hdim_perp)
  let uCol : Fin r → EuclideanSpace ℝ (Fin k) := fun j =>
    if hj : (j : ℕ) < p then (bS ⟨(j : ℕ), hj⟩ : EuclideanSpace ℝ (Fin k))
    else (bP ⟨(j : ℕ) - p, by omega⟩ : EuclideanSpace ℝ (Fin k))
  let U : Matrix (Fin k) (Fin r) ℝ := Matrix.of fun i j => (uCol j).ofLp i
  have hUTU : Uᵀ * U = 1 := by
    ext j₁ j₂
    have hentry : (Uᵀ * U) j₁ j₂ = ⟪uCol j₁, uCol j₂⟫ := by
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hentry, Matrix.one_apply]
    dsimp [uCol]
    by_cases h1 : (j₁ : ℕ) < p <;> by_cases h2 : (j₂ : ℕ) < p
    · simp only [h1, h2, ↓reduceDIte]
      have hor := bS.orthonormal
      rw [orthonormal_iff_ite] at hor
      have h12 := hor ⟨(j₁ : ℕ), h1⟩ ⟨(j₂ : ℕ), h2⟩
      have heq : (⟨(j₁ : ℕ), h1⟩ : Fin p) = ⟨(j₂ : ℕ), h2⟩ ↔ j₁ = j₂ :=
        ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => by subst h; rfl⟩
      simpa [heq] using h12
    · simp only [h1, h2, ↓reduceDIte]
      have hne : j₁ ≠ j₂ := fun hc => h2 (hc ▸ h1)
      have horth := (bP ⟨(j₂ : ℕ) - p, by omega⟩).2 (bS ⟨(j₁ : ℕ), h1⟩) (bS ⟨(j₁ : ℕ), h1⟩).2
      simpa [hne] using horth
    · simp only [h1, h2, ↓reduceDIte]
      have hne : j₁ ≠ j₂ := fun hc => h1 (hc.symm ▸ h2)
      have horth := (bP ⟨(j₁ : ℕ) - p, by omega⟩).2 (bS ⟨(j₂ : ℕ), h2⟩) (bS ⟨(j₂ : ℕ), h2⟩).2
      rw [real_inner_comm] at horth
      simpa [hne] using horth
    · simp only [h1, h2, ↓reduceDIte]
      have hor := bP.orthonormal
      rw [orthonormal_iff_ite] at hor
      have h12 := hor ⟨(j₁ : ℕ) - p, by omega⟩ ⟨(j₂ : ℕ) - p, by omega⟩
      have heq : (⟨(j₁ : ℕ) - p, by omega⟩ : Fin (k - p)) = ⟨(j₂ : ℕ) - p, by omega⟩ ↔ j₁ = j₂ := by
        refine ⟨fun h => Fin.ext ?_, fun h => by subst h; rfl⟩
        have hval : (j₁ : ℕ) - p = (j₂ : ℕ) - p := Fin.mk.inj h
        omega
      simpa [heq] using h12
  let R : Matrix (Fin r) (Fin r) ℝ := Uᵀ * B
  refine ⟨U, R, hUTU, ?_⟩
  ext i j
  let bj : EuclideanSpace ℝ (Fin k) := colFn j
  have hbj_S : bj ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hrepr := bS.sum_repr ⟨bj, hbj_S⟩
  have hval := congr_arg Subtype.val hrepr
  rw [AddSubmonoidClass.coe_finsetSum] at hval
  have hi := congr_fun (congr_arg WithLp.ofLp hval) i
  rw [rrr_euclidean_sum_apply] at hi
  simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul] at hi
  -- Split `∑ c : Fin r` into `c < p` (matching `bS.repr`) and `c ≥ p` (`0` by orthogonality).
  let S_lt : Finset (Fin r) := Finset.univ.filter (fun c : Fin r => (c : ℕ) < p)
  let S_ge : Finset (Fin r) := Finset.univ.filter (fun c : Fin r => p ≤ (c : ℕ))
  have hdisj : Disjoint S_lt S_ge := by
    rw [Finset.disjoint_filter]; intro c _ h1 h2; omega
  have hunion : S_lt ∪ S_ge = Finset.univ := by
    ext c; simp [S_lt, S_ge, lt_or_ge (c : ℕ) p]
  have himg : S_lt = Finset.univ.map ⟨Fin.castLE hp_le, Fin.castLE_injective hp_le⟩ := by
    ext c; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hc => ⟨⟨c.1, hc⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  simp only [R, Matrix.mul_apply]
  rw [← hunion, Finset.sum_union hdisj]
  have hge0 : ∑ c ∈ S_ge, U i c * ∑ x : Fin k, Uᵀ c x * B x j = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hcp : ¬ ((c : ℕ) < p) := not_lt.mpr (Finset.mem_filter.mp hc).2
    have hdot0 : ∑ x : Fin k, Uᵀ c x * B x j = 0 := by
      have horth := (bP ⟨(c : ℕ) - p, by omega⟩).2 bj hbj_S
      rw [PiLp.inner_apply] at horth
      simp only [RCLike.inner_apply, conj_trivial] at horth
      simpa [U, uCol, hcp, bj, colFn, Matrix.transpose_apply, mul_comm] using horth
    rw [hdot0, mul_zero]
  rw [hge0, add_zero, himg, Finset.sum_map]
  rw [show B i j = bj.ofLp i from rfl, ← hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hap : ((Fin.castLE hp_le a : Fin r) : ℕ) < p := a.2
  have hrepr_a : (bS.repr ⟨bj, hbj_S⟩) a = ∑ x : Fin k, Uᵀ (Fin.castLE hp_le a) x * B x j := by
    rw [bS.repr_apply_apply]
    change ⟪(bS a : EuclideanSpace ℝ (Fin k)), bj⟫ = _
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, U, uCol, hap, ↓reduceDIte, bj, colFn,
      Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hrepr_a]
  simp only [Function.Embedding.coeFn_mk, U, uCol, hap, ↓reduceDIte, Matrix.of_apply]
  have ha_eq : (⟨(Fin.castLE hp_le a : Fin r).1, hap⟩ : Fin p) = a := Fin.ext rfl
  rw [ha_eq]
  ring

/-- Determinant monotonicity under strict positive definiteness and positive semidefinite increment:
if `M.PosDef` and `N.PosSemidef`, then `M.det ≤ (M + N).det`, with equality iff `N = 0`. -/
private lemma det_le_det_add_of_posDef_posSemidef {m : ℕ}
    {M N : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hN : N.PosSemidef) :
    (M + N).PosDef ∧ M.det ≤ (M + N).det ∧ ((M + N).det = M.det ↔ N = 0) := by
  have hMN_pd : (M + N).PosDef := hM.add_posSemidef hN
  let R : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt M
  have hR_psd : R.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hR_sym : Rᵀ = R := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian
  have hRR : R * R = M := by simpa [R, sq] using CFC.sq_sqrt M
  have hR_unit : IsUnit R := by
    have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    rw [← hRR, Matrix.det_mul] at hd
    exact (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_of_mul_isUnit_left hd)
  have hdR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  let Rinv : Matrix (Fin m) (Fin m) ℝ := R⁻¹
  have hRinv_sym : Rinvᵀ = Rinv := by dsimp [Rinv]; rw [Matrix.transpose_nonsing_inv, hR_sym]
  let K : Matrix (Fin m) (Fin m) ℝ := Rinv * N * Rinv
  have hK_psd : K.PosSemidef := by
    have hc := hN.conjTranspose_mul_mul_same Rinv
    simpa [K, conjTranspose_eq_transpose_of_trivial, hRinv_sym, Matrix.mul_assoc] using hc
  obtain ⟨U, lam, _, hUtU, hUUt, hK_spec, _, _⟩ :=
    AppA.ordered_spectral_decomposition hK_psd.isHermitian.isSymm
  have hlam_nn : ∀ i : Fin m, 0 ≤ lam i := by
    intro i
    let v : Fin m → ℝ := U *ᵥ Pi.single i 1
    have hUtv : Uᵀ *ᵥ v = Pi.single i 1 := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    have hvv : v ⬝ᵥ v = 1 := by
      have hc := congr_fun (congr_fun hUtU i) i
      simpa [v, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
    have hquad : v ⬝ᵥ (K *ᵥ v) = lam i := by
      rw [hK_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtv,
        Matrix.diagonal_mulVec_single, mul_one]
      have hps : Pi.single i (lam i) = lam i • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply, mul_ite]
      rw [hps, Matrix.mulVec_smul]
      change v ⬝ᵥ (lam i • v) = lam i
      rw [dotProduct_smul, smul_eq_mul, hvv, mul_one]
    have hnn := hK_psd.dotProduct_mulVec_nonneg v
    simpa [star_trivial, hquad] using hnn
  have hMN_fac : M + N = R * (1 + K) * R := by
    have hRK : R * K * R = N := by
      dsimp [K]
      calc R * (Rinv * N * Rinv) * R
        _ = (R * Rinv) * N * (Rinv * R) := by simp only [Matrix.mul_assoc]
        _ = N := by
          rw [Matrix.mul_nonsing_inv _ hdR, Matrix.nonsing_inv_mul _ hdR,
            Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR, hRK]
  have h1K_spec : 1 + K = U * Matrix.diagonal (fun i => 1 + lam i) * Uᵀ := by
    have hdiag : (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.diagonal lam =
        Matrix.diagonal (fun i => 1 + lam i) := by
      ext i j; by_cases h : i = j <;> simp [h]
    calc 1 + K = U * 1 * Uᵀ + U * Matrix.diagonal lam * Uᵀ := by
          rw [Matrix.mul_one, hUUt, ← hK_spec]
      _ = U * (1 + Matrix.diagonal lam) * Uᵀ := by rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => 1 + lam i) * Uᵀ := by rw [hdiag]
  have hdet_1K : (1 + K).det = ∏ i : Fin m, (1 + lam i) := by
    rw [h1K_spec, Matrix.det_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.det_diagonal]
  have hdet_MN : (M + N).det = M.det * ∏ i : Fin m, (1 + lam i) := by
    rw [hMN_fac, Matrix.det_mul, Matrix.det_mul, hdet_1K, ← hRR, Matrix.det_mul]
    ring
  have hprod_ge1 : 1 ≤ ∏ i : Fin m, (1 + lam i) :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith)
      le_rfl (fun i _ => by linarith [hlam_nn i])
  have hMdet_pos : 0 < M.det := hM.det_pos
  refine ⟨hMN_pd, ?_, ?_⟩
  · rw [hdet_MN]
    nlinarith
  · constructor
    · intro heq
      have hprod1 : (∏ i : Fin m, (1 + lam i)) = 1 := by
        nlinarith [hdet_MN, heq, hMdet_pos]
      have hall0 : ∀ i : Fin m, lam i = 0 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        have hi₀_pos : 0 < lam i₀ := lt_of_le_of_ne (hlam_nn i₀) (Ne.symm hi₀)
        have hgt : 1 < ∏ i : Fin m, (1 + lam i) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + lam i) (Finset.mem_univ i₀)]
          have herase : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (1 + lam i) :=
            Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith)
              le_rfl (fun i _ => by linarith [hlam_nn i])
          nlinarith
        linarith
      have hK0 : K = 0 := by
        rw [hK_spec, show Matrix.diagonal lam = 0 by ext i j; by_cases h : i = j <;> simp [h, hall0],
          Matrix.mul_zero, Matrix.zero_mul]
      calc N = (R * Rinv) * N * (Rinv * R) := by
            rw [Matrix.mul_nonsing_inv _ hdR, Matrix.nonsing_inv_mul _ hdR,
              Matrix.one_mul, Matrix.mul_one]
        _ = R * K * R := by dsimp [K]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
    · rintro rfl; simp

private lemma posDef_of_posSemidef_isUnit_det {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hpsd : M.PosSemidef) (hdet : IsUnit M.det) : M.PosDef := by
  let R : Matrix (Fin q) (Fin q) ℝ := CFC.sqrt M
  have hR_sym : Rᵀ = R := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hpsd.nonneg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv => ?_⟩
  simp only [star_trivial]
  have hRv_ne : R *ᵥ v ≠ 0 := by
    intro h0
    have hMv : M *ᵥ v = 0 := by rw [← hRR, ← Matrix.mulVec_mulVec v R R, h0, Matrix.mulVec_zero]
    apply hv
    calc v = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  have hq : v ⬝ᵥ (M *ᵥ v) = (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
    rw [← hRR, ← Matrix.mulVec_mulVec v R R, dotProduct_comm,
      mulVec_dotProduct_eq_transpose R (R *ᵥ v) v, hR_sym]
  rw [hq]
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hRv_ne
  exact Finset.sum_pos' (fun a _ => mul_self_nonneg _)
    ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩

private lemma matrix_entry_sq_le_frob_sq {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    (a : Fin d₁) (b : Fin d₂) : (M a b) ^ 2 ≤ ‖M‖ ^ 2 := by
  have hnorm : ‖M‖ ^ 2 = ∑ r : Fin d₁, ∑ c : Fin d₂, (M r c) ^ 2 := by
    rw [frob_norm_sq_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [hnorm]
  exact (Finset.single_le_sum (fun c _ => sq_nonneg (M a c)) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun r : Fin d₁ => ∑ c : Fin d₂, (M r c) ^ 2)
      (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ a))

/-! ### Theorem 11.7, Reduced Rank Regression Maximum Likelihood -/

/-- ECON Theorem 11.7.
Gaussian log-likelihood of the reduced-rank multivariate regression model
`Y_i = A B' X_i + C' Z_i + e_i` (`e_i ~ N(0, S⁻¹)`) parameterized by precision matrix `S = Σ⁻¹`:
`ℓ_n(A, B, C, S) = -(n m / 2) log(2π) + (n / 2) log(det S) - (1 / 2) tr(S E' E)` where
`E = Y - X B A' - Z C`. -/
def rrrGaussianLogLik {n m k ℓ r : ℕ}
    (Y : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin k) (Fin r) ℝ)
    (C : Matrix (Fin ℓ) (Fin m) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  let E := Y - X * B * Aᵀ - Z * C;
  (-((n : ℝ) * (m : ℝ) / 2)) * Real.log (2 * Real.pi) +
    ((n : ℝ) / 2) * Real.log S.det -
    (1 / 2 : ℝ) * Matrix.trace (S * (Eᵀ * E))

private lemma rrr_dual_pencil {m k r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hrk : r ≤ k)
    {S_YY : Matrix (Fin m) (Fin m) ℝ} {S_XX : Matrix (Fin k) (Fin k) ℝ}
    {S_YX : Matrix (Fin m) (Fin k) ℝ} {S_XY : Matrix (Fin k) (Fin m) ℝ}
    {E_ols_ss : Matrix (Fin m) (Fin m) ℝ}
    (hSYX_T : S_YXᵀ = S_XY)
    (hEols_def : E_ols_ss = S_YY - S_YX * S_XX⁻¹ * S_XY)
    (hSYY_pd : S_YY.PosDef) (hdSYY : IsUnit S_YY.det) (hdSXX : IsUnit S_XX.det)
    (hEE_pd' : E_ols_ss.PosDef)
    {lam : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hlam_anti : Antitone lam)
    (hlam_bounds : ∀ i : Fin k, 0 ≤ lam i ∧ lam i < 1)
    (hV_unit : IsUnit V)
    (hVBV : Vᵀ * S_XX * V = 1)
    (hAV : (S_XY * S_YY⁻¹ * S_YX) * V = S_XX * V * Matrix.diagonal lam) :
    let G_hat : Matrix (Fin k) (Fin r) ℝ := V.submatrix id (Fin.castLE hrk)
    let A_hat : Matrix (Fin m) (Fin r) ℝ := S_YX * G_hat
    ∃ (nu : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ),
      Antitone nu ∧ IsUnit W ∧ Wᵀ * S_YY * W = 1 ∧
      E_ols_ss * W = S_YY * W * Matrix.diagonal nu ∧
      (let A_perp : Matrix (Fin m) (Fin (m - r)) ℝ :=
         W.submatrix id (Fin.castLE (Nat.sub_le m r))
       A_perpᵀ * S_YY * A_perp = 1 ∧
       ((∀ (hr_lt : r < k), lam ⟨r, hr_lt⟩ < lam ⟨r - 1, by omega⟩) →
         A_perpᵀ * A_hat = 0)) := by
  intro G_hat A_hat
  let A_pen : Matrix (Fin k) (Fin k) ℝ := S_XY * S_YY⁻¹ * S_YX
  have hEols_sym : E_ols_ss.IsSymm := hEE_pd'.isHermitian.isSymm
  rcases Nat.eq_or_lt_of_le hrm with hmr_eq | hmr_lt
  · subst hmr_eq
    have hm1 : 1 ≤ r := hr1
    obtain ⟨nu, W, hnu_anti, hW_u, hWSW, hEW, _, _, _, _, _, _, _, _, _, _⟩ :=
      AppA.result_A_15_generalized_extrema_quadratic_forms hm1 le_rfl hEols_sym hSYY_pd
    refine ⟨nu, W, hnu_anti, hW_u, hWSW, hEW, ?_, fun _ => ?_⟩
    · ext a b; exact Fin.elim0 (by simpa using a)
    · ext a b; exact Fin.elim0 (by simpa using a)
  · have hmr1 : 1 ≤ m - r := by omega
    obtain ⟨nu, W, hnu_anti, hW_u, hWSW, hEW, h1, h2, h3, h4, h5, h6, h7, h8, hWt_props, h9⟩ :=
      AppA.result_A_15_generalized_extrema_quadratic_forms hmr1 (Nat.sub_le m r) hEols_sym hSYY_pd
    have hWt_one := hWt_props.1
    clear h1 h2 h3 h4 h5 h6 h7 h8 hWt_props h9
    let A_perp : Matrix (Fin m) (Fin (m - r)) ℝ := W.submatrix id (Fin.castLE (Nat.sub_le m r))
    refine ⟨nu, W, hnu_anti, hW_u, hWSW, hEW, hWt_one, fun hGap => ?_⟩
    ext i j
    simp only [Matrix.zero_apply]
    let gj : Fin k → ℝ := fun c => G_hat c j
    let aj : Fin m → ℝ := S_YX *ᵥ gj
    let wi : Fin m → ℝ := fun c => A_perp c i
    have hMV_col : ∀ (M : Matrix (Fin k) (Fin k) ℝ) (c : Fin k),
        (M *ᵥ gj) c = (M * V) c (Fin.castLE hrk j) := fun _ _ => rfl
    have hMW_col : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (c : Fin m),
        (M *ᵥ wi) c = (M * W) c (Fin.castLE (Nat.sub_le m r) i) := fun _ _ => rfl
    have hSYX_col : ∀ c : Fin m, aj c = (S_YX * G_hat) c j := fun _ => rfl
    have hentry : (A_perpᵀ * A_hat) i j = wi ⬝ᵥ aj := by
      dsimp only [A_hat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, wi, hSYX_col]
    rw [hentry]
    by_cases hlam0 : lam (Fin.castLE hrk j) = 0
    · have hAg : A_pen *ᵥ gj = 0 := by
        ext c
        rw [hMV_col A_pen c, Pi.zero_apply]
        have hc : (A_pen * V) c (Fin.castLE hrk j) =
            (S_XX * V * Matrix.diagonal lam) c (Fin.castLE hrk j) :=
          congrArg (fun M => M c (Fin.castLE hrk j)) hAV
        rw [mat_mul_diag_apply, hlam0, mul_zero] at hc
        exact hc
      have hquad0 : aj ⬝ᵥ (S_YY⁻¹ *ᵥ aj) = 0 := by
        have h1 : gj ⬝ᵥ (A_pen *ᵥ gj) = 0 := by rw [hAg, dotProduct_zero]
        have h2 : gj ⬝ᵥ (A_pen *ᵥ gj) = aj ⬝ᵥ (S_YY⁻¹ *ᵥ aj) := by
          dsimp only [A_pen, aj]
          rw [mulVec_dotProduct_eq_transpose S_YX gj (S_YY⁻¹ *ᵥ (S_YX *ᵥ gj)), hSYX_T,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        linarith
      have haj0 : aj = 0 := by
        by_contra hne
        have hp := hSYY_pd.inv.dotProduct_mulVec_pos hne
        simp only [star_trivial] at hp; linarith
      rw [haj0, dotProduct_zero]
    · set lj := lam (Fin.castLE hrk j)
      let uj : Fin m → ℝ := S_YY⁻¹ *ᵥ aj
      have hAg : A_pen *ᵥ gj = lj • (S_XX *ᵥ gj) := by
        ext c
        rw [hMV_col A_pen c, Pi.smul_apply, smul_eq_mul, hMV_col S_XX c]
        have hc : (A_pen * V) c (Fin.castLE hrk j) =
            (S_XX * V * Matrix.diagonal lam) c (Fin.castLE hrk j) :=
          congrArg (fun M => M c (Fin.castLE hrk j)) hAV
        rw [mat_mul_diag_apply, mul_comm] at hc
        exact hc
      have hFit_uj : (S_YX * S_XX⁻¹ * S_XY) *ᵥ uj = lj • aj := by
        have h1 : (S_YX * S_XX⁻¹) *ᵥ (A_pen *ᵥ gj) = lj • ((S_YX * S_XX⁻¹) *ᵥ (S_XX *ᵥ gj)) := by
          rw [hAg, Matrix.mulVec_smul]
        have hL : (S_YX * S_XX⁻¹) *ᵥ (A_pen *ᵥ gj) = (S_YX * S_XX⁻¹ * S_XY) *ᵥ uj := by
          dsimp only [A_pen, uj, aj]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have hR : (S_YX * S_XX⁻¹) *ᵥ (S_XX *ᵥ gj) = aj := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdSXX,
            Matrix.mul_one]
        rwa [hL, hR] at h1
      have hSYY_uj : S_YY *ᵥ uj = aj := by
        dsimp only [uj]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdSYY, Matrix.one_mulVec]
      have hE_uj : E_ols_ss *ᵥ uj = (1 - lj) • aj := by
        rw [hEols_def, Matrix.sub_mulVec, hSYY_uj, hFit_uj, sub_smul, one_smul]
      have hE_wi : E_ols_ss *ᵥ wi = nu (Fin.castLE (Nat.sub_le m r) i) • (S_YY *ᵥ wi) := by
        ext c
        rw [hMW_col E_ols_ss c, Pi.smul_apply, smul_eq_mul, hMW_col S_YY c]
        have hc : (E_ols_ss * W) c (Fin.castLE (Nat.sub_le m r) i) =
            (S_YY * W * Matrix.diagonal nu) c (Fin.castLE (Nat.sub_le m r) i) :=
          congrArg (fun M => M c (Fin.castLE (Nat.sub_le m r) i)) hEW
        rw [mat_mul_diag_apply, mul_comm] at hc
        exact hc
      have hbilin : nu (Fin.castLE (Nat.sub_le m r) i) * (wi ⬝ᵥ aj) = (1 - lj) * (wi ⬝ᵥ aj) := by
        have h1 : wi ⬝ᵥ (E_ols_ss *ᵥ uj) = (1 - lj) * (wi ⬝ᵥ aj) := by
          rw [hE_uj, dotProduct_smul, smul_eq_mul]
        have h2 : wi ⬝ᵥ (E_ols_ss *ᵥ uj) = nu (Fin.castLE (Nat.sub_le m r) i) * (wi ⬝ᵥ aj) := by
          calc wi ⬝ᵥ (E_ols_ss *ᵥ uj)
            _ = (E_ols_ss *ᵥ wi) ⬝ᵥ uj := by
              rw [mulVec_dotProduct_eq_transpose E_ols_ss wi uj, hEols_sym.eq]
            _ = (nu (Fin.castLE (Nat.sub_le m r) i) • (S_YY *ᵥ wi)) ⬝ᵥ uj := by rw [hE_wi]
            _ = nu (Fin.castLE (Nat.sub_le m r) i) * ((S_YY *ᵥ wi) ⬝ᵥ uj) := by
              rw [smul_dotProduct, smul_eq_mul]
            _ = nu (Fin.castLE (Nat.sub_le m r) i) * (wi ⬝ᵥ aj) := by
              have hSsym : S_YYᵀ = S_YY := hSYY_pd.isHermitian.isSymm.eq
              rw [mulVec_dotProduct_eq_transpose S_YY wi uj, hSsym, hSYY_uj]
        linarith
      have hnu_gt : 1 - lj < nu (Fin.castLE (Nat.sub_le m r) i) := by
        have hnu_ge_last : nu ⟨m - r - 1, by omega⟩ ≤ nu (Fin.castLE (Nat.sub_le m r) i) :=
          hnu_anti (show (Fin.castLE (Nat.sub_le m r) i : Fin m) ≤ ⟨m - r - 1, by omega⟩ by
            rw [Fin.le_def]; dsimp; omega)
        suffices hlast : 1 - lj < nu ⟨m - r - 1, by omega⟩ from lt_of_lt_of_le hlast hnu_ge_last
        have hSXX_inv_VV : S_XX⁻¹ = V * Vᵀ := by
          apply Matrix.inv_eq_right_inv
          have hdV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_unit
          have hdVT : IsUnit Vᵀ.det := by rwa [Matrix.det_transpose]
          calc S_XX * (V * Vᵀ)
            _ = ((Vᵀ)⁻¹ * Vᵀ) * S_XX * (V * Vᵀ) := by
              rw [Matrix.nonsing_inv_mul _ hdVT, Matrix.one_mul]
            _ = (Vᵀ)⁻¹ * (Vᵀ * S_XX * V) * Vᵀ := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hVBV, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdVT]
        let wTail : Fin (r + 1) → Fin m → ℝ :=
          fun t c => W c ⟨m - r - 1 + t.1, by omega⟩
        let uOf : (Fin (r + 1) → ℝ) → (Fin m → ℝ) :=
          fun c => ∑ t : Fin (r + 1), c t • wTail t
        let L_map : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
          { toFun := fun c => (G_hatᵀ * S_XY) *ᵥ uOf c
            map_add' := fun c₁ c₂ => by
              have hu : uOf (c₁ + c₂) = uOf c₁ + uOf c₂ := by
                ext a; simp [uOf, add_mul, Finset.sum_add_distrib]
              rw [hu, Matrix.mulVec_add]
            map_smul' := fun α c => by
              have hu : uOf (α • c) = α • uOf c := by
                ext a; simp [uOf, mul_assoc, Finset.mul_sum]
              rw [hu, Matrix.mulVec_smul]; rfl }
        have hker_ne : LinearMap.ker L_map ≠ ⊥ := by
          intro hbot
          have hinj := LinearMap.ker_eq_bot.mp hbot
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
          omega
        obtain ⟨c0, hc0_ker, hc0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        rw [LinearMap.mem_ker] at hc0_ker
        let u0 : Fin m → ℝ := uOf c0
        let embT : Fin (r + 1) ↪ Fin m :=
          ⟨fun t => ⟨m - r - 1 + t.1, by omega⟩, fun t₁ t₂ h => by
            ext; have := Fin.mk.inj h; omega⟩
        let cExt : Fin m → ℝ := fun a =>
          if ha : m - r - 1 ≤ a.1 then c0 ⟨a.1 - (m - r - 1), by omega⟩ else 0
        have hcExt_emb : ∀ t : Fin (r + 1), cExt (embT t) = c0 t := by
          intro t
          have hge : m - r - 1 ≤ (embT t).1 := by change m - r - 1 ≤ m - r - 1 + t.1; omega
          have hidx : (⟨(embT t).1 - (m - r - 1), by omega⟩ : Fin (r + 1)) = t := by
            ext; change (m - r - 1 + t.1) - (m - r - 1) = t.1; omega
          dsimp only [cExt]
          simp [hge, hidx]
        have hcExt_out : ∀ a : Fin m, a ∉ Finset.univ.map embT → cExt a = 0 := by
          intro a ha
          have hlt : ¬ (m - r - 1 ≤ a.1) := by
            intro hge
            exact ha (Finset.mem_map.mpr ⟨⟨a.1 - (m - r - 1), by omega⟩, Finset.mem_univ _, by
              ext; change m - r - 1 + (a.1 - (m - r - 1)) = a.1; omega⟩)
          dsimp only [cExt]
          simp [hlt]
        have hu0_W : u0 = W *ᵥ cExt := by
          ext a
          simp only [u0, uOf, wTail, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embT))]
          · rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun t _ => by rw [hcExt_emb t, mul_comm]; rfl
          · intro b _ hb; rw [hcExt_out b hb, mul_zero]
        have hcsq_pos : 0 < ∑ t : Fin (r + 1), (c0 t) ^ 2 := by
          obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hc0_ne
          exact Finset.sum_pos' (fun t _ => sq_nonneg _)
            ⟨t₀, Finset.mem_univ t₀, sq_pos_of_ne_zero ht₀⟩
        have hu0_SYY : u0 ⬝ᵥ (S_YY *ᵥ u0) = ∑ t : Fin (r + 1), (c0 t) ^ 2 := by
          rw [hu0_W, mulVec_dotProduct_eq_transpose W cExt (S_YY *ᵥ (W *ᵥ cExt)),
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWSW, Matrix.one_mulVec]
          simp only [dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embT))]
          · rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun t _ => by rw [hcExt_emb t, sq]
          · intro b _ hb; rw [hcExt_out b hb, mul_zero]
        have hu0_E_upp : u0 ⬝ᵥ (E_ols_ss *ᵥ u0) ≤
            nu ⟨m - r - 1, by omega⟩ * (u0 ⬝ᵥ (S_YY *ᵥ u0)) := by
          have hEW_quad : u0 ⬝ᵥ (E_ols_ss *ᵥ u0) =
              ∑ t : Fin (r + 1), nu (embT t) * (c0 t) ^ 2 := by
            have hWEW : Wᵀ * E_ols_ss * W = Matrix.diagonal nu := by
              rw [Matrix.mul_assoc Wᵀ E_ols_ss W, hEW, ← Matrix.mul_assoc Wᵀ (S_YY * W),
                ← Matrix.mul_assoc Wᵀ S_YY W, hWSW, Matrix.one_mul]
            rw [hu0_W, mulVec_dotProduct_eq_transpose W cExt (E_ols_ss *ᵥ (W *ᵥ cExt)),
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWEW]
            simp only [dotProduct, Matrix.mulVec_diagonal]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embT))]
            · rw [Finset.sum_map]
              exact Finset.sum_congr rfl fun t _ => by rw [hcExt_emb t]; ring
            · intro b _ hb; rw [hcExt_out b hb, zero_mul]
          rw [hEW_quad, hu0_SYY, Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact hnu_anti (show m - r - 1 ≤ m - r - 1 + t.1 from Nat.le_add_right _ _)
        let z_full : Fin k → ℝ := (Vᵀ * S_XY) *ᵥ u0
        have hz_top0 : ∀ s : Fin k, s.1 < r → z_full s = 0 := by
          intro s hs
          have hc := congr_fun hc0_ker ⟨s.1, hs⟩
          simpa [L_map, z_full, u0, G_hat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hc
        have hFit_u0 : u0 ⬝ᵥ ((S_YX * S_XX⁻¹ * S_XY) *ᵥ u0) = ∑ s : Fin k, (z_full s) ^ 2 := by
          rw [hSXX_inv_VV]
          have h1 : S_YX * (V * Vᵀ) * S_XY = (S_YX * V) * (Vᵀ * S_XY) := by
            simp only [Matrix.mul_assoc]
          rw [h1, ← Matrix.mulVec_mulVec u0 (S_YX * V) (Vᵀ * S_XY)]
          change u0 ⬝ᵥ ((S_YX * V) *ᵥ z_full) = _
          rw [dotProduct_comm u0 _, mulVec_dotProduct_eq_transpose (S_YX * V) z_full u0,
            Matrix.transpose_mul, hSYX_T]
          change z_full ⬝ᵥ z_full = _
          simp [dotProduct, sq]
        rcases Nat.eq_or_lt_of_le hrk with hrk_eq | hrk_lt
        · have hz0 : ∑ s : Fin k, (z_full s) ^ 2 = 0 :=
            Finset.sum_eq_zero fun s _ => by rw [hz_top0 s (hrk_eq ▸ s.2), sq, zero_mul]
          have hE_eq : u0 ⬝ᵥ (E_ols_ss *ᵥ u0) = u0 ⬝ᵥ (S_YY *ᵥ u0) := by
            rw [hEols_def, Matrix.sub_mulVec, dotProduct_sub, hFit_u0, hz0, sub_zero]
          have hlj_pos : 0 < lj := lt_of_le_of_ne (hlam_bounds (Fin.castLE hrk j)).1
            (Ne.symm hlam0)
          have h1_le_nu : 1 ≤ nu ⟨m - r - 1, by omega⟩ := by
            have hle : u0 ⬝ᵥ (S_YY *ᵥ u0) ≤
                nu ⟨m - r - 1, by omega⟩ * (u0 ⬝ᵥ (S_YY *ᵥ u0)) :=
              hE_eq ▸ hu0_E_upp
            rw [hu0_SYY] at hle
            exact le_of_mul_le_mul_right (by linarith) hcsq_pos
          linarith
        · have hz_bound : ∑ s : Fin k, (z_full s) ^ 2 ≤
              lam ⟨r, hrk_lt⟩ * (u0 ⬝ᵥ (S_YY *ᵥ u0)) := by
            by_cases hsum0 : ∑ s : Fin k, (z_full s) ^ 2 = 0
            · rw [hsum0]
              exact mul_nonneg (hlam_bounds ⟨r, hrk_lt⟩).1 (by rw [hu0_SYY]; exact hcsq_pos.le)
            · have hsum_pos : 0 < ∑ s : Fin k, (z_full s) ^ 2 :=
                lt_of_le_of_ne (Finset.sum_nonneg fun s _ => sq_nonneg _) (Ne.symm hsum0)
              let v_z : Fin k → ℝ := V *ᵥ z_full
              have hvz_Apen : v_z ⬝ᵥ (A_pen *ᵥ v_z) ≤
                  lam ⟨r, hrk_lt⟩ * ∑ s : Fin k, (z_full s) ^ 2 := by
                have hAvz : v_z ⬝ᵥ (A_pen *ᵥ v_z) = ∑ s : Fin k, lam s * (z_full s) ^ 2 := by
                  have hVAV : Vᵀ * A_pen * V = Matrix.diagonal lam := by
                    rw [Matrix.mul_assoc Vᵀ A_pen V, hAV, ← Matrix.mul_assoc Vᵀ (S_XX * V),
                      ← Matrix.mul_assoc Vᵀ S_XX V, hVBV, Matrix.one_mul]
                  dsimp only [v_z]
                  rw [mulVec_dotProduct_eq_transpose V z_full (A_pen *ᵥ (V *ᵥ z_full)),
                    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hVAV]
                  simp only [dotProduct, Matrix.mulVec_diagonal]
                  exact Finset.sum_congr rfl fun s _ => by ring
                rw [hAvz, Finset.mul_sum]
                refine Finset.sum_le_sum fun s _ => ?_
                by_cases hs : s.1 < r
                · rw [hz_top0 s hs]; simp
                · exact mul_le_mul_of_nonneg_right
                    (hlam_anti (show r ≤ s.1 from not_lt.mp hs))
                    (sq_nonneg _)
              have hcs : (∑ s : Fin k, (z_full s) ^ 2) ^ 2 ≤
                  (u0 ⬝ᵥ (S_YY *ᵥ u0)) * (v_z ⬝ᵥ (A_pen *ᵥ v_z)) := by
                let R_YY : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt S_YY
                have hRYY_pd : R_YY.PosDef :=
                  ((CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
                    hSYY_pd.isStrictlyPositive).1).posDef
                have hRYY_sym : R_YYᵀ = R_YY := hRYY_pd.isHermitian.isSymm.eq
                have hRYY_sq : R_YY * R_YY = S_YY :=
                  CFC.sqrt_mul_sqrt_self _ hSYY_pd.posSemidef.nonneg
                have hRYY_u : IsUnit R_YY := by
                  have hd := hdSYY; rw [← hRYY_sq, Matrix.det_mul] at hd
                  exact (Matrix.isUnit_iff_isUnit_det R_YY).mpr (isUnit_of_mul_isUnit_left hd)
                have hdRYY : IsUnit R_YY.det := (Matrix.isUnit_iff_isUnit_det R_YY).mp hRYY_u
                let x1 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (R_YY *ᵥ u0)
                let x2 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((R_YY⁻¹ * S_YX) *ᵥ v_z)
                have hinner_eq : ⟪x1, x2⟫ = ∑ s : Fin k, (z_full s) ^ 2 := by
                  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
                  change (R_YY *ᵥ u0) ⬝ᵥ ((R_YY⁻¹ * S_YX) *ᵥ v_z) = _
                  rw [mulVec_dotProduct_eq_transpose R_YY u0 _, hRYY_sym,
                    Matrix.mulVec_mulVec, ← Matrix.mul_assoc R_YY R_YY⁻¹ S_YX,
                    Matrix.mul_nonsing_inv _ hdRYY, Matrix.one_mul]
                  dsimp only [v_z]
                  rw [Matrix.mulVec_mulVec z_full S_YX V,
                    dotProduct_comm, mulVec_dotProduct_eq_transpose (S_YX * V) z_full u0,
                    Matrix.transpose_mul, hSYX_T]
                  change z_full ⬝ᵥ z_full = _
                  simp [dotProduct, sq]
                have hx1_sq : ‖x1‖ ^ 2 = u0 ⬝ᵥ (S_YY *ᵥ u0) := by
                  rw [EuclideanSpace.real_norm_sq_eq]
                  simp only [sq]
                  change (R_YY *ᵥ u0) ⬝ᵥ (R_YY *ᵥ u0) = _
                  rw [mulVec_dotProduct_eq_transpose R_YY u0 _, hRYY_sym,
                    Matrix.mulVec_mulVec, hRYY_sq]
                have hx2_sq : ‖x2‖ ^ 2 = v_z ⬝ᵥ (A_pen *ᵥ v_z) := by
                  rw [EuclideanSpace.real_norm_sq_eq]
                  simp only [sq]
                  change ((R_YY⁻¹ * S_YX) *ᵥ v_z) ⬝ᵥ ((R_YY⁻¹ * S_YX) *ᵥ v_z) = _
                  rw [mulVec_dotProduct_eq_transpose (R_YY⁻¹ * S_YX) v_z _,
                    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hRYY_sym, hSYX_T,
                    Matrix.mulVec_mulVec]
                  have hinv2 : R_YY⁻¹ * R_YY⁻¹ = S_YY⁻¹ := by rw [← Matrix.mul_inv_rev, hRYY_sq]
                  have hm : S_XY * R_YY⁻¹ * (R_YY⁻¹ * S_YX) = A_pen := by
                    calc S_XY * R_YY⁻¹ * (R_YY⁻¹ * S_YX)
                      _ = S_XY * (R_YY⁻¹ * R_YY⁻¹) * S_YX := by simp only [Matrix.mul_assoc]
                      _ = A_pen := by rw [hinv2]
                  rw [hm]
                have hcs_raw := sq_le_sq.mpr
                  ((abs_real_inner_le_norm x1 x2).trans (le_abs_self _))
                rwa [hinner_eq, mul_pow, hx1_sq, hx2_sq] at hcs_raw
              have hprod_le : (∑ s : Fin k, (z_full s) ^ 2) * (∑ s : Fin k, (z_full s) ^ 2) ≤
                  (lam ⟨r, hrk_lt⟩ * (u0 ⬝ᵥ (S_YY *ᵥ u0))) * (∑ s : Fin k, (z_full s) ^ 2) := by
                calc (∑ s : Fin k, (z_full s) ^ 2) * (∑ s : Fin k, (z_full s) ^ 2)
                    = (∑ s : Fin k, (z_full s) ^ 2) ^ 2 := (sq _).symm
                  _ ≤ (u0 ⬝ᵥ (S_YY *ᵥ u0)) * (lam ⟨r, hrk_lt⟩ * ∑ s : Fin k, (z_full s) ^ 2) :=
                      hcs.trans (mul_le_mul_of_nonneg_left hvz_Apen
                        (by rw [hu0_SYY]; exact hcsq_pos.le))
                  _ = (lam ⟨r, hrk_lt⟩ * (u0 ⬝ᵥ (S_YY *ᵥ u0))) * (∑ s : Fin k, (z_full s) ^ 2) :=
                      by ring
              exact le_of_mul_le_mul_right hprod_le hsum_pos
          have hE_low : (1 - lam ⟨r, hrk_lt⟩) * (u0 ⬝ᵥ (S_YY *ᵥ u0)) ≤
              u0 ⬝ᵥ (E_ols_ss *ᵥ u0) := by
            rw [hEols_def, Matrix.sub_mulVec, dotProduct_sub, hFit_u0]
            linarith [hz_bound]
          have h1_lamr_le : 1 - lam ⟨r, hrk_lt⟩ ≤ nu ⟨m - r - 1, by omega⟩ := by
            have hle := hE_low.trans hu0_E_upp
            rw [hu0_SYY] at hle
            exact le_of_mul_le_mul_right hle hcsq_pos
          have hlj_ge : lam ⟨r - 1, by omega⟩ ≤ lj :=
            hlam_anti (show j.1 ≤ r - 1 from Nat.le_sub_one_of_lt j.2)
          linarith [hGap hrk_lt, hlj_ge, h1_lamr_le]
      have hsub0 : (nu (Fin.castLE (Nat.sub_le m r) i) - (1 - lj)) * (wi ⬝ᵥ aj) = 0 := by
        linarith [hbilin]
      exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hnu_gt.ne')

/-- ECON Theorem 11.7.
Reduced Rank Regression Maximum Likelihood Estimator (`1 ≤ r ≤ min(m, k)`, `0 < n`):
Given data matrices `Y` (`n × m`), `X` (`n × k`), `Z` (`n × ℓ`) with `Z'Z > 0`, residualized
`X̃ = M_Z X`, `Ỹ = M_Z Y` (`M_Z = I_n - Z(Z'Z)⁻¹Z'`) satisfying `X̃'X̃ > 0` and positive definite
unrestricted OLS residual sum-of-squares `Ẽ'Ẽ = Ỹ'Ỹ - Ỹ'X̃(X̃'X̃)⁻¹X̃'Ỹ > 0`:
(1) `Ỹ'Ỹ > 0`, and there exist ordered generalized eigenvalues `1 > λ̂_1 ≥ ... ≥ λ̂_k ≥ 0` and
invertible `V` (`V' (X̃'X̃) V = I_k`) of `X̃'Ỹ (Ỹ'Ỹ)⁻¹ Ỹ'X̃` w.r.t. `X̃'X̃`.
(2) Setting `Ĝ` (`k × r`) to the `r` largest generalized eigenvectors (`Ĝ' (X̃'X̃) Ĝ = I_r`),
`Â = Ỹ'X̃ Ĝ`, `B̂ = Ĝ`, `Ĉ = (Z'Z)⁻¹ Z' (Y - X B̂ Â')`, and
`Σ̂_rrr = n⁻¹ (Ỹ - X̃ B̂ Â')'(Ỹ - X̃ B̂ Â') > 0`, `(Â, B̂, Ĉ, Σ̂_rrr⁻¹)` is a global maximizer of
`rrrGaussianLogLik Y X Z` over ALL `(A, B, C)` and ALL `S > 0`, achieving maximized log-likelihood
`-(n m / 2)(log(2π) - log n + 1) - (n / 2) log det(Ỹ'Ỹ) - (n / 2) ∑_{j < r} log(1 - λ̂_j)`
(correcting the printed `+log n` sign and selecting the `r` LARGEST generalized eigenvalues).
(3) Dual pencil representation: there exist `Â_⊥` (`m × (m - r)`) generalized eigenvectors for the
`m - r` LARGEST generalized eigenvalues of `Ẽ'Ẽ` w.r.t. `Ỹ'Ỹ` satisfying `Â_⊥' (Ỹ'Ỹ) Â_⊥ = I_{m-r}`,
and when `r = k` or `λ̂_r > λ̂_{r+1}`, `Â_⊥' Â = 0` and the reduced-rank product `Â B̂'` is unique
among global MLEs. -/
theorem theorem_11_7 {n m k ℓ r : ℕ}
    (hn : 0 < n) (hr1 : 1 ≤ r) (hrm : r ≤ m) (hrk : r ≤ k)
    (Y : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (hZZ_pd : (Zᵀ * Z).PosDef)
    (hXX_pd : (let M_Z : Matrix (Fin n) (Fin n) ℝ := 1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ
               (M_Z * X)ᵀ * (M_Z * X)).PosDef)
    (hEE_pd : (let M_Z : Matrix (Fin n) (Fin n) ℝ := 1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ
               let Yt := M_Z * Y
               let Xt := M_Z * X
               Ytᵀ * Yt - Ytᵀ * Xt * (Xtᵀ * Xt)⁻¹ * Xtᵀ * Yt).PosDef) :
    let M_Z : Matrix (Fin n) (Fin n) ℝ := 1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ
    let Yt : Matrix (Fin n) (Fin m) ℝ := M_Z * Y
    let Xt : Matrix (Fin n) (Fin k) ℝ := M_Z * X
    let S_YY : Matrix (Fin m) (Fin m) ℝ := Ytᵀ * Yt
    let S_XX : Matrix (Fin k) (Fin k) ℝ := Xtᵀ * Xt
    let S_YX : Matrix (Fin m) (Fin k) ℝ := Ytᵀ * Xt
    let S_XY : Matrix (Fin k) (Fin m) ℝ := Xtᵀ * Yt
    let E_ols_ss : Matrix (Fin m) (Fin m) ℝ := S_YY - S_YX * S_XX⁻¹ * S_XY
    S_YY.PosDef ∧
    ∃ (lam : Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ),
      Antitone lam ∧ (∀ i : Fin k, 0 ≤ lam i ∧ lam i < 1) ∧
      IsUnit V ∧ Vᵀ * S_XX * V = 1 ∧
      (S_XY * S_YY⁻¹ * S_YX) * V = S_XX * V * Matrix.diagonal lam ∧
      (let G_hat : Matrix (Fin k) (Fin r) ℝ := V.submatrix id (Fin.castLE hrk)
       let A_hat : Matrix (Fin m) (Fin r) ℝ := S_YX * G_hat
       let B_hat : Matrix (Fin k) (Fin r) ℝ := G_hat
       let C_hat : Matrix (Fin ℓ) (Fin m) ℝ := (Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * B_hat * A_hatᵀ)
       let E_rrr : Matrix (Fin n) (Fin m) ℝ := Y - X * B_hat * A_hatᵀ - Z * C_hat
       let Sig_hat : Matrix (Fin m) (Fin m) ℝ := (n : ℝ)⁻¹ • (E_rrrᵀ * E_rrr)
       G_hatᵀ * S_XX * G_hat = 1 ∧
       Sig_hat.PosDef ∧
       (E_rrrᵀ * E_rrr).det = S_YY.det * ∏ j : Fin r, (1 - lam (Fin.castLE hrk j)) ∧
       rrrGaussianLogLik Y X Z A_hat B_hat C_hat Sig_hat⁻¹ =
         -((n : ℝ) * (m : ℝ) / 2) * (Real.log (2 * Real.pi) - Real.log (n : ℝ) + 1) -
           ((n : ℝ) / 2) * Real.log S_YY.det -
           ((n : ℝ) / 2) * ∑ j : Fin r, Real.log (1 - lam (Fin.castLE hrk j)) ∧
       (∀ (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin k) (Fin r) ℝ)
          (C : Matrix (Fin ℓ) (Fin m) ℝ) (S : Matrix (Fin m) (Fin m) ℝ),
         S.PosDef →
         rrrGaussianLogLik Y X Z A B C S ≤
           rrrGaussianLogLik Y X Z A_hat B_hat C_hat Sig_hat⁻¹) ∧
       ∃ (nu : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ),
         Antitone nu ∧ IsUnit W ∧ Wᵀ * S_YY * W = 1 ∧
         E_ols_ss * W = S_YY * W * Matrix.diagonal nu ∧
         (let A_perp : Matrix (Fin m) (Fin (m - r)) ℝ :=
            W.submatrix id (Fin.castLE (Nat.sub_le m r))
          A_perpᵀ * S_YY * A_perp = 1 ∧
          ((hGap : ∀ (hr_lt : r < k), lam ⟨r, hr_lt⟩ < lam ⟨r - 1, by omega⟩) →
            A_perpᵀ * A_hat = 0))) := by
  intro M_Z Yt Xt S_YY S_XX S_YX S_XY E_ols_ss
  have hXX_pd' : S_XX.PosDef := hXX_pd
  have hEE_pd' : E_ols_ss.PosDef := by
    convert hEE_pd using 1
    dsimp [E_ols_ss, S_YY, S_YX, S_XX, S_XY, Yt, Xt, M_Z]
    simp only [Matrix.mul_assoc]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  -- (0) Properties of M_Z and S_YY > 0
  have hdZZ : IsUnit (Zᵀ * Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hZZ_pd.isUnit
  have hZZ_inv_sym : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    have hs : (Zᵀ * Z)ᵀ = Zᵀ * Z := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.transpose_nonsing_inv, hs]
  have hMZ_sym : M_Zᵀ = M_Z := by
    dsimp [M_Z]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hZZ_inv_sym, Matrix.mul_assoc]
  have hMZ_Z : M_Z * Z = 0 := by
    dsimp [M_Z]
    rw [Matrix.sub_mul, Matrix.one_mul]
    have hc : Z * (Zᵀ * Z)⁻¹ * Zᵀ * Z = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * Z)) := by
      simp only [Matrix.mul_assoc]
    rw [hc, Matrix.nonsing_inv_mul _ hdZZ, Matrix.mul_one, sub_self]
  have hZT_MZ : Zᵀ * M_Z = 0 := by
    have ht := congr_arg Matrix.transpose hMZ_Z
    rwa [Matrix.transpose_mul, hMZ_sym, Matrix.transpose_zero] at ht
  have hSXX_inv_psd : S_XX⁻¹.PosSemidef := hXX_pd'.inv.posSemidef
  have hSXX_inv_sym : (S_XX⁻¹)ᵀ = S_XX⁻¹ := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSXX_inv_psd.isHermitian
  have hSYX_T : S_YXᵀ = S_XY := by dsimp [S_YX, S_XY]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSXY_T : S_XYᵀ = S_YX := by rw [← hSYX_T, Matrix.transpose_transpose]
  have hSYY_pd : S_YY.PosDef := by
    have hfit_psd : (S_YX * S_XX⁻¹ * S_XY).PosSemidef := by
      have hc := hSXX_inv_psd.mul_mul_conjTranspose_same S_YX
      rwa [conjTranspose_eq_transpose_of_trivial, hSYX_T] at hc
    have heq : S_YY = E_ols_ss + S_YX * S_XX⁻¹ * S_XY := by dsimp [E_ols_ss]; abel
    rw [heq]
    exact hEE_pd'.add_posSemidef hfit_psd
  refine ⟨hSYY_pd, ?_⟩
  -- (1) Generalized eigenproblem for A_pen = S_XY * S_YY⁻¹ * S_YX w.r.t. B_pen = S_XX
  let A_pen : Matrix (Fin k) (Fin k) ℝ := S_XY * S_YY⁻¹ * S_YX
  have hSYY_inv_sym : (S_YY⁻¹)ᵀ = S_YY⁻¹ := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSYY_pd.inv.isHermitian
  have hApen_sym : A_pen.IsSymm := by
    rw [Matrix.IsSymm]
    dsimp only [A_pen]
    rw [Matrix.transpose_mul (S_XY * S_YY⁻¹) S_YX, Matrix.transpose_mul S_XY S_YY⁻¹,
      hSYX_T, hSYY_inv_sym, hSXY_T, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xtᵀ Yt, show Xtᵀ * Yt = S_XY from rfl, ← Matrix.mul_assoc]
  have hApen_psd : A_pen.PosSemidef := by
    have hc := hSYY_pd.inv.posSemidef.mul_mul_conjTranspose_same S_XY
    simpa [A_pen, conjTranspose_eq_transpose_of_trivial, hSXY_T] using hc
  -- Show S_XX - A_pen is PosDef via Schur complement of [[S_YY, S_YX], [S_XY, S_XX]]
  have hBlock_psd : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef := by
    let _ : Invertible S_XX := hXX_pd'.isUnit.invertible
    have hfb := Matrix.PosDef.fromBlocks₂₂ S_YY S_YX hXX_pd'
    rw [conjTranspose_eq_transpose_of_trivial, hSYX_T] at hfb
    exact hfb.mpr hEE_pd'.posSemidef
  have hSub_psd : (S_XX - A_pen).PosSemidef := by
    let _ : Invertible S_YY := hSYY_pd.isUnit.invertible
    have hfb1 := Matrix.PosDef.fromBlocks₁₁ S_YX S_XX hSYY_pd
    rw [conjTranspose_eq_transpose_of_trivial, hSYX_T] at hfb1
    exact hfb1.mp hBlock_psd
  have hSub_pd : (S_XX - A_pen).PosDef := by
    let _ : Invertible S_YY := hSYY_pd.isUnit.invertible
    let _ : Invertible S_XX := hXX_pd'.isUnit.invertible
    have hd1 := Matrix.det_fromBlocks₁₁ S_YY S_YX S_XY S_XX
    have hd2 := Matrix.det_fromBlocks₂₂ S_YY S_YX S_XY S_XX
    rw [invOf_eq_nonsing_inv] at hd1 hd2
    have hd_eq : S_YY.det * (S_XX - A_pen).det = S_XX.det * E_ols_ss.det := by
      have h := hd1.symm.trans hd2
      simpa [A_pen, E_ols_ss, Matrix.mul_assoc] using h
    have hd_pos : 0 < S_YY.det * (S_XX - A_pen).det := by
      rw [hd_eq]; exact mul_pos hXX_pd'.det_pos hEE_pd'.det_pos
    exact posDef_of_posSemidef_isUnit_det hSub_psd
      (isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd_pos; exact lt_irrefl 0 hd_pos)
  obtain ⟨lam, V, hlam_anti, hV_unit, hVBV, hAV, _, _, _, _, _, _, _, hdet_sub_ext, hVt_props, _⟩ :=
    AppA.result_A_15_generalized_extrema_quadratic_forms hr1 hrk hApen_sym hXX_pd'
  have hlam_bounds : ∀ i : Fin k, 0 ≤ lam i ∧ lam i < 1 := by
    intro i
    let vi : Fin k → ℝ := fun a => V a i
    have hvi_norm : vi ⬝ᵥ (S_XX *ᵥ vi) = 1 := by
      have h1 : Vᵀ * (S_XX * V) = 1 := by rw [← Matrix.mul_assoc, hVBV]
      have hc := congr_fun (congr_fun h1 i) i
      simpa [vi, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hc
    have hvi_ne : vi ≠ 0 := by
      intro h0; rw [h0, zero_dotProduct] at hvi_norm; exact zero_ne_one hvi_norm
    have hAvi : A_pen *ᵥ vi = lam i • (S_XX *ᵥ vi) := by
      ext a
      have hc := congr_fun (congr_fun hAV a) i
      rw [Matrix.mul_diagonal] at hc
      simpa only [vi, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hc
    have hqA : vi ⬝ᵥ (A_pen *ᵥ vi) = lam i := by
      rw [hAvi, dotProduct_smul, smul_eq_mul, hvi_norm, mul_one]
    have hnn : 0 ≤ lam i := by
      rw [← hqA]; simpa [star_trivial] using hApen_psd.dotProduct_mulVec_nonneg vi
    have hlt1 : lam i < 1 := by
      have hpos := hSub_pd.dotProduct_mulVec_pos hvi_ne
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hvi_norm, hqA] at hpos
      linarith
    exact ⟨hnn, hlt1⟩
  refine ⟨lam, V, hlam_anti, hlam_bounds, hV_unit, hVBV, hAV, ?_⟩
  -- (2) Schur-complement residual determinant formula for any G with G' S_XX G = I_r
  have hdSYY : IsUnit S_YY.det := (Matrix.isUnit_iff_isUnit_det _).mp hSYY_pd.isUnit
  have hdSXX : IsUnit S_XX.det := (Matrix.isUnit_iff_isUnit_det _).mp hXX_pd'.isUnit
  have hSchur_det : ∀ G : Matrix (Fin k) (Fin r) ℝ, Gᵀ * S_XX * G = 1 →
      (S_YY - (S_YX * G) * (S_YX * G)ᵀ).det =
        S_YY.det * (Gᵀ * (S_XX - A_pen) * G).det := by
    intro G hGG
    let _ : Invertible S_YY := hSYY_pd.isUnit.invertible
    let _ : Invertible (1 : Matrix (Fin r) (Fin r) ℝ) := invertibleOne
    have h1 := Matrix.det_fromBlocks₁₁ S_YY (S_YX * G) (S_YX * G)ᵀ (1 : Matrix (Fin r) (Fin r) ℝ)
    have h2 := Matrix.det_fromBlocks₂₂ S_YY (S_YX * G) (S_YX * G)ᵀ (1 : Matrix (Fin r) (Fin r) ℝ)
    rw [invOf_eq_nonsing_inv] at h1
    rw [invOf_one, Matrix.mul_one, Matrix.det_one, one_mul] at h2
    have heq := h2.symm.trans h1
    have hinner : (1 : Matrix (Fin r) (Fin r) ℝ) - (S_YX * G)ᵀ * S_YY⁻¹ * (S_YX * G) =
        Gᵀ * (S_XX - A_pen) * G := by
      rw [Matrix.transpose_mul, hSYX_T, Matrix.mul_sub, Matrix.sub_mul, hGG]
      dsimp [A_pen]
      simp only [Matrix.mul_assoc]
    rwa [hinner] at heq
  --Residual SS decomposition for general (A, B, C)
  have hRSS_decomp : ∀ (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin k) (Fin r) ℝ)
      (C : Matrix (Fin ℓ) (Fin m) ℝ),
      let C_opt := (Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * B * Aᵀ)
      let E_all := Y - X * B * Aᵀ - Z * C
      let E_yt := Yt - Xt * B * Aᵀ
      E_allᵀ * E_all = E_ytᵀ * E_yt + (C_opt - C)ᵀ * (Zᵀ * Z) * (C_opt - C) ∧
        (E_ytᵀ * E_yt).PosDef ∧ (E_allᵀ * E_all).PosDef := by
    intro A B C C_opt E_all E_yt
    have hY_sub : Y - X * B * Aᵀ = E_yt + Z * C_opt := by
      dsimp [E_yt, Yt, Xt, M_Z, C_opt]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
      abel
    have hE_split : E_all = E_yt + Z * (C_opt - C) := by
      dsimp [E_all]; rw [hY_sub, Matrix.mul_sub]; abel
    have horth_EZ : E_ytᵀ * Z = 0 := by
      have hYtZ : Ytᵀ * Z = 0 := by
        dsimp [Yt]; rw [Matrix.transpose_mul, Matrix.mul_assoc, hMZ_sym, hMZ_Z, Matrix.mul_zero]
      have hXtZ : Xtᵀ * Z = 0 := by
        dsimp [Xt]; rw [Matrix.transpose_mul, Matrix.mul_assoc, hMZ_sym, hMZ_Z, Matrix.mul_zero]
      dsimp [E_yt]
      rw [Matrix.transpose_sub, Matrix.sub_mul, hYtZ, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, hXtZ, Matrix.mul_zero, Matrix.mul_zero, sub_self]
    have horth_ZE : Zᵀ * E_yt = 0 := by
      have ht := congr_arg Matrix.transpose horth_EZ
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
    have hss_eq : E_allᵀ * E_all = E_ytᵀ * E_yt + (C_opt - C)ᵀ * (Zᵀ * Z) * (C_opt - C) := by
      rw [hE_split, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.transpose_mul]
      have hc1 : E_ytᵀ * (Z * (C_opt - C)) = 0 := by
        rw [← Matrix.mul_assoc, horth_EZ, Matrix.zero_mul]
      have hc2 : (C_opt - C)ᵀ * Zᵀ * E_yt = 0 := by
        rw [Matrix.mul_assoc, horth_ZE, Matrix.mul_zero]
      rw [hc1, hc2, add_zero, zero_add]
      simp only [Matrix.mul_assoc]
    -- Show E_ytᵀ * E_yt = E_ols_ss + (B * Aᵀ - Π_ols)ᵀ * S_XX * (B * Aᵀ - Π_ols) > 0
    let Pi_ols : Matrix (Fin k) (Fin m) ℝ := S_XX⁻¹ * S_XY
    have hEyt_ols : E_ytᵀ * E_yt =
        E_ols_ss + (B * Aᵀ - Pi_ols)ᵀ * S_XX * (B * Aᵀ - Pi_ols) := by
      let E0 : Matrix (Fin n) (Fin m) ℝ := Yt - Xt * Pi_ols
      have hXtE0 : Xtᵀ * E0 = 0 := by
        dsimp [E0, Pi_ols, S_XY, S_XX]
        rw [Matrix.mul_sub, ← Matrix.mul_assoc Xtᵀ Xt, ← Matrix.mul_assoc (Xtᵀ * Xt),
          Matrix.mul_nonsing_inv _ hdSXX, Matrix.one_mul, sub_self]
      have hE0Xt : E0ᵀ * Xt = 0 := by
        have ht := congr_arg Matrix.transpose hXtE0
        rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
      have hE0_ss : E0ᵀ * E0 = E_ols_ss := by
        have hY0 : Yt = E0 + Xt * Pi_ols := by dsimp [E0]; abel
        have hYY : S_YY = E0ᵀ * E0 + Pi_olsᵀ * S_XX * Pi_ols := by
          dsimp [S_YY]
          conv_lhs => rw [hY0]
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
            Matrix.transpose_mul]
          have z1 : E0ᵀ * (Xt * Pi_ols) = 0 := by rw [← Matrix.mul_assoc, hE0Xt, Matrix.zero_mul]
          have z2 : Pi_olsᵀ * Xtᵀ * E0 = 0 := by rw [Matrix.mul_assoc, hXtE0, Matrix.mul_zero]
          rw [z1, z2, add_zero, zero_add]
          dsimp [S_XX]; simp only [Matrix.mul_assoc]
        have hPi : Pi_olsᵀ * S_XX * Pi_ols = S_YX * S_XX⁻¹ * S_XY := by
          dsimp [Pi_ols]
          rw [Matrix.transpose_mul, hSXX_inv_sym, hSXY_T]
          calc S_YX * S_XX⁻¹ * S_XX * (S_XX⁻¹ * S_XY)
            _ = S_YX * (S_XX⁻¹ * S_XX) * S_XX⁻¹ * S_XY := by simp only [Matrix.mul_assoc]
            _ = S_YX * S_XX⁻¹ * S_XY := by rw [Matrix.nonsing_inv_mul _ hdSXX, Matrix.mul_one]
        dsimp [E_ols_ss]; rw [hYY, hPi]; abel
      have hEyt_split : E_yt = E0 - Xt * (B * Aᵀ - Pi_ols) := by
        dsimp only [E_yt, E0]
        rw [Matrix.mul_sub, ← Matrix.mul_assoc Xt B Aᵀ]
        abel
      let Δ := B * Aᵀ - Pi_ols
      change E_ytᵀ * E_yt = E_ols_ss + Δᵀ * S_XX * Δ
      have hsplit_Δ : E_yt = E0 - Xt * Δ := hEyt_split
      calc E_ytᵀ * E_yt
          = (E0ᵀ - Δᵀ * Xtᵀ) * (E0 - Xt * Δ) := by
            rw [hsplit_Δ, Matrix.transpose_sub, Matrix.transpose_mul Xt Δ]
        _ = E0ᵀ * E0 - E0ᵀ * (Xt * Δ) - (Δᵀ * Xtᵀ * E0 - Δᵀ * Xtᵀ * (Xt * Δ)) := by
            rw [Matrix.sub_mul, Matrix.mul_sub E0ᵀ E0 (Xt * Δ),
              Matrix.mul_sub (Δᵀ * Xtᵀ) E0 (Xt * Δ)]
        _ = E_ols_ss + Δᵀ * S_XX * Δ := by
            have z1 : E0ᵀ * (Xt * Δ) = 0 := by rw [← Matrix.mul_assoc E0ᵀ Xt Δ, hE0Xt, Matrix.zero_mul]
            have z2 : Δᵀ * Xtᵀ * E0 = 0 := by rw [Matrix.mul_assoc (Δᵀ) Xtᵀ E0, hXtE0, Matrix.mul_zero]
            have z3 : Δᵀ * Xtᵀ * (Xt * Δ) = Δᵀ * S_XX * Δ := by
              dsimp only [S_XX]; simp only [Matrix.mul_assoc]
            rw [hE0_ss, z1, z2, z3, sub_zero, zero_sub, sub_neg_eq_add]
    have hEyt_pd : (E_ytᵀ * E_yt).PosDef := by
      rw [hEyt_ols]
      refine hEE_pd'.add_posSemidef ?_
      have hc := hXX_pd'.posSemidef.conjTranspose_mul_mul_same (B * Aᵀ - Pi_ols)
      rwa [conjTranspose_eq_transpose_of_trivial] at hc
    have hEall_pd : (E_allᵀ * E_all).PosDef := by
      rw [hss_eq]
      refine hEyt_pd.add_posSemidef ?_
      have hc := hZZ_pd.posSemidef.conjTranspose_mul_mul_same (C_opt - C)
      rwa [conjTranspose_eq_transpose_of_trivial] at hc
    exact ⟨hss_eq, hEyt_pd, hEall_pd⟩
  -- Evaluate at (A_hat, B_hat, C_hat)
  let G_hat : Matrix (Fin k) (Fin r) ℝ := V.submatrix id (Fin.castLE hrk)
  let A_hat : Matrix (Fin m) (Fin r) ℝ := S_YX * G_hat
  let B_hat : Matrix (Fin k) (Fin r) ℝ := G_hat
  let C_hat : Matrix (Fin ℓ) (Fin m) ℝ := (Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * B_hat * A_hatᵀ)
  let E_rrr : Matrix (Fin n) (Fin m) ℝ := Y - X * B_hat * A_hatᵀ - Z * C_hat
  let Sig_hat : Matrix (Fin m) (Fin m) ℝ := (n : ℝ)⁻¹ • (E_rrrᵀ * E_rrr)
  have hGhat_norm : G_hatᵀ * S_XX * G_hat = 1 := hVt_props.1
  have hVt_det_sub : (G_hatᵀ * (S_XX - A_pen) * G_hat).det =
      ∏ j : Fin r, (1 - lam (Fin.castLE hrk j)) := hVt_props.2.2.2.2
  obtain ⟨hErrr_ss_eq, _, hErrr_ss_pd⟩ := hRSS_decomp A_hat B_hat C_hat
  have hErrr_yt : E_rrrᵀ * E_rrr = S_YY - A_hat * A_hatᵀ := by
    have hC0 : (Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * B_hat * A_hatᵀ) - C_hat = 0 := sub_self C_hat
    have hss' : E_rrrᵀ * E_rrr = (Yt - Xt * B_hat * A_hatᵀ)ᵀ * (Yt - Xt * B_hat * A_hatᵀ) +
        ((Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * B_hat * A_hatᵀ) - C_hat)ᵀ * (Zᵀ * Z) *
          ((Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * B_hat * A_hatᵀ) - C_hat) := hErrr_ss_eq
    rw [hss', hC0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    change (Yt - Xt * G_hat * A_hatᵀ)ᵀ * (Yt - Xt * G_hat * A_hatᵀ) = S_YY - A_hat * A_hatᵀ
    calc (Yt - Xt * G_hat * A_hatᵀ)ᵀ * (Yt - Xt * G_hat * A_hatᵀ)
        = (Ytᵀ - A_hat * (G_hatᵀ * Xtᵀ)) * (Yt - Xt * G_hat * A_hatᵀ) := by
          rw [Matrix.transpose_sub, Matrix.transpose_mul (Xt * G_hat) A_hatᵀ,
            Matrix.transpose_transpose, Matrix.transpose_mul Xt G_hat]
      _ = Ytᵀ * Yt - Ytᵀ * (Xt * G_hat * A_hatᵀ) -
            (A_hat * (G_hatᵀ * Xtᵀ) * Yt - A_hat * (G_hatᵀ * Xtᵀ) * (Xt * G_hat * A_hatᵀ)) := by
          rw [Matrix.sub_mul, Matrix.mul_sub Ytᵀ Yt (Xt * G_hat * A_hatᵀ),
            Matrix.mul_sub (A_hat * (G_hatᵀ * Xtᵀ)) Yt (Xt * G_hat * A_hatᵀ)]
      _ = S_YY - A_hat * A_hatᵀ := by
          have ht1 : Ytᵀ * (Xt * G_hat * A_hatᵀ) = A_hat * A_hatᵀ := by
            dsimp only [A_hat, S_YX]; simp only [Matrix.mul_assoc]
          have ht2 : A_hat * (G_hatᵀ * Xtᵀ) * Yt = A_hat * A_hatᵀ := by
            have hA_T : A_hatᵀ = G_hatᵀ * Xtᵀ * Yt := by
              dsimp only [A_hat, S_YX]
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.mul_assoc]
            calc A_hat * (G_hatᵀ * Xtᵀ) * Yt
                = A_hat * (G_hatᵀ * Xtᵀ * Yt) := by simp only [Matrix.mul_assoc]
              _ = A_hat * A_hatᵀ := by rw [hA_T]
          have ht3 : A_hat * (G_hatᵀ * Xtᵀ) * (Xt * G_hat * A_hatᵀ) = A_hat * A_hatᵀ := by
            have hmid : G_hatᵀ * Xtᵀ * (Xt * G_hat) = 1 := by
              have h1 : G_hatᵀ * Xtᵀ * (Xt * G_hat) = G_hatᵀ * S_XX * G_hat := by
                dsimp only [S_XX]; simp only [Matrix.mul_assoc]
              rw [h1, hGhat_norm]
            calc A_hat * (G_hatᵀ * Xtᵀ) * (Xt * G_hat * A_hatᵀ)
                = A_hat * (G_hatᵀ * Xtᵀ * (Xt * G_hat)) * A_hatᵀ := by simp only [Matrix.mul_assoc]
              _ = A_hat * A_hatᵀ := by rw [hmid, Matrix.mul_one]
          rw [ht1, ht2, ht3]
          dsimp only [S_YY]; abel
  have hSighat_pd : Sig_hat.PosDef := hErrr_ss_pd.smul (inv_pos.mpr hn_pos)
  have hErrr_det : (E_rrrᵀ * E_rrr).det =
      S_YY.det * ∏ j : Fin r, (1 - lam (Fin.castLE hrk j)) := by
    rw [hErrr_yt, hSchur_det G_hat hGhat_norm, hVt_det_sub]
  -- Concentrated log-likelihood formula at (A_hat, B_hat, C_hat, Sig_hat⁻¹)
  have hll_conc_val : rrrGaussianLogLik Y X Z A_hat B_hat C_hat Sig_hat⁻¹ =
      -((n : ℝ) * (m : ℝ) / 2) * (Real.log (2 * Real.pi) - Real.log (n : ℝ) + 1) -
        ((n : ℝ) / 2) * Real.log S_YY.det -
        ((n : ℝ) / 2) * ∑ j : Fin r, Real.log (1 - lam (Fin.castLE hrk j)) := by
    have hdSig : IsUnit Sig_hat.det := (Matrix.isUnit_iff_isUnit_det _).mp hSighat_pd.isUnit
    have htr : Matrix.trace (Sig_hat⁻¹ * (E_rrrᵀ * E_rrr)) = (n : ℝ) * (m : ℝ) := by
      have heq : E_rrrᵀ * E_rrr = (n : ℝ) • Sig_hat := by
        dsimp only [Sig_hat]; rw [smul_smul, mul_inv_cancel₀ hn0, one_smul]
      rw [heq, Matrix.mul_smul, Matrix.trace_smul, Matrix.nonsing_inv_mul _ hdSig,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hdet_Sighat : Sig_hat.det = ((n : ℝ)⁻¹) ^ m * (E_rrrᵀ * E_rrr).det := by
      dsimp only [Sig_hat]; rw [Matrix.det_smul, Fintype.card_fin]
    have hlog_Siginv : Real.log (Sig_hat⁻¹).det =
        (m : ℝ) * Real.log (n : ℝ) - Real.log S_YY.det -
          ∑ j : Fin r, Real.log (1 - lam (Fin.castLE hrk j)) := by
      have hprod_pos : 0 < ∏ j : Fin r, (1 - lam (Fin.castLE hrk j)) :=
        Finset.prod_pos fun j _ => by linarith [(hlam_bounds (Fin.castLE hrk j)).2]
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, hdet_Sighat, hErrr_det,
        Real.log_mul (pow_ne_zero m (inv_ne_zero hn0))
          (mul_ne_zero hSYY_pd.det_pos.ne' hprod_pos.ne'),
        Real.log_mul hSYY_pd.det_pos.ne' hprod_pos.ne',
        Real.log_pow, Real.log_inv,
        Real.log_prod fun j _ => (by linarith [(hlam_bounds (Fin.castLE hrk j)).2] :
          1 - lam (Fin.castLE hrk j) ≠ 0)]
      ring
    change (-((n : ℝ) * (m : ℝ) / 2)) * Real.log (2 * Real.pi) +
        ((n : ℝ) / 2) * Real.log (Sig_hat⁻¹).det -
        (1 / 2 : ℝ) * Matrix.trace (Sig_hat⁻¹ * (E_rrrᵀ * E_rrr)) = _
    rw [htr, hlog_Siginv]
    ring
  -- Global maximization over ALL (A, B, C) and S > 0
  have hglobal_max : ∀ (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin k) (Fin r) ℝ)
      (C : Matrix (Fin ℓ) (Fin m) ℝ) (S : Matrix (Fin m) (Fin m) ℝ),
      S.PosDef →
      rrrGaussianLogLik Y X Z A B C S ≤
        rrrGaussianLogLik Y X Z A_hat B_hat C_hat Sig_hat⁻¹ := by
    intro A B C S hS
    obtain ⟨hss_eq, hEyt_pd, hEall_pd⟩ := hRSS_decomp A B C
    let E_all := Y - X * B * Aᵀ - Z * C
    let Sig_ABC : Matrix (Fin m) (Fin m) ℝ := (n : ℝ)⁻¹ • (E_allᵀ * E_all)
    have hSigABC_pd : Sig_ABC.PosDef := hEall_pd.smul (inv_pos.mpr hn_pos)
    -- Step A: profile over S using gaussianPrecisionProfileMax
    obtain ⟨hprof_le, _⟩ := gaussianPrecisionProfileMax hSigABC_pd hS
    have htr_scale : Matrix.trace (S * (E_allᵀ * E_all)) =
        (n : ℝ) * Matrix.trace (S * Sig_ABC) := by
      dsimp only [Sig_ABC]; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hn0, one_mul]
    have hll_bound_S : rrrGaussianLogLik Y X Z A B C S ≤
        -((n : ℝ) * (m : ℝ) / 2) * (Real.log (2 * Real.pi) - Real.log (n : ℝ) + 1) -
          ((n : ℝ) / 2) * Real.log (E_allᵀ * E_all).det := by
      have hlog_inv : Real.log (Sig_ABC⁻¹).det =
          (m : ℝ) * Real.log (n : ℝ) - Real.log (E_allᵀ * E_all).det := by
        dsimp only [Sig_ABC]
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, Matrix.det_smul,
          Fintype.card_fin,
          Real.log_mul (pow_ne_zero m (inv_ne_zero hn0)) hEall_pd.det_pos.ne',
          Real.log_pow, Real.log_inv]
        ring
      change (-((n : ℝ) * (m : ℝ) / 2)) * Real.log (2 * Real.pi) +
          ((n : ℝ) / 2) * Real.log S.det -
          (1 / 2 : ℝ) * Matrix.trace (S * (E_allᵀ * E_all)) ≤ _
      rw [htr_scale]
      rw [hlog_inv] at hprof_le
      have hmul := mul_le_mul_of_nonneg_left hprof_le (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
      linarith
    -- Step B: lower-bound det(E_allᵀ * E_all) ≥ det(E_rrrᵀ * E_rrr)
    have hdet_ge_yt : ((Yt - Xt * B * Aᵀ)ᵀ * (Yt - Xt * B * Aᵀ)).det ≤ (E_allᵀ * E_all).det := by
      let C_opt : Matrix (Fin ℓ) (Fin m) ℝ := (Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * B * Aᵀ)
      rw [hss_eq]
      have hC_psd : ((C_opt - C)ᵀ * (Zᵀ * Z) * (C_opt - C)).PosSemidef := by
        have hc := hZZ_pd.posSemidef.conjTranspose_mul_mul_same (C_opt - C)
        rwa [conjTranspose_eq_transpose_of_trivial] at hc
      exact (det_le_det_add_of_posDef_posSemidef hEyt_pd hC_psd).2.1
    -- Factor B = G * R with Gᵀ * S_XX * G = 1 via whitening by CFC.sqrt S_XX
    let R_XX : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S_XX
    have hRXX_pd : R_XX.PosDef :=
      ((CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
        hXX_pd'.isStrictlyPositive).1).posDef
    have hRXX_sym : R_XXᵀ = R_XX := hRXX_pd.isHermitian.isSymm.eq
    have hRXX_sq : R_XX * R_XX = S_XX := CFC.sqrt_mul_sqrt_self _ hXX_pd'.posSemidef.nonneg
    have hRXX_u : IsUnit R_XX := by
      have hd := hdSXX; rw [← hRXX_sq, Matrix.det_mul] at hd
      exact (Matrix.isUnit_iff_isUnit_det R_XX).mpr (isUnit_of_mul_isUnit_left hd)
    have hdRXX : IsUnit R_XX.det := (Matrix.isUnit_iff_isUnit_det R_XX).mp hRXX_u
    obtain ⟨U0, R0, hU0, hRXXB⟩ := exists_orthonormal_col_factor hrk (R_XX * B)
    let G : Matrix (Fin k) (Fin r) ℝ := R_XX⁻¹ * U0
    have hGSXXG : Gᵀ * S_XX * G = 1 := by
      dsimp only [G]
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hRXX_sym, ← hRXX_sq]
      calc U0ᵀ * R_XX⁻¹ * (R_XX * R_XX) * (R_XX⁻¹ * U0)
        _ = U0ᵀ * (R_XX⁻¹ * R_XX) * (R_XX * R_XX⁻¹) * U0 := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hdRXX, Matrix.mul_nonsing_inv _ hdRXX,
            Matrix.mul_one, Matrix.mul_one, hU0]
    let Atil : Matrix (Fin m) (Fin r) ℝ := A * R0ᵀ
    have hBA_eq : B * Aᵀ = G * Atilᵀ := by
      have hB_eq : B = G * R0 := by
        dsimp only [G]
        calc B = (R_XX⁻¹ * R_XX) * B := by rw [Matrix.nonsing_inv_mul _ hdRXX, Matrix.one_mul]
          _ = R_XX⁻¹ * (R_XX * B) := Matrix.mul_assoc _ _ _
          _ = R_XX⁻¹ * (U0 * R0) := by rw [hRXXB]
          _ = (R_XX⁻¹ * U0) * R0 := (Matrix.mul_assoc _ _ _).symm
      dsimp only [Atil]
      rw [hB_eq, Matrix.transpose_mul A R0ᵀ, Matrix.transpose_transpose, Matrix.mul_assoc]
    -- Complete the square in Atil for fixed G:
    -- (Yt - Xt G Atilᵀ)ᵀ (Yt - Xt G Atilᵀ) = (S_YY - (S_YX G)(S_YX G)ᵀ) + (Atil - S_YX G)(Atil - S_YX G)ᵀ
    have hG_decomp : (Yt - Xt * B * Aᵀ)ᵀ * (Yt - Xt * B * Aᵀ) =
        (S_YY - (S_YX * G) * (S_YX * G)ᵀ) + (Atil - S_YX * G) * (Atil - S_YX * G)ᵀ := by
      have hxb : Xt * B * Aᵀ = Xt * G * Atilᵀ := by
        rw [Matrix.mul_assoc Xt B Aᵀ, hBA_eq, ← Matrix.mul_assoc]
      rw [hxb]
      calc (Yt - Xt * G * Atilᵀ)ᵀ * (Yt - Xt * G * Atilᵀ)
          = (Ytᵀ - Atil * (Gᵀ * Xtᵀ)) * (Yt - Xt * G * Atilᵀ) := by
            rw [Matrix.transpose_sub, Matrix.transpose_mul (Xt * G) Atilᵀ,
              Matrix.transpose_transpose, Matrix.transpose_mul Xt G]
        _ = Ytᵀ * Yt - Ytᵀ * (Xt * G * Atilᵀ) -
              (Atil * (Gᵀ * Xtᵀ) * Yt - Atil * (Gᵀ * Xtᵀ) * (Xt * G * Atilᵀ)) := by
            rw [Matrix.sub_mul, Matrix.mul_sub Ytᵀ Yt (Xt * G * Atilᵀ),
              Matrix.mul_sub (Atil * (Gᵀ * Xtᵀ)) Yt (Xt * G * Atilᵀ)]
        _ = (S_YY - (S_YX * G) * (S_YX * G)ᵀ) + (Atil - S_YX * G) * (Atil - S_YX * G)ᵀ := by
            have hg1 : Gᵀ * Xtᵀ * (Xt * G) = 1 := by
              have h1 : Gᵀ * Xtᵀ * (Xt * G) = Gᵀ * S_XX * G := by
                dsimp only [S_XX]; simp only [Matrix.mul_assoc]
              rw [h1, hGSXXG]
            have ht3 : Atil * (Gᵀ * Xtᵀ) * (Xt * G * Atilᵀ) = Atil * Atilᵀ := by
              calc Atil * (Gᵀ * Xtᵀ) * (Xt * G * Atilᵀ)
                  = Atil * (Gᵀ * Xtᵀ * (Xt * G)) * Atilᵀ := by simp only [Matrix.mul_assoc]
                _ = Atil * Atilᵀ := by rw [hg1, Matrix.mul_one]
            have ht1 : Ytᵀ * (Xt * G * Atilᵀ) = (S_YX * G) * Atilᵀ := by
              dsimp only [S_YX]; simp only [Matrix.mul_assoc]
            have ht2 : Atil * (Gᵀ * Xtᵀ) * Yt = Atil * (S_YX * G)ᵀ := by
              dsimp only [S_YX]
              rw [Matrix.transpose_mul (Ytᵀ * Xt) G, Matrix.transpose_mul Ytᵀ Xt,
                Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
            have hrhs : (Atil - S_YX * G) * (Atil - S_YX * G)ᵀ =
                Atil * Atilᵀ - Atil * (S_YX * G)ᵀ -
                  ((S_YX * G) * Atilᵀ - (S_YX * G) * (S_YX * G)ᵀ) := by
              rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub Atil Atilᵀ (S_YX * G)ᵀ,
                Matrix.mul_sub (S_YX * G) Atilᵀ (S_YX * G)ᵀ]
            rw [ht1, ht2, ht3, hrhs]
            dsimp only [S_YY]; abel
    have hBaseG_pd : (S_YY - (S_YX * G) * (S_YX * G)ᵀ).PosDef := by
      have hinj : Function.Injective G.mulVec := by
        intro u v huv
        have h1 := congr_arg (fun w => (Gᵀ * S_XX) *ᵥ w) huv
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show (Gᵀ * S_XX) * G = 1 from hGSXXG, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      have hGSub_pd : (Gᵀ * (S_XX - A_pen) * G).PosDef := by
        have hc := hSub_pd.conjTranspose_mul_mul_same hinj
        rwa [conjTranspose_eq_transpose_of_trivial] at hc
      have hBase_psd : (S_YY - (S_YX * G) * (S_YX * G)ᵀ).PosSemidef := by
        let _ : Invertible (1 : Matrix (Fin r) (Fin r) ℝ) := invertibleOne
        let _ : Invertible S_YY := hSYY_pd.isUnit.invertible
        have h1 : (S_YX * G) * (1 : Matrix (Fin r) (Fin r) ℝ)⁻¹ * (S_YX * G)ᴴ =
            (S_YX * G) * (S_YX * G)ᵀ := by
          rw [inv_one, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial]
        have hfb := Matrix.PosDef.fromBlocks₂₂ S_YY (S_YX * G)
          (Matrix.PosDef.one : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef)
        rw [h1] at hfb
        refine hfb.mp ?_
        have hfb1 := Matrix.PosDef.fromBlocks₁₁ (S_YX * G) (1 : Matrix (Fin r) (Fin r) ℝ) hSYY_pd
        rw [conjTranspose_eq_transpose_of_trivial] at hfb1
        refine hfb1.mpr ?_
        have hinner : (1 : Matrix (Fin r) (Fin r) ℝ) - (S_YX * G)ᵀ * S_YY⁻¹ * (S_YX * G) =
            Gᵀ * (S_XX - A_pen) * G := by
          rw [Matrix.transpose_mul, hSYX_T, Matrix.mul_sub, Matrix.sub_mul, hGSXXG]
          dsimp only [A_pen]; simp only [Matrix.mul_assoc]
        rw [hinner]
        exact hGSub_pd.posSemidef
      have hd_pos : 0 < (S_YY - (S_YX * G) * (S_YX * G)ᵀ).det := by
        rw [hSchur_det G hGSXXG]
        exact mul_pos hSYY_pd.det_pos hGSub_pd.det_pos
      exact posDef_of_posSemidef_isUnit_det hBase_psd (isUnit_iff_ne_zero.mpr hd_pos.ne')
    have hdet_ge_G : (S_YY - (S_YX * G) * (S_YX * G)ᵀ).det ≤
        ((Yt - Xt * B * Aᵀ)ᵀ * (Yt - Xt * B * Aᵀ)).det := by
      rw [hG_decomp]
      refine (det_le_det_add_of_posDef_posSemidef hBaseG_pd ?_).2.1
      simpa [conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (Atil - S_YX * G)
    -- Step C: apply Poincaré-Ky Fan generalized determinant minimum from AppA.
    have hpoinc_min : (∏ j : Fin r, (1 - lam (Fin.castLE hrk j))) ≤
        (Gᵀ * (S_XX - A_pen) * G).det :=
      ((hdet_sub_ext (Or.inl hSub_pd.posSemidef)).1 G hGSXXG).1
    have hdet_chain : (E_rrrᵀ * E_rrr).det ≤ (E_allᵀ * E_all).det := by
      calc (E_rrrᵀ * E_rrr).det
        _ = S_YY.det * ∏ j : Fin r, (1 - lam (Fin.castLE hrk j)) := hErrr_det
        _ ≤ S_YY.det * (Gᵀ * (S_XX - A_pen) * G).det :=
          mul_le_mul_of_nonneg_left hpoinc_min hSYY_pd.det_pos.le
        _ = (S_YY - (S_YX * G) * (S_YX * G)ᵀ).det := (hSchur_det G hGSXXG).symm
        _ ≤ ((Yt - Xt * B * Aᵀ)ᵀ * (Yt - Xt * B * Aᵀ)).det := hdet_ge_G
        _ ≤ (E_allᵀ * E_all).det := hdet_ge_yt
    have hlog_le : Real.log (E_rrrᵀ * E_rrr).det ≤ Real.log (E_allᵀ * E_all).det :=
      Real.log_le_log hErrr_ss_pd.det_pos hdet_chain
    have hprod_pos : 0 < ∏ j : Fin r, (1 - lam (Fin.castLE hrk j)) :=
      Finset.prod_pos fun j _ => by linarith [(hlam_bounds (Fin.castLE hrk j)).2]
    have hlog_Errr : Real.log (E_rrrᵀ * E_rrr).det =
        Real.log S_YY.det + ∑ j : Fin r, Real.log (1 - lam (Fin.castLE hrk j)) := by
      rw [hErrr_det, Real.log_mul hSYY_pd.det_pos.ne' hprod_pos.ne',
        Real.log_prod fun j _ => (by linarith [(hlam_bounds (Fin.castLE hrk j)).2] :
          1 - lam (Fin.castLE hrk j) ≠ 0)]
    have hnlog : ((n : ℝ) / 2) * Real.log (E_rrrᵀ * E_rrr).det ≤
        ((n : ℝ) / 2) * Real.log (E_allᵀ * E_all).det :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    rw [hlog_Errr, mul_add] at hnlog
    rw [hll_conc_val]
    linarith [hll_bound_S, hnlog]
  -- (3) Dual pencil E_ols_ss * W = S_YY * W * diag(nu) and A_perp' A_hat = 0 under eigengap
  exact ⟨hGhat_norm, hSighat_pd, hErrr_det, hll_conc_val, hglobal_max,
    rrr_dual_pencil hr1 hrm hrk hSYX_T rfl hSYY_pd hdSYY hdSXX hEE_pd'
      hlam_anti hlam_bounds hV_unit hVBV hAV⟩

/-! ### Theorem 11.8 and Result 11.12, Principal Components and Variance Shares -/

/-- ECON Theorem 11.8.
Principal Components Variance Maximization (`1 ≤ k`): for any symmetric positive semidefinite `k × k`
covariance matrix `SigmaMat` and any `L²(P)` random vector `X : Ω → Fin k → ℝ` with
`Hansen_PSE.Ch06.vecCovMatrix X P = SigmaMat`, there exist ordered eigenvalues `d_1 ≥ ... ≥ d_k ≥ 0`
and an orthogonal eigenvector matrix `H` (`Hᵀ H = I_k`, `SigmaMat = H diag(d) Hᵀ`) such that the
principal components `U_j(ω) = h_j' X(ω)` (`h_j` column `j` of `H`) satisfy:
(1) `Var[U_j; P] = h_j' SigmaMat h_j = d_j`.
(2) `h_j' h_j = 1` and `h_i' h_j = 0` for all `i ≠ j`.
(3) Sequential constrained Rayleigh maximization: for every `j : Fin k` and every unit vector `v`
(`v ⬝ᵥ v = 1`) orthogonal to `h_0, ..., h_{j-1}` (`∀ i, i < j → h_i ⬝ᵥ v = 0`),
`Var[fun ω => v ⬝ᵥ X ω; P] = v ⬝ᵥ (SigmaMat *ᵥ v) ≤ d_j`. -/
theorem theorem_11_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (_hk : 1 ≤ k)
    {X : Ω → Fin k → ℝ} (hL2 : MemLp X 2 P)
    {SigmaMat : Matrix (Fin k) (Fin k) ℝ} (hSig_psd : SigmaMat.PosSemidef)
    (hCov : Hansen_PSE.Ch06.vecCovMatrix X P = SigmaMat) :
    ∃ (d : Fin k → ℝ) (H : Matrix (Fin k) (Fin k) ℝ),
      Antitone d ∧ (∀ j : Fin k, 0 ≤ d j) ∧
      Hᵀ * H = 1 ∧ H * Hᵀ = 1 ∧ SigmaMat = H * Matrix.diagonal d * Hᵀ ∧
      (∀ v : Fin k → ℝ, Var[fun ω => v ⬝ᵥ X ω; P] = v ⬝ᵥ (SigmaMat *ᵥ v)) ∧
      (∀ j : Fin k,
        let hj : Fin k → ℝ := fun r => H r j
        hj ⬝ᵥ hj = 1 ∧
        (∀ i : Fin k, i ≠ j → (fun r => H r i) ⬝ᵥ hj = 0) ∧
        Var[fun ω => hj ⬝ᵥ X ω; P] = d j ∧
        (∀ v : Fin k → ℝ, v ⬝ᵥ v = 1 →
          (∀ i : Fin k, i < j → (fun r => H r i) ⬝ᵥ v = 0) →
          Var[fun ω => v ⬝ᵥ X ω; P] ≤ d j)) := by
  obtain ⟨H, d, hd_anti, hHtH, hHHt, hspec, _, _⟩ :=
    AppA.ordered_spectral_decomposition hSig_psd.isHermitian.isSymm
  have hvar_quad : ∀ v : Fin k → ℝ, Var[fun ω => v ⬝ᵥ X ω; P] = v ⬝ᵥ (SigmaMat *ᵥ v) := by
    intro v
    have hXa : ∀ a : Fin k, MemLp (fun ω => X ω a) 2 P := hL2.eval
    have hvX : ∀ a : Fin k, MemLp (fun ω => v a * X ω a) 2 P := fun a => (hXa a).const_mul (v a)
    have hdot : (fun ω => v ⬝ᵥ X ω) = fun ω => ∑ a : Fin k, v a * X ω a := by
      ext ω; simp [dotProduct]
    rw [hdot, ← covariance_self ((memLp_finsetSum Finset.univ fun a _ => hvX a).aemeasurable),
      covariance_fun_sum_fun_sum hvX hvX, ← hCov]
    simp only [dotProduct, Matrix.mulVec, Hansen_PSE.Ch06.vecCovMatrix, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hd_nn : ∀ j : Fin k, 0 ≤ d j := by
    intro j
    let hj : Fin k → ℝ := fun r => H r j
    have hHthj : Hᵀ *ᵥ hj = Pi.single j 1 := by
      ext i
      have hc := congr_fun (congr_fun hHtH i) j
      simpa [hj, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Pi.single_apply] using hc
    have hquad : hj ⬝ᵥ (SigmaMat *ᵥ hj) = d j := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHthj,
        Matrix.diagonal_mulVec_single, mul_one]
      have hps : Pi.single j (d j) = d j • Pi.single j (1 : ℝ) := by
        ext i; simp [Pi.single_apply, mul_ite]
      rw [hps, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have h1 : H *ᵥ Pi.single j (1 : ℝ) = hj := by ext r; simp [hj]
      have hhh : hj ⬝ᵥ hj = 1 := by
        have hc := congr_fun (congr_fun hHtH j) j
        simpa [hj, Matrix.mul_apply, dotProduct] using hc
      rw [h1, hhh, mul_one]
    rw [← hquad, ← hvar_quad hj]
    exact variance_nonneg _ _
  refine ⟨d, H, hd_anti, hd_nn, hHtH, hHHt, hspec, hvar_quad, fun j => ?_⟩
  intro hj
  have hnorm_j : hj ⬝ᵥ hj = 1 := by
    have hc := congr_fun (congr_fun hHtH j) j
    simpa [hj, Matrix.mul_apply, dotProduct] using hc
  have horth_j : ∀ i : Fin k, i ≠ j → (fun r => H r i) ⬝ᵥ hj = 0 := by
    intro i hij
    have hc := congr_fun (congr_fun hHtH i) j
    simpa [hj, Matrix.mul_apply, dotProduct, Matrix.one_apply, hij] using hc
  have hquad_any : ∀ v : Fin k → ℝ,
      v ⬝ᵥ (SigmaMat *ᵥ v) = ∑ i : Fin k, d i * ((Hᵀ *ᵥ v) i) ^ 2 ∧
        ∑ i : Fin k, ((Hᵀ *ᵥ v) i) ^ 2 = v ⬝ᵥ v := by
    intro v
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec v H (Matrix.diagonal d * Hᵀ),
        dotProduct_comm, mulVec_dotProduct_eq_transpose H _ v,
        ← Matrix.mulVec_mulVec v (Matrix.diagonal d) Hᵀ]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    · calc ∑ i : Fin k, ((Hᵀ *ᵥ v) i) ^ 2
        _ = (Hᵀ *ᵥ v) ⬝ᵥ (Hᵀ *ᵥ v) := by simp [dotProduct, sq]
        _ = v ⬝ᵥ ((H * Hᵀ) *ᵥ v) := by
          rw [mulVec_dotProduct_eq_transpose Hᵀ v _, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hHHt, Matrix.one_mulVec]
  have hvar_j : Var[fun ω => hj ⬝ᵥ X ω; P] = d j := by
    rw [hvar_quad hj, (hquad_any hj).1, Finset.sum_eq_single j]
    · have hc : (Hᵀ *ᵥ hj) j = 1 := by
        simpa [Matrix.mulVec, dotProduct] using hnorm_j
      rw [hc, one_pow, mul_one]
    · intro i _ hij
      have hc : (Hᵀ *ᵥ hj) i = 0 := by
        simpa [Matrix.mulVec, dotProduct] using horth_j i hij
      rw [hc]; simp
    · intro h0; exact absurd (Finset.mem_univ j) h0
  refine ⟨hnorm_j, horth_j, hvar_j, fun v hv1 hv_orth => ?_⟩
  rw [hvar_quad v]
  obtain ⟨hq, hyn⟩ := hquad_any v
  rw [hv1] at hyn
  rw [hq]
  calc ∑ i : Fin k, d i * ((Hᵀ *ᵥ v) i) ^ 2
    _ ≤ ∑ i : Fin k, d j * ((Hᵀ *ᵥ v) i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hij : i < j
      · have hy0 : (Hᵀ *ᵥ v) i = 0 := by
          simpa [Matrix.mulVec, dotProduct] using hv_orth i hij
        rw [hy0]; simp
      · exact mul_le_mul_of_nonneg_right (hd_anti (not_lt.mp hij)) (sq_nonneg _)
    _ = d j * ∑ i : Fin k, ((Hᵀ *ᵥ v) i) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = d j := by rw [hyn, mul_one]

/-- ECON Theorem 11.8.
Equality case and uniqueness for the sequential principal-component maximization, for any ordered
orthonormal eigenbasis `H` of `SigmaMat` (`Hᵀ H = I_k`, `SigmaMat = H diag(d) Hᵀ`, `Antitone d`):
for every `j` and every unit vector `v` orthogonal to `h_0, …, h_{j-1}`,
(1) `v' SigmaMat v ≤ d_j`,
(2) if `v' SigmaMat v = d_j` then `SigmaMat v = d_j v` (every sequential maximizer is a
`d_j`-eigenvector, ties included), and
(3) if moreover `d_i < d_j` for all `i > j` (eigengap `d_{j+1} < d_j`, vacuous for the last index),
then `v = h_j` or `v = -h_j` (uniqueness up to sign). -/
theorem theorem_11_8_eq_case_unique_sign {k : ℕ} {SigmaMat H : Matrix (Fin k) (Fin k) ℝ}
    {d : Fin k → ℝ} (hHtH : Hᵀ * H = 1) (hd_anti : Antitone d)
    (hspec : SigmaMat = H * Matrix.diagonal d * Hᵀ) (j : Fin k) (v : Fin k → ℝ)
    (hv1 : v ⬝ᵥ v = 1) (hv_orth : ∀ i : Fin k, i < j → (fun r => H r i) ⬝ᵥ v = 0) :
    v ⬝ᵥ (SigmaMat *ᵥ v) ≤ d j ∧
    (v ⬝ᵥ (SigmaMat *ᵥ v) = d j →
      SigmaMat *ᵥ v = d j • v ∧
      ((∀ i : Fin k, j < i → d i < d j) →
        v = (fun r => H r j) ∨ v = -(fun r => H r j))) := by
  have hHHt : H * Hᵀ = 1 := mul_eq_one_comm.mp hHtH
  obtain ⟨c, hc_def⟩ : ∃ c : Fin k → ℝ, c = Hᵀ *ᵥ v := ⟨_, rfl⟩
  have hv_eq : v = H *ᵥ c := by
    rw [hc_def, Matrix.mulVec_mulVec, hHHt, Matrix.one_mulVec]
  have hc_apply : ∀ i, c i = (fun r => H r i) ⬝ᵥ v := by
    intro i; simp [hc_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hSv : SigmaMat *ᵥ v = H *ᵥ (Matrix.diagonal d *ᵥ c) := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hc_def]
  have hquad : v ⬝ᵥ (SigmaMat *ᵥ v) = ∑ i, d i * c i ^ 2 := by
    rw [hSv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hc_def]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : ∑ i, c i ^ 2 = 1 := by
    have hcc : c ⬝ᵥ c = v ⬝ᵥ v := by
      calc c ⬝ᵥ c = (v ᵥ* H) ⬝ᵥ (Hᵀ *ᵥ v) := by rw [hc_def, Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (H *ᵥ (Hᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hHHt, Matrix.one_mulVec]
    rw [← hv1, ← hcc]; simp [dotProduct, sq]
  have hc0 : ∀ i, i < j → c i = 0 := fun i hi => by rw [hc_apply]; exact hv_orth i hi
  have hterm_le : ∀ i, d i * c i ^ 2 ≤ d j * c i ^ 2 := by
    intro i
    by_cases hij : i < j
    · rw [hc0 i hij]; simp
    · exact mul_le_mul_of_nonneg_right (hd_anti (not_lt.mp hij)) (sq_nonneg _)
  refine ⟨?_, fun heq => ?_⟩
  · rw [hquad]
    calc ∑ i, d i * c i ^ 2 ≤ ∑ i, d j * c i ^ 2 := Finset.sum_le_sum fun i _ => hterm_le i
      _ = d j := by rw [← Finset.mul_sum, hsum, mul_one]
  have hzero : ∀ i, (d j - d i) * c i ^ 2 = 0 := by
    have hs : ∑ i, (d j - d i) * c i ^ 2 = 0 := by
      have hsplit : ∑ i, (d j - d i) * c i ^ 2 = d j * ∑ i, c i ^ 2 - ∑ i, d i * c i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit, hsum, mul_one, ← hquad, heq, sub_self]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (d j - d i) * c i ^ 2 :=
      fun i _ => by nlinarith [hterm_le i]
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs i (Finset.mem_univ i)
  have hdc : ∀ i, d i * c i = d j * c i := by
    intro i
    rcases mul_eq_zero.mp (hzero i) with h | h
    · rw [show d i = d j by linarith]
    · rw [pow_eq_zero_iff two_ne_zero |>.mp h]; simp
  refine ⟨?_, fun hgap => ?_⟩
  · rw [hSv]
    have hdiag : Matrix.diagonal d *ᵥ c = d j • c := by
      ext i; simp [Matrix.mulVec_diagonal, hdc i]
    rw [hdiag, Matrix.mulVec_smul, ← hv_eq]
  have hci : ∀ i, i ≠ j → c i = 0 := by
    intro i hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hc0 i h
    · have hpos : 0 < d j - d i := sub_pos.mpr (hgap i h)
      rcases mul_eq_zero.mp (hzero i) with h1 | h1
      · linarith
      · exact pow_eq_zero_iff two_ne_zero |>.mp h1
  have hcj : c j * c j = 1 := by
    rw [← pow_two, ← hsum, Finset.sum_eq_single j
      (fun i _ hij => by rw [hci i hij]; ring) (fun h => absurd (Finset.mem_univ j) h)]
  have hv_col : v = c j • (fun r => H r j) := by
    rw [hv_eq]; ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [hci i hij]; ring)
      (fun h => absurd (Finset.mem_univ j) h)]
    ring
  rcases mul_self_eq_one_iff.mp hcj with h | h
  · left; rw [hv_col, h, one_smul]
  · right; rw [hv_col, h, neg_one_smul]

/-- ECON Result (11.12 covariance matrix and variance shares of principal components).
For `X : Ω → Fin k → ℝ` in `L²(P)` with covariance matrix `SigmaMat = H diag(d) Hᵀ` (`Hᵀ H = I_k`,
`Antitone d`, `∀ j, 0 ≤ d j`), the principal component vector `U(ω) = Hᵀ *ᵥ X(ω)` satisfies:
(1) `Hansen_PSE.Ch06.vecCovMatrix U P = Hᵀ * SigmaMat * H = Matrix.diagonal d`.
(2) Total variance conservation: `∑ j, Var[U_j; P] = ∑ j, d_j = SigmaMat.trace = ∑ r, Var[X_r; P]`.
(3) When `0 < SigmaMat.trace`, the variance shares `s_j = d_j / SigmaMat.trace` satisfy
`0 ≤ s_j ≤ 1`, `Antitone s`, and `∑ j, s_j = 1`. -/
theorem result_11_12_covariance_matrix_variance_shares
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : Ω → Fin k → ℝ} (hL2 : MemLp X 2 P)
    {SigmaMat H : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hCov : Hansen_PSE.Ch06.vecCovMatrix X P = SigmaMat)
    (hHtH : Hᵀ * H = 1) (hd_anti : Antitone d) (hd_nn : ∀ j : Fin k, 0 ≤ d j)
    (hspec : SigmaMat = H * Matrix.diagonal d * Hᵀ) :
    let U : Ω → Fin k → ℝ := fun ω => Hᵀ *ᵥ X ω
    Hansen_PSE.Ch06.vecCovMatrix U P = Hᵀ * SigmaMat * H ∧
    Hᵀ * SigmaMat * H = Matrix.diagonal d ∧
    (∑ j : Fin k, Var[fun ω => U ω j; P]) = ∑ j : Fin k, d j ∧
    (∑ j : Fin k, d j) = SigmaMat.trace ∧
    SigmaMat.trace = (∑ r : Fin k, Var[fun ω => X ω r; P]) ∧
    (0 < SigmaMat.trace →
      let s : Fin k → ℝ := fun j => d j / SigmaMat.trace
      (∀ j : Fin k, 0 ≤ s j ∧ s j ≤ 1) ∧ Antitone s ∧ ∑ j : Fin k, s j = 1) := by
  intro U
  have hXa : ∀ r : Fin k, MemLp (fun ω => X ω r) 2 P := hL2.eval
  have hcovU : Hansen_PSE.Ch06.vecCovMatrix U P = Hᵀ * SigmaMat * H := by
    ext i j
    have hu_eq : ∀ idx : Fin k,
        (fun ω => U ω idx) = fun ω => ∑ r : Fin k, H r idx * X ω r := by
      intro idx; ext ω; simp [U, Matrix.mulVec, dotProduct]
    rw [Hansen_PSE.Ch06.vecCovMatrix, Matrix.of_apply, hu_eq i, hu_eq j,
      covariance_fun_sum_fun_sum
        (fun r => (hXa r).const_mul (H r i))
        (fun s => (hXa s).const_mul (H s j)),
      ← hCov]
    simp only [Hansen_PSE.Ch06.vecCovMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hHSH : Hᵀ * SigmaMat * H = Matrix.diagonal d := by
    rw [hspec]
    calc Hᵀ * (H * Matrix.diagonal d * Hᵀ) * H
      _ = (Hᵀ * H) * Matrix.diagonal d * (Hᵀ * H) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hHtH, Matrix.one_mul, Matrix.mul_one]
  have hsum_varU : (∑ j : Fin k, Var[fun ω => U ω j; P]) = ∑ j : Fin k, d j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hUj_L2 : MemLp (fun ω => U ω j) 2 P := by
      have heq : (fun ω => U ω j) = fun ω => ∑ r : Fin k, H r j * X ω r := by
        ext ω; simp [U, Matrix.mulVec, dotProduct]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun r _ => (hXa r).const_mul _
    rw [← covariance_self hUj_L2.aemeasurable]
    have hc := congr_fun (congr_fun (hcovU.trans hHSH) j) j
    simpa [Hansen_PSE.Ch06.vecCovMatrix] using hc
  have htr_d : (∑ j : Fin k, d j) = SigmaMat.trace := by
    rw [hspec, Matrix.trace_mul_comm (H * Matrix.diagonal d) Hᵀ, ← Matrix.mul_assoc,
      hHtH, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_varX : SigmaMat.trace = ∑ r : Fin k, Var[fun ω => X ω r; P] := by
    rw [← hCov]
    simp only [Matrix.trace, Matrix.diag_apply, Hansen_PSE.Ch06.vecCovMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun r _ => covariance_self (hXa r).aemeasurable
  refine ⟨hcovU, hHSH, hsum_varU, htr_d, htr_varX, fun htr_pos => ?_⟩
  intro s
  refine ⟨fun j => ⟨div_nonneg (hd_nn j) htr_pos.le, ?_⟩, ?_, ?_⟩
  · rw [div_le_one htr_pos, ← htr_d]
    exact Finset.single_le_sum (fun i _ => hd_nn i) (Finset.mem_univ j)
  · intro a b hab
    exact div_le_div_of_nonneg_right (hd_anti hab) htr_pos.le
  · dsimp [s]
    rw [← Finset.sum_div, htr_d, div_self htr_pos.ne']

/-! ### Result 11.13 × 3, Bartlett Estimator, Regression Scoring, Rotational Non-Identification -/

/-- ECON Result (11.13 mean and variance of idealized Bartlett factor estimator).
Idealized Bartlett weighted-least-squares factor estimator
`F̂_B = (Λ' Ψ⁻¹ Λ)⁻¹ Λ' Ψ⁻¹ X` for `X = Λ F + u` with full-column-rank `Λ` (`rank Λ = r`) and
`Ψ > 0`:
(1) `(Λ' Ψ⁻¹ Λ).PosDef` and exact error representation `F̂_B = F + (Λ' Ψ⁻¹ Λ)⁻¹ Λ' Ψ⁻¹ u`.
(2) Under the regular conditional distribution `condDistrib u F P` with `P[u | σ(F)] = 0` and
`P[u u' | σ(F)] = Ψ` a.s. (`u ∈ L²(P)`), for `(P.map F)`-a.e. factor value `f`,
`∫ ε, F̂_B(f, ε) ∂condDistrib u F P f = f` and its conditional covariance matrix equals `(Λ' Ψ⁻¹ Λ)⁻¹`.
(3) Gauss-Markov BLUE optimality: for EVERY conditionally unbiased linear estimator `C *ᵥ X`
(`C * Λ = 1`), `(Λ' Ψ⁻¹ Λ)⁻¹ ≤ C * Ψ * Cᵀ` in Loewner order. -/
theorem result_11_13_mean_variance_idealized_bartlett
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ} {Λ : Matrix (Fin k) (Fin r) ℝ} (hrank : Λ.rank = r)
    {Ψ : Matrix (Fin k) (Fin k) ℝ} (hΨ : Ψ.PosDef)
    {F : Ω → Fin r → ℝ} {u : Ω → Fin k → ℝ}
    (hF_meas : Measurable F) (hu_meas : Measurable u)
    (hu_L2 : ∀ j : Fin k, MemLp (fun ω => u ω j) 2 P)
    (hce_zero : ∀ j : Fin k,
      P[fun ω => u ω j | MeasurableSpace.comap F inferInstance] =ᵐ[P] 0)
    (hce_cov : ∀ i j : Fin k,
      P[fun ω => u ω i * u ω j | MeasurableSpace.comap F inferInstance] =ᵐ[P] fun _ => Ψ i j) :
    let Gamma := Λᵀ * Ψ⁻¹ * Λ
    let W_B := Gamma⁻¹ * Λᵀ * Ψ⁻¹
    let X : Ω → Fin k → ℝ := fun ω => Λ *ᵥ F ω + u ω
    let Fhat_B : Ω → Fin r → ℝ := fun ω => W_B *ᵥ X ω
    let fhatFn : (Fin r → ℝ) → (Fin k → ℝ) → Fin r → ℝ := fun f ε => W_B *ᵥ (Λ *ᵥ f + ε)
    Gamma.PosDef ∧
      (∀ ω : Ω, Fhat_B ω = F ω + W_B *ᵥ u ω) ∧
      (∀ᵐ f ∂(P.map F),
        (∫ ε, fhatFn f ε ∂(condDistrib u F P f)) = f ∧
        ∀ a b : Fin r,
          cov[fun ε => fhatFn f ε a, fun ε => fhatFn f ε b; condDistrib u F P f] =
            Gamma⁻¹ a b) ∧
      (∀ C : Matrix (Fin r) (Fin k) ℝ, C * Λ = 1 → Gamma⁻¹ ≤ C * Ψ * Cᵀ) := by
  intro Gamma W_B X Fhat_B fhatFn
  have hinj : Function.Injective Λ.mulVecLin := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Λ.mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    have hrange : Module.finrank ℝ (LinearMap.range Λ.mulVecLin) = Λ.rank := rfl
    rw [hrange, hrank] at hnull
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hGamma_pd : Gamma.PosDef := by
    simpa [Gamma, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hΨ.inv.conjTranspose_mul_mul_same hinj
  have hdGamma : IsUnit Gamma.det := (Matrix.isUnit_iff_isUnit_det _).mp hGamma_pd.isUnit
  have hdΨ : IsUnit Ψ.det := (Matrix.isUnit_iff_isUnit_det _).mp hΨ.isUnit
  have hWB_Λ : W_B * Λ = 1 := by
    dsimp [W_B]
    calc Gamma⁻¹ * Λᵀ * Ψ⁻¹ * Λ
      _ = Gamma⁻¹ * Gamma := by dsimp [Gamma]; simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ hdGamma
  have herr_rep : ∀ (f : Fin r → ℝ) (ε : Fin k → ℝ),
      W_B *ᵥ (Λ *ᵥ f + ε) = f + W_B *ᵥ ε := by
    intro f ε
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hWB_Λ, Matrix.one_mulVec]
  -- Conditional moments under condDistrib u F P f
  have hcd_L2 : ∀ j : Fin k, ∀ᵐ f ∂(P.map F),
      Integrable (fun ε : Fin k → ℝ => ε j) (condDistrib u F P f) ∧
        Integrable (fun ε : Fin k → ℝ => (ε j) ^ 2) (condDistrib u F P f) := by
    intro j
    let p1 : (Fin r → ℝ) × (Fin k → ℝ) → ℝ := fun z => z.2 j
    let p2 : (Fin r → ℝ) × (Fin k → ℝ) → ℝ := fun z => (z.2 j) ^ 2
    have hp1 : Measurable p1 := (measurable_pi_apply j).comp measurable_snd
    have hp2 : Measurable p2 := hp1.pow_const 2
    have hm1 : Integrable p1 (P.map fun ω => (F ω, u ω)) :=
      (integrable_map_measure hp1.aestronglyMeasurable
        (hF_meas.prodMk hu_meas).aemeasurable).mpr ((hu_L2 j).integrable one_le_two)
    have hm2 : Integrable p2 (P.map fun ω => (F ω, u ω)) :=
      (integrable_map_measure hp2.aestronglyMeasurable
        (hF_meas.prodMk hu_meas).aemeasurable).mpr (hu_L2 j).integrable_sq
    filter_upwards [hm1.condDistrib_ae_map hF_meas.aemeasurable hu_meas.aemeasurable,
      hm2.condDistrib_ae_map hF_meas.aemeasurable hu_meas.aemeasurable] with f h1 h2
    exact ⟨h1, h2⟩
  have hcd_mean0 : ∀ j : Fin k, ∀ᵐ f ∂(P.map F),
      (∫ ε, ε j ∂(condDistrib u F P f)) = 0 := by
    intro j
    have hb := condExp_ae_eq_integral_condDistrib hF_meas hu_meas.aemeasurable
      (measurable_pi_apply j).stronglyMeasurable ((hu_L2 j).integrable one_le_two)
    have haeP : ∀ᵐ ω ∂P, (∫ ε, ε j ∂(condDistrib u F P (F ω))) = 0 := by
      filter_upwards [hb.symm, hce_zero j] with ω h1 h2
      exact h1.trans h2
    let p1 : (Fin r → ℝ) × (Fin k → ℝ) → ℝ := fun z => z.2 j
    have hp1 : Measurable p1 := (measurable_pi_apply j).comp measurable_snd
    have hm : Measurable (fun f : Fin r → ℝ => ∫ ε, p1 (f, ε) ∂(condDistrib u F P f)) :=
      (StronglyMeasurable.integral_condDistrib (X := F) (Y := u) (μ := P)
        hp1.stronglyMeasurable).measurable
    exact (ae_map_iff hF_meas.aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr haeP
  have hcd_cov : ∀ i j : Fin k, ∀ᵐ f ∂(P.map F),
      (∫ ε, ε i * ε j ∂(condDistrib u F P f)) = Ψ i j := by
    intro i j
    have hb := condExp_ae_eq_integral_condDistrib hF_meas hu_meas.aemeasurable
      (((measurable_pi_apply i).mul (measurable_pi_apply j)).stronglyMeasurable)
      ((hu_L2 i).integrable_mul (hu_L2 j))
    have haeP : ∀ᵐ ω ∂P, (∫ ε, ε i * ε j ∂(condDistrib u F P (F ω))) = Ψ i j := by
      filter_upwards [hb.symm, hce_cov i j] with ω h1 h2
      exact h1.trans h2
    let pij : (Fin r → ℝ) × (Fin k → ℝ) → ℝ := fun z => z.2 i * z.2 j
    have hpij : Measurable pij :=
      ((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply j).comp measurable_snd)
    have hm : Measurable (fun f : Fin r → ℝ => ∫ ε, pij (f, ε) ∂(condDistrib u F P f)) :=
      (StronglyMeasurable.integral_condDistrib (X := F) (Y := u) (μ := P)
        hpij.stronglyMeasurable).measurable
    exact (ae_map_iff hF_meas.aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr haeP
  have hΨsym : Ψᵀ = Ψ := hΨ.isHermitian.isSymm.eq
  have hΨinvsym : (Ψ⁻¹)ᵀ = Ψ⁻¹ := by rw [Matrix.transpose_nonsing_inv, hΨsym]
  have hGammasym : Gammaᵀ = Gamma := hGamma_pd.isHermitian.isSymm.eq
  have hGammainvsym : (Gamma⁻¹)ᵀ = Gamma⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGammasym]
  have hWB_Ψ_WBT : W_B * Ψ * W_Bᵀ = Gamma⁻¹ := by
    dsimp [W_B]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΨinvsym,
      hGammainvsym]
    calc Gamma⁻¹ * Λᵀ * Ψ⁻¹ * Ψ * (Ψ⁻¹ * (Λ * Gamma⁻¹))
      _ = Gamma⁻¹ * Λᵀ * (Ψ⁻¹ * Ψ) * Ψ⁻¹ * Λ * Gamma⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Gamma⁻¹ * (Λᵀ * Ψ⁻¹ * Λ) * Gamma⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdΨ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Gamma⁻¹ := by change Gamma⁻¹ * Gamma * Gamma⁻¹ = _; rw [Matrix.nonsing_inv_mul _ hdGamma, Matrix.one_mul]
  have hcond_props : ∀ᵐ f ∂(P.map F),
      (∫ ε, fhatFn f ε ∂(condDistrib u F P f)) = f ∧
      ∀ a b : Fin r,
        cov[fun ε => fhatFn f ε a, fun ε => fhatFn f ε b; condDistrib u F P f] =
          Gamma⁻¹ a b := by
    filter_upwards [ae_all_iff.mpr hcd_L2, ae_all_iff.mpr hcd_mean0,
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hcd_cov i)] with f hint hmean0 hprod
    let Qf := condDistrib u F P f
    have hL2_Qf : ∀ j : Fin k, MemLp (fun ε : Fin k → ℝ => ε j) 2 Qf := fun j =>
      (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).mpr (hint j).2
    have hcoord : ∀ a : Fin r, (fun ε => fhatFn f ε a) =
        fun ε => f a + ∑ j : Fin k, W_B a j * ε j := fun a => by
      ext ε; dsimp [fhatFn]; rw [herr_rep f ε]; simp [Matrix.mulVec, dotProduct]
    have hexp : (∫ ε, fhatFn f ε ∂Qf) = f := by
      have hint_vec : Integrable (fhatFn f) Qf := Integrable.of_eval fun a => by
        rw [hcoord a]
        exact (integrable_const (f a)).add
          (integrable_finsetSum Finset.univ fun j _ => ((hint j).1).const_mul _)
      ext a
      have heval : (∫ ε, fhatFn f ε ∂Qf) a = ∫ ε, fhatFn f ε a ∂Qf :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) a).integral_comp_comm
          hint_vec).symm
      rw [heval, hcoord a, integral_add (integrable_const _)
        (integrable_finsetSum Finset.univ fun j _ => ((hint j).1).const_mul _),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun j _ => ((hint j).1).const_mul _]
      have hz : ∑ j : Fin k, ∫ ε, W_B a j * ε j ∂Qf = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, hmean0 j, mul_zero]
      rw [hz, add_zero]
    refine ⟨hexp, fun a b => ?_⟩
    rw [hcoord a, hcoord b, covariance_const_add_left, covariance_const_add_right,
      covariance_fun_sum_fun_sum
        (fun i => (hL2_Qf i).const_mul (W_B a i))
        (fun j => (hL2_Qf j).const_mul (W_B b j)),
      ← hWB_Ψ_WBT]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      dsimp only [Qf]
      rw [covariance, hmean0 j, hmean0 i]
      simp only [sub_zero]
      rw [hprod j i]; ring
    · exact integrable_finsetSum Finset.univ fun _ _ => ((hint _).1).const_mul _
    · exact integrable_finsetSum Finset.univ fun _ _ => ((hint _).1).const_mul _
  -- Gauss-Markov BLUE dominance: C * Λ = 1 → Gamma⁻¹ ≤ C * Ψ * Cᵀ
  refine ⟨hGamma_pd, fun ω => herr_rep (F ω) (u ω), hcond_props, fun C hCΛ => ?_⟩
  rw [Matrix.le_iff]
  let D : Matrix (Fin r) (Fin k) ℝ := C - W_B
  have hDΛ : D * Λ = 0 := by dsimp [D]; rw [Matrix.sub_mul, hCΛ, hWB_Λ, sub_self]
  have hD_orth : D * Ψ * W_Bᵀ = 0 := by
    dsimp [W_B]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΨinvsym,
      hGammainvsym]
    calc D * Ψ * (Ψ⁻¹ * (Λ * Gamma⁻¹))
      _ = D * (Ψ * Ψ⁻¹) * Λ * Gamma⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (D * Λ) * Gamma⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdΨ, Matrix.mul_one]
      _ = 0 := by rw [hDΛ, Matrix.zero_mul]
  have hW_orth : W_B * Ψ * Dᵀ = 0 := by
    have ht := congr_arg Matrix.transpose hD_orth
    rw [Matrix.transpose_mul (D * Ψ) W_Bᵀ, Matrix.transpose_mul D Ψ,
      Matrix.transpose_transpose, hΨsym, Matrix.transpose_zero] at ht
    simpa only [Matrix.mul_assoc] using ht
  have hdecomp : C * Ψ * Cᵀ - Gamma⁻¹ = D * Ψ * Dᵀ := by
    have hC : C = W_B + D := by dsimp [D]; abel
    have hexp : (W_B + D) * Ψ * (W_B + D)ᵀ =
        W_B * Ψ * W_Bᵀ + W_B * Ψ * Dᵀ + D * Ψ * W_Bᵀ + D * Ψ * Dᵀ := by
      rw [Matrix.transpose_add, Matrix.add_mul W_B D Ψ,
        Matrix.mul_add (W_B * Ψ + D * Ψ) W_Bᵀ Dᵀ,
        Matrix.add_mul (W_B * Ψ) (D * Ψ) W_Bᵀ,
        Matrix.add_mul (W_B * Ψ) (D * Ψ) Dᵀ]
      abel
    rw [hC, hexp, hWB_Ψ_WBT, hW_orth, hD_orth, add_zero, add_zero, add_sub_cancel_left]
  rw [hdecomp]
  simpa [conjTranspose_eq_transpose_of_trivial] using hΨ.posSemidef.mul_mul_conjTranspose_same D

/-- ECON Result (11.13 bias and MSE of idealized regression scoring estimator).
Idealized Thomson regression-scoring factor estimator `F* = Λ' Σ⁻¹ X` where `Σ = Λ Λ' + Ψ` and
`Ψ > 0`:
(1) `Σ.PosDef`, push-through identity `Λ' Σ⁻¹ = (I_r + Λ' Ψ⁻¹ Λ)⁻¹ Λ' Ψ⁻¹` (reusing StatLean
`condMeanMatrix_factorScores_standardized`), and Woodbury identity
`I_r - Λ' Σ⁻¹ Λ = (I_r + Λ' Ψ⁻¹ Λ)⁻¹`.
(2) Conditional bias given `F` under `P[u | σ(F)] = 0`:
`P[F*_a | σ(F)] = ((I_r + Λ' Ψ⁻¹ Λ)⁻¹ (Λ' Ψ⁻¹ Λ) *ᵥ F)_a = (F - (I_r + Λ' Ψ⁻¹ Λ)⁻¹ *ᵥ F)_a`.
(3) Exact unconditional MSE matrix under `𝔼[F F'] = I_r`, `𝔼[u u'] = Ψ`, `𝔼[F u'] = 0`:
`matExpect P (fun ω => vecMulVec (F* ω - F ω) (F* ω - F ω)) = I_r - Λ' Σ⁻¹ Λ = (I_r + Λ' Ψ⁻¹ Λ)⁻¹`.
(4) Strict Loewner MSE dominance over Bartlett when `rank Λ = r`:
`((Λ' Ψ⁻¹ Λ)⁻¹ - (I_r + Λ' Ψ⁻¹ Λ)⁻¹).PosDef`. -/
theorem result_11_13_bias_mse_idealized_regression
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ} (Λ : Matrix (Fin k) (Fin r) ℝ)
    {Ψ : Matrix (Fin k) (Fin k) ℝ} (hΨ : Ψ.PosDef) :
    let SigmaMat : Matrix (Fin k) (Fin k) ℝ := Λ * Λᵀ + Ψ
    let Gamma : Matrix (Fin r) (Fin r) ℝ := Λᵀ * Ψ⁻¹ * Λ
    SigmaMat.PosDef ∧
      Λᵀ * SigmaMat⁻¹ = (1 + Gamma)⁻¹ * Λᵀ * Ψ⁻¹ ∧
      (1 : Matrix (Fin r) (Fin r) ℝ) - Λᵀ * SigmaMat⁻¹ * Λ = (1 + Gamma)⁻¹ ∧
      (∀ {F : Ω → Fin r → ℝ} {u : Ω → Fin k → ℝ},
        Measurable F →
        (∀ b : Fin r, Integrable (fun ω => F ω b) P) →
        (∀ j : Fin k, Integrable (fun ω => u ω j) P) →
        (∀ j : Fin k,
          P[fun ω => u ω j | MeasurableSpace.comap F inferInstance] =ᵐ[P] 0) →
        ∀ a : Fin r,
          P[fun ω => ((Λᵀ * SigmaMat⁻¹) *ᵥ (Λ *ᵥ F ω + u ω)) a |
              MeasurableSpace.comap F inferInstance] =ᵐ[P]
            fun ω => F ω a - ((1 + Gamma)⁻¹ *ᵥ F ω) a) ∧
      (∀ {F : Ω → Fin r → ℝ} {u : Ω → Fin k → ℝ},
        (∀ a : Fin r, MemLp (fun ω => F ω a) 2 P) →
        (∀ j : Fin k, MemLp (fun ω => u ω j) 2 P) →
        matExpect P (fun ω => Matrix.vecMulVec (F ω) (F ω)) = 1 →
        matExpect P (fun ω => Matrix.vecMulVec (u ω) (u ω)) = Ψ →
        (∀ (a : Fin r) (j : Fin k), ∫ ω, F ω a * u ω j ∂P = 0) →
        let Fstar : Ω → Fin r → ℝ := fun ω => (Λᵀ * SigmaMat⁻¹) *ᵥ (Λ *ᵥ F ω + u ω)
        matExpect P (fun ω => Matrix.vecMulVec (Fstar ω - F ω) (Fstar ω - F ω)) =
          (1 : Matrix (Fin r) (Fin r) ℝ) - Λᵀ * SigmaMat⁻¹ * Λ ∧
        matExpect P (fun ω => Matrix.vecMulVec (Fstar ω - F ω) (Fstar ω - F ω)) =
          (1 + Gamma)⁻¹) ∧
      (Λ.rank = r → (Gamma⁻¹ - (1 + Gamma)⁻¹).PosDef) := by
  intro SigmaMat Gamma
  have hLLT_psd : (Λ * Λᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose Λ
  have hSig_pd : SigmaMat.PosDef := by
    dsimp [SigmaMat]; rw [add_comm]; exact hΨ.add_posSemidef hLLT_psd
  let fp : StatLean.StatisticalModels.FactorModels.FactorParams k r := ⟨0, Λ, 1, Ψ⟩
  have hfp_std : StatLean.StatisticalModels.FactorModels.IsStandardized fp := rfl
  have hpush_raw :=
    StatLean.StatisticalModels.FactorModels.condMeanMatrix_factorScores_standardized fp hfp_std hΨ
  have hfcov_eq : StatLean.StatisticalModels.FactorModels.factorCovariance fp = SigmaMat := by
    simp [StatLean.StatisticalModels.FactorModels.factorCovariance, fp, SigmaMat]
  have hgam_eq : StatLean.StatisticalModels.FactorModels.gammaMatrix fp = Gamma := rfl
  rw [hfcov_eq, hgam_eq] at hpush_raw
  have hGamma_psd : Gamma.PosSemidef := by
    simpa [Gamma, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hΨ.inv.posSemidef.conjTranspose_mul_mul_same Λ
  have h1G_pd : (1 + Gamma).PosDef := Matrix.PosDef.one.add_posSemidef hGamma_psd
  have hd1G : IsUnit (1 + Gamma).det := (Matrix.isUnit_iff_isUnit_det _).mp h1G_pd.isUnit
  have hWoodbury : (1 : Matrix (Fin r) (Fin r) ℝ) - Λᵀ * SigmaMat⁻¹ * Λ = (1 + Gamma)⁻¹ := by
    rw [hpush_raw]
    calc (1 : Matrix (Fin r) (Fin r) ℝ) - (1 + Gamma)⁻¹ * Λᵀ * Ψ⁻¹ * Λ
      _ = (1 + Gamma)⁻¹ * (1 + Gamma) - (1 + Gamma)⁻¹ * Gamma := by
        rw [Matrix.nonsing_inv_mul _ hd1G]
        dsimp [Gamma]; simp only [Matrix.mul_assoc]
      _ = (1 + Gamma)⁻¹ * ((1 + Gamma) - Gamma) := (Matrix.mul_sub _ _ _).symm
      _ = (1 + Gamma)⁻¹ := by rw [add_sub_cancel_right, Matrix.mul_one]
  refine ⟨hSig_pd, hpush_raw, hWoodbury, ?_, ?_, ?_⟩
  · -- (2) Conditional expectation given F
    intro F u hF_meas hF_int hu_int hce0 a
    let C_R : Matrix (Fin r) (Fin k) ℝ := Λᵀ * SigmaMat⁻¹
    have hCR_Λ : C_R * Λ = 1 - (1 + Gamma)⁻¹ := by
      dsimp [C_R]; rw [← hWoodbury]; abel
    let gF : Ω → ℝ := fun ω => F ω a - ((1 + Gamma)⁻¹ *ᵥ F ω) a
    let gu : Ω → ℝ := fun ω => ∑ j : Fin k, C_R a j * u ω j
    have hpt : (fun ω => (C_R *ᵥ (Λ *ᵥ F ω + u ω)) a) = gF + gu := by
      ext ω
      dsimp [gF, gu]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCR_Λ, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp [Matrix.mulVec, dotProduct]
    have hgF_sm : StronglyMeasurable[MeasurableSpace.comap F inferInstance] gF := by
      let fn_a : (Fin r → ℝ) → ℝ := fun f => f a - ((1 + Gamma)⁻¹ *ᵥ f) a
      have hfn_m : Measurable fn_a :=
        (measurable_pi_apply a).sub (Finset.measurable_sum Finset.univ fun b _ =>
          (measurable_pi_apply b).const_mul _)
      exact hfn_m.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
    have hgF_int : Integrable gF P := by
      have heq : gF = fun ω => F ω a - ∑ b : Fin r, (1 + Gamma)⁻¹ a b * F ω b := by
        ext ω; simp [gF, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (hF_int a).sub (integrable_finsetSum Finset.univ fun b _ => (hF_int b).const_mul _)
    have hgF_ce : P[gF | MeasurableSpace.comap F inferInstance] =ᵐ[P] gF :=
      (ae_eq_condExp_of_forall_setIntegral_eq hF_meas.comap_le hgF_int
        (fun _ _ _ => hgF_int.integrableOn) (fun _ _ _ => rfl) hgF_sm.aestronglyMeasurable).symm
    have hgu_int : Integrable gu P :=
      integrable_finsetSum Finset.univ fun j _ => (hu_int j).const_mul _
    have hgu_ce0 : P[gu | MeasurableSpace.comap F inferInstance] =ᵐ[P] 0 := by
      have hgu_eq : gu = ∑ j : Fin k, fun ω => C_R a j * u ω j := by ext ω; simp [gu]
      rw [hgu_eq]
      have hsum_ce := condExp_finsetSum (μ := P) (m := MeasurableSpace.comap F inferInstance)
        (s := (Finset.univ : Finset (Fin k)))
        (f := fun j ω => C_R a j * u ω j)
        (fun j _ => (hu_int j).const_mul _)
      have hterm0 : ∀ j : Fin k,
          P[fun ω => C_R a j * u ω j | MeasurableSpace.comap F inferInstance] =ᵐ[P] 0 := fun j => by
        filter_upwards [condExp_smul (C_R a j) (fun ω => u ω j)
          (MeasurableSpace.comap F inferInstance), hce0 j] with ω h1 h2
        rw [Pi.zero_apply] at h2 ⊢
        exact h1.trans (by simp [Pi.smul_apply, h2])
      filter_upwards [hsum_ce, ae_all_iff.mpr hterm0] with ω hs ht
      rw [hs, Finset.sum_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ => by simpa [Pi.zero_apply] using ht j
    rw [hpt]
    filter_upwards [condExp_add hgF_int hgu_int (MeasurableSpace.comap F inferInstance),
      hgF_ce, hgu_ce0] with ω hadd h1 h2
    simp [gF, Pi.add_apply, hadd, h1, h2]
  · -- (3) Unconditional MSE matrix = I_r - Λ' Σ⁻¹ Λ = (I_r + Gamma)⁻¹
    intro F u hF_L2 hu_L2 hFF hUU hFu_orth Fstar
    let C_R : Matrix (Fin r) (Fin k) ℝ := Λᵀ * SigmaMat⁻¹
    have hSig_sym : SigmaMatᵀ = SigmaMat := hSig_pd.isHermitian.isSymm.eq
    have hSiginv_sym : (SigmaMat⁻¹)ᵀ = SigmaMat⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSig_sym]
    have hdSig : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det _).mp hSig_pd.isUnit
    -- Express Fstar ω - F ω = (C_R * Λ - 1) *ᵥ F ω + C_R *ᵥ u ω
    let M_F : Matrix (Fin r) (Fin r) ℝ := C_R * Λ - 1
    have hdiff : ∀ ω : Ω, Fstar ω - F ω = M_F *ᵥ F ω + C_R *ᵥ u ω := by
      intro ω
      dsimp [Fstar, C_R, M_F]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    have hmse_alg : matExpect P (fun ω => Matrix.vecMulVec (Fstar ω - F ω) (Fstar ω - F ω)) =
        M_F * M_Fᵀ + C_R * Ψ * C_Rᵀ := by
      ext a b
      simp only [matExpect, Matrix.of_apply, Matrix.vecMulVec_apply, hdiff, Pi.add_apply,
        Matrix.mulVec, dotProduct]
      -- Expand product of two finite linear combinations and integrate term-by-term
      have hlin_eq : ∀ ω : Ω,
          ((∑ c : Fin r, M_F a c * F ω c) + ∑ i : Fin k, C_R a i * u ω i) *
            ((∑ d : Fin r, M_F b d * F ω d) + ∑ j : Fin k, C_R b j * u ω j) =
          (∑ c : Fin r, ∑ d : Fin r, (M_F a c * M_F b d) * (F ω c * F ω d)) +
            (∑ c : Fin r, ∑ j : Fin k, (M_F a c * C_R b j) * (F ω c * u ω j)) +
            (∑ d : Fin r, ∑ i : Fin k, (C_R a i * M_F b d) * (F ω d * u ω i)) +
            (∑ i : Fin k, ∑ j : Fin k, (C_R a i * C_R b j) * (u ω i * u ω j)) := by
        intro ω
        have p1 : (∑ c, M_F a c * F ω c) * (∑ d, M_F b d * F ω d) =
            ∑ c, ∑ d, (M_F a c * M_F b d) * (F ω c * F ω d) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
        have p2 : (∑ c, M_F a c * F ω c) * (∑ j, C_R b j * u ω j) =
            ∑ c, ∑ j, (M_F a c * C_R b j) * (F ω c * u ω j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        have p3 : (∑ i, C_R a i * u ω i) * (∑ d, M_F b d * F ω d) =
            ∑ d, ∑ i, (C_R a i * M_F b d) * (F ω d * u ω i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        have p4 : (∑ i, C_R a i * u ω i) * (∑ j, C_R b j * u ω j) =
            ∑ i, ∑ j, (C_R a i * C_R b j) * (u ω i * u ω j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [add_mul, mul_add, mul_add, p1, p2, p3, p4]; ring
      simp_rw [hlin_eq]
      have i1 : Integrable (fun ω => ∑ c : Fin r, ∑ d : Fin r,
          (M_F a c * M_F b d) * (F ω c * F ω d)) P :=
        integrable_finsetSum Finset.univ fun c _ =>
          integrable_finsetSum Finset.univ fun d _ =>
            ((hF_L2 c).integrable_mul (hF_L2 d)).const_mul _
      have i2 : Integrable (fun ω => ∑ c : Fin r, ∑ j : Fin k,
          (M_F a c * C_R b j) * (F ω c * u ω j)) P :=
        integrable_finsetSum Finset.univ fun c _ =>
          integrable_finsetSum Finset.univ fun j _ =>
            ((hF_L2 c).integrable_mul (hu_L2 j)).const_mul _
      have i3 : Integrable (fun ω => ∑ d : Fin r, ∑ i : Fin k,
          (C_R a i * M_F b d) * (F ω d * u ω i)) P :=
        integrable_finsetSum Finset.univ fun d _ =>
          integrable_finsetSum Finset.univ fun i _ =>
            ((hF_L2 d).integrable_mul (hu_L2 i)).const_mul _
      have i4 : Integrable (fun ω => ∑ i : Fin k, ∑ j : Fin k,
          (C_R a i * C_R b j) * (u ω i * u ω j)) P :=
        integrable_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ =>
            ((hu_L2 i).integrable_mul (hu_L2 j)).const_mul _
      rw [integral_add4 i1 i2 i3 i4]
      have v2 : (∫ ω, ∑ c : Fin r, ∑ j : Fin k, (M_F a c * C_R b j) * (F ω c * u ω j) ∂P) = 0 := by
        rw [rrr_integral_sum fun c =>
          integrable_finsetSum Finset.univ fun j _ =>
            (memLp2_integrable_mul_fn (hF_L2 c) (hu_L2 j)).const_mul _]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [rrr_integral_sum fun j =>
          (memLp2_integrable_mul_fn (hF_L2 c) (hu_L2 j)).const_mul _]
        exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, hFu_orth c j, mul_zero]
      have v3 : (∫ ω, ∑ d : Fin r, ∑ i : Fin k, (C_R a i * M_F b d) * (F ω d * u ω i) ∂P) = 0 := by
        rw [rrr_integral_sum fun d =>
          integrable_finsetSum Finset.univ fun i _ =>
            (memLp2_integrable_mul_fn (hF_L2 d) (hu_L2 i)).const_mul _]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [rrr_integral_sum fun i =>
          (memLp2_integrable_mul_fn (hF_L2 d) (hu_L2 i)).const_mul _]
        exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hFu_orth d i, mul_zero]
      have v1 : (∫ ω, ∑ c : Fin r, ∑ d : Fin r, (M_F a c * M_F b d) * (F ω c * F ω d) ∂P) =
          (M_F * M_Fᵀ) a b := by
        rw [rrr_integral_sum fun c =>
          integrable_finsetSum Finset.univ fun d _ =>
            (memLp2_integrable_mul_fn (hF_L2 c) (hF_L2 d)).const_mul _]
        have hFF_entry : ∀ c d : Fin r, ∫ ω, F ω c * F ω d ∂P = (1 : Matrix (Fin r) (Fin r) ℝ) c d := by
          intro c d
          have hc := congrArg (fun M => M c d) hFF
          simpa [matExpect, Matrix.vecMulVec_apply] using hc
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [rrr_integral_sum fun d =>
          (memLp2_integrable_mul_fn (hF_L2 c) (hF_L2 d)).const_mul _]
        simp_rw [integral_const_mul, hFF_entry, Matrix.one_apply]
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; simp [hdc.symm]
        · intro h0; exact absurd (Finset.mem_univ c) h0
      have v4 : (∫ ω, ∑ i : Fin k, ∑ j : Fin k, (C_R a i * C_R b j) * (u ω i * u ω j) ∂P) =
          (C_R * Ψ * C_Rᵀ) a b := by
        rw [rrr_integral_sum fun i =>
          integrable_finsetSum Finset.univ fun j _ =>
            (memLp2_integrable_mul_fn (hu_L2 i) (hu_L2 j)).const_mul _]
        have hUU_entry : ∀ i j : Fin k, ∫ ω, u ω i * u ω j ∂P = Ψ i j := by
          intro i j
          have hc := congrArg (fun M => M i j) hUU
          simpa [matExpect, Matrix.vecMulVec_apply] using hc
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rrr_integral_sum fun j =>
          (memLp2_integrable_mul_fn (hu_L2 i) (hu_L2 j)).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, hUU_entry i j]; ring
      rw [v1, v2, v3, v4, add_zero, add_zero, Matrix.add_apply]
    -- Simplify M_F * M_Fᵀ + C_R * Ψ * C_Rᵀ = 1 - Λᵀ * SigmaMat⁻¹ * Λ
    have hsimp_mse : M_F * M_Fᵀ + C_R * Ψ * C_Rᵀ =
        (1 : Matrix (Fin r) (Fin r) ℝ) - Λᵀ * SigmaMat⁻¹ * Λ := by
      have hM_sym : M_Fᵀ = M_F := by
        dsimp [M_F, C_R]
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hSiginv_sym, Matrix.mul_assoc]
      have hΨ_eq : Ψ = SigmaMat - Λ * Λᵀ := by dsimp [SigmaMat]; abel
      rw [hM_sym, hΨ_eq]
      dsimp [M_F, C_R]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      have h1 : Λᵀ * SigmaMat⁻¹ * SigmaMat * (SigmaMat⁻¹ * Λ) = Λᵀ * SigmaMat⁻¹ * Λ := by
        calc Λᵀ * SigmaMat⁻¹ * SigmaMat * (SigmaMat⁻¹ * Λ)
          _ = Λᵀ * (SigmaMat⁻¹ * SigmaMat) * SigmaMat⁻¹ * Λ := by simp only [Matrix.mul_assoc]
          _ = Λᵀ * SigmaMat⁻¹ * Λ := by rw [Matrix.nonsing_inv_mul _ hdSig, Matrix.mul_one]
      have h2 : Λᵀ * SigmaMat⁻¹ * (Λ * Λᵀ) * (SigmaMat⁻¹ * Λ) =
          (Λᵀ * SigmaMat⁻¹ * Λ) * (Λᵀ * SigmaMat⁻¹ * Λ) := by simp only [Matrix.mul_assoc]
      have hCR_T : (Λᵀ * SigmaMat⁻¹)ᵀ = SigmaMat⁻¹ * Λ := by
        rw [Matrix.transpose_mul, hSiginv_sym, Matrix.transpose_transpose]
      rw [hCR_T, h1, h2]
      abel
    rw [hmse_alg, hsimp_mse]
    exact ⟨rfl, hWoodbury⟩
  · -- (4) Strict Loewner dominance: (Gamma⁻¹ - (1 + Gamma)⁻¹).PosDef when rank Λ = r
    intro hrank
    have hinj : Function.Injective Λ.mulVecLin := by
      have hnull := LinearMap.finrank_range_add_finrank_ker Λ.mulVecLin
      rw [Module.finrank_fin_fun] at hnull
      have hrange : Module.finrank ℝ (LinearMap.range Λ.mulVecLin) = Λ.rank := rfl
      rw [hrange, hrank] at hnull
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
    have hGamma_pd : Gamma.PosDef := by
      simpa [Gamma, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hΨ.inv.conjTranspose_mul_mul_same hinj
    obtain ⟨U, gam, _, hUtU, hUUt, hG_spec, _, _⟩ :=
      AppA.ordered_spectral_decomposition hGamma_pd.isHermitian.isSymm
    have hgam_pos : ∀ a : Fin r, 0 < gam a := by
      intro a
      let va : Fin r → ℝ := U *ᵥ Pi.single a 1
      have hva_ne : va ≠ 0 := by
        intro h0
        have h1 : (Uᵀ *ᵥ va) a = 0 := by rw [h0, Matrix.mulVec_zero]; rfl
        rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      have hp := hGamma_pd.dotProduct_mulVec_pos hva_ne
      have hUtva : Uᵀ *ᵥ va = Pi.single a 1 := by
        dsimp [va]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      have hquad : va ⬝ᵥ (Gamma *ᵥ va) = gam a := by
        rw [hG_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtva,
          Matrix.diagonal_mulVec_single, mul_one]
        have hps : Pi.single a (gam a) = gam a • Pi.single a (1 : ℝ) := by
          ext b; simp [Pi.single_apply, mul_ite]
        rw [hps, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have hvv : va ⬝ᵥ (U *ᵥ Pi.single a 1) = 1 := by
          have hc := congr_fun (congr_fun hUtU a) a
          simpa [va, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
        rw [hvv, mul_one]
      simpa [star_trivial, hquad] using hp
    have hGinv_spec : Gamma⁻¹ = U * Matrix.diagonal (fun a => (gam a)⁻¹) * Uᵀ := by
      apply Matrix.inv_eq_right_inv
      calc Gamma * (U * Matrix.diagonal (fun a => (gam a)⁻¹) * Uᵀ)
        _ = (U * Matrix.diagonal gam * Uᵀ) * (U * Matrix.diagonal (fun a => (gam a)⁻¹) * Uᵀ) := by
          rw [← hG_spec]
        _ = U * (Matrix.diagonal gam * (Uᵀ * U) * Matrix.diagonal (fun a => (gam a)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal gam * Matrix.diagonal (fun a => (gam a)⁻¹)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
        _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd1 : Matrix.diagonal (fun a => gam a * (gam a)⁻¹) = 1 := by
            ext a b; by_cases h : a = b
            · subst h; simp [(hgam_pos a).ne']
            · simp [h]
          rw [hd1, Matrix.mul_one, hUUt]
    have h1Ginv_spec : (1 + Gamma)⁻¹ = U * Matrix.diagonal (fun a => (1 + gam a)⁻¹) * Uᵀ := by
      apply Matrix.inv_eq_right_inv
      have h1G_eq : 1 + Gamma = U * Matrix.diagonal (fun a => 1 + gam a) * Uᵀ := by
        have hd : (1 : Matrix (Fin r) (Fin r) ℝ) + Matrix.diagonal gam =
            Matrix.diagonal (fun a => 1 + gam a) := by
          ext a b; by_cases h : a = b <;> simp [h]
        calc 1 + Gamma = U * 1 * Uᵀ + U * Matrix.diagonal gam * Uᵀ := by
              rw [Matrix.mul_one, hUUt, ← hG_spec]
          _ = U * (1 + Matrix.diagonal gam) * Uᵀ := by rw [Matrix.mul_add, Matrix.add_mul]
          _ = U * Matrix.diagonal (fun a => 1 + gam a) * Uᵀ := by rw [hd]
      calc (1 + Gamma) * (U * Matrix.diagonal (fun a => (1 + gam a)⁻¹) * Uᵀ)
        _ = U * (Matrix.diagonal (fun a => 1 + gam a) * (Uᵀ * U) *
              Matrix.diagonal (fun a => (1 + gam a)⁻¹)) * Uᵀ := by
          rw [h1G_eq]; simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hd1 : Matrix.diagonal (fun a => (1 + gam a) * (1 + gam a)⁻¹) = 1 := by
            ext a b; by_cases h : a = b
            · subst h; simp [(by linarith [hgam_pos a] : 1 + gam a ≠ 0)]
            · simp [h]
          rw [hd1, Matrix.mul_one, hUUt]
    have hdiff_spec : Gamma⁻¹ - (1 + Gamma)⁻¹ =
        U * Matrix.diagonal (fun a => (gam a)⁻¹ - (1 + gam a)⁻¹) * Uᵀ := by
      rw [hGinv_spec, h1Ginv_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hdiff_spec, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    · simp only [star_trivial]
      let y : Fin r → ℝ := Uᵀ *ᵥ v
      have hy_ne : y ≠ 0 := by
        intro hy0; apply hv
        calc v = (U * Uᵀ) *ᵥ v := by rw [hUUt, Matrix.one_mulVec]
          _ = U *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hy0, Matrix.mulVec_zero]
      have hquad : v ⬝ᵥ ((U * Matrix.diagonal (fun a => (gam a)⁻¹ - (1 + gam a)⁻¹) * Uᵀ) *ᵥ v) =
          ∑ a : Fin r, ((gam a)⁻¹ - (1 + gam a)⁻¹) * (y a) ^ 2 := by
        rw [Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec v U (Matrix.diagonal (fun a => (gam a)⁻¹ - (1 + gam a)⁻¹) * Uᵀ),
          dotProduct_comm, mulVec_dotProduct_eq_transpose U _ v,
          ← Matrix.mulVec_mulVec v (Matrix.diagonal (fun a => (gam a)⁻¹ - (1 + gam a)⁻¹)) Uᵀ,
          dotProduct_comm]
        change y ⬝ᵥ (Matrix.diagonal _ *ᵥ y) = _
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hquad]
      obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hy_ne
      have hpos_coef : ∀ a : Fin r, 0 < (gam a)⁻¹ - (1 + gam a)⁻¹ := fun a =>
        sub_pos.mpr (inv_strictAnti₀ (hgam_pos a) (by linarith))
      exact Finset.sum_pos' (fun a _ => mul_nonneg (hpos_coef a).le (sq_nonneg _))
        ⟨a₀, Finset.mem_univ a₀, mul_pos (hpos_coef a₀) (sq_pos_of_ne_zero ha₀)⟩

/-- ECON Result (11.13 rotational non-identification of factor loadings and factors).
Rotational indeterminacy of factor models (reusing StatLean `loadingModel_mul_orthogonal` and
`not_identifiable_loadingModel`):
(1) Observation invariance: for every invertible `G : Matrix (Fin r) (Fin r) ℝ`,
`(Λ * G) *ᵥ (G⁻¹ *ᵥ f) = Λ *ᵥ f`.
(2) Covariance and factor-normalization invariance: for every orthogonal `G` (`G * Gᵀ = 1`),
`(Λ * G) * (Λ * G)ᵀ + Ψ = Λ * Λᵀ + Ψ`, `(Gᵀ *ᵥ f) (Gᵀ *ᵥ f)' = Gᵀ (f f') G`, and in the Gaussian
factor model `loadingModel k r μ Ψ (Λ * G) = loadingModel k r μ Ψ Λ`.
(3) Non-identifiability: whenever `0 < k`, `0 < r`, and `Ψ.PosSemidef`,
`¬ StatLean.PointEstimation.Identifiable (StatLean.StatisticalModels.FactorModels.loadingModel k r μ Ψ)`. -/
theorem result_11_13_rotational_non_identification_factor {k r : ℕ}
    (Λ : Matrix (Fin k) (Fin r) ℝ) (Ψ : Matrix (Fin k) (Fin k) ℝ) :
    (∀ (G : Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ),
      IsUnit G → (Λ * G) *ᵥ (G⁻¹ *ᵥ f) = Λ *ᵥ f) ∧
    (∀ (G : Matrix (Fin r) (Fin r) ℝ), G * Gᵀ = 1 →
      (Λ * G) * (Λ * G)ᵀ + Ψ = Λ * Λᵀ + Ψ ∧
      (∀ (μ : EuclideanSpace ℝ (Fin k)), Ψ.PosSemidef →
        StatLean.StatisticalModels.FactorModels.loadingModel k r μ Ψ (Λ * G) =
          StatLean.StatisticalModels.FactorModels.loadingModel k r μ Ψ Λ)) ∧
    (0 < k → 0 < r → Ψ.PosSemidef → ∀ (μ : EuclideanSpace ℝ (Fin k)),
      ¬ StatLean.PointEstimation.Identifiable
          (StatLean.StatisticalModels.FactorModels.loadingModel k r μ Ψ)) := by
  refine ⟨fun G f hG => ?_, fun G hGGT => ?_, fun hk hr hΨ μ =>
    StatLean.StatisticalModels.FactorModels.not_identifiable_loadingModel μ hΨ hk hr⟩
  · have hdG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdG, Matrix.mul_one]
  · refine ⟨?_, fun μ hΨ =>
      StatLean.StatisticalModels.FactorModels.loadingModel_mul_orthogonal μ hΨ Λ hGGT⟩
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc (Λ * G) Gᵀ Λᵀ,
      Matrix.mul_assoc Λ G Gᵀ, hGGT, Matrix.mul_one]

/-- ECON Result (11.13 rotational non-identification of factor loadings and factors).
Rotation preserves the observation, the factor normalization and the orthogonality of factors and errors:
for orthogonal `G` (`G Gᵀ = I_r`) and `F, u ∈ L²(P)`, the rotated pair `(Λ G, F* = Gᵀ F)` satisfies
`(Λ G) F* = Λ F` pointwise, `𝔼[F* F*'] = I_r` whenever `𝔼[F F'] = I_r`, and `𝔼[F* u'] = 0`
whenever `𝔼[F u'] = 0`. -/
theorem result_11_13_rotational_non_identification_factor_normalization
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k r : ℕ}
    (Λ : Matrix (Fin k) (Fin r) ℝ) {G : Matrix (Fin r) (Fin r) ℝ} (hG : G * Gᵀ = 1)
    {F : Ω → Fin r → ℝ} {u : Ω → Fin k → ℝ}
    (hF : ∀ a : Fin r, MemLp (fun ω => F ω a) 2 P) (hu : ∀ j : Fin k, MemLp (fun ω => u ω j) 2 P)
    (hFF : matExpect P (fun ω => Matrix.vecMulVec (F ω) (F ω)) = 1)
    (hFu : matExpect P (fun ω => Matrix.vecMulVec (F ω) (u ω)) = 0) :
    (∀ ω, (Λ * G) *ᵥ (Gᵀ *ᵥ F ω) = Λ *ᵥ F ω) ∧
    matExpect P (fun ω => Matrix.vecMulVec (Gᵀ *ᵥ F ω) (Gᵀ *ᵥ F ω)) = 1 ∧
    matExpect P (fun ω => Matrix.vecMulVec (Gᵀ *ᵥ F ω) (u ω)) = 0 := by
  have hGtG : Gᵀ * G = 1 := mul_eq_one_comm.mp hG
  have hFFij : ∀ i j : Fin r, ∫ ω, F ω i * F ω j ∂P = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
    intro i j
    have h := congr_fun (congr_fun hFF i) j
    simpa [matExpect, Matrix.vecMulVec_apply] using h
  have hFuij : ∀ (i : Fin r) (j : Fin k), ∫ ω, F ω i * u ω j ∂P = 0 := by
    intro i j
    have h := congr_fun (congr_fun hFu i) j
    simpa [matExpect, Matrix.vecMulVec_apply] using h
  refine ⟨fun ω => ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hG, Matrix.mul_one]
  · ext a b
    simp only [matExpect, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    have hfun : (fun ω => (∑ i, G i a * F ω i) * (∑ j, G j b * F ω j)) =
        fun ω => ∑ i, ∑ j, (G i a * G j b) * (F ω i * F ω j) := by
      ext ω; rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hint2 : ∀ i j : Fin r, Integrable (fun ω => (G i a * G j b) * (F ω i * F ω j)) P :=
      fun i j => ((hF i).integrable_mul (hF j)).const_mul _
    rw [hfun, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hint2 i j]
    rw [Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ fun j _ => hint2 i j]
    simp_rw [integral_const_mul, hFFij]
    have hGG : ∑ i, G i a * G i b = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
      rw [← hGtG]; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← hGG]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply]
  · ext a j
    simp only [matExpect, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.zero_apply]
    have hfun : (fun ω => (∑ i, G i a * F ω i) * u ω j) =
        fun ω => ∑ i, G i a * (F ω i * u ω j) := by
      ext ω; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hint3 : ∀ i : Fin r, Integrable (fun ω => G i a * (F ω i * u ω j)) P :=
      fun i => ((hF i).integrable_mul (hu j)).const_mul _
    rw [hfun, integral_finsetSum Finset.univ fun i _ => hint3 i]
    simp [integral_const_mul, hFuij]

/-! ### Theorem 11.9, Least Squares Estimator of the Factor Model -/

/-- ECON Theorem 11.9.
Least Squares Principal-Components Estimator of the Factor Model (`0 < n`, `1 ≤ r ≤ k`):
Given data `X : Fin n → Fin k → ℝ` and sample second-moment matrix
`Σ̂ = n⁻¹ ∑_{i : Fin n} X_i X_i'`, there exist ordered eigenvalues `d̂_1 ≥ ... ≥ d̂_k ≥ 0` and
orthogonal eigenvectors `Ĥ` (`Ĥᵀ Ĥ = I_k`, `Σ̂ = Ĥ diag(d̂) Ĥᵀ`) such that when `d̂_r > 0`:
setting `Ĥ_r = Ĥ_{·, 1:r}`, `D̂_r = diag(d̂_1, ..., d̂_r)`, `Λ̂ = Ĥ_r D̂_r^{1/2}`, and
`F̂_i = D̂_r^{-1/2} Ĥ_r' X_i`:
(1) `n⁻¹ ∑_i F̂_i F̂_i' = I_r` and `Λ̂' Λ̂ = D̂_r`.
(2) `n⁻¹ ∑_i ‖X_i - Λ̂ F̂_i‖₂² = tr(Σ̂) - ∑_{j < r} d̂_j = ∑_{j : Fin (k - r)} d̂_{r + j}`.
(3) Global optimality: for EVERY `Λ : Matrix (Fin k) (Fin r) ℝ` and EVERY `F : Fin n → Fin r → ℝ`
satisfying `n⁻¹ ∑_i F_i F_i' = I_r`,
`n⁻¹ ∑_i ‖X_i - Λ̂ F̂_i‖₂² ≤ n⁻¹ ∑_i ‖X_i - Λ F_i‖₂²`.
(4) Uniqueness up to orthogonal rotation `O(r)` under eigengap (`r = k ∨ d̂_{r+1} < d̂_r`): any
global minimizer `(Λ, F)` with `n⁻¹ ∑_i F_i F_i' = I_r` satisfies `Λ Λ' = Λ̂ Λ̂'` and
`∃ G : Matrix (Fin r) (Fin r) ℝ, Gᵀ * G = 1 ∧ Λ = Λ̂ * G`. -/
theorem theorem_11_9 {n k r : ℕ} (hn : 0 < n) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (X : Fin n → Fin k → ℝ) :
    let SigHat : Matrix (Fin k) (Fin k) ℝ :=
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i)
    ∃ (d : Fin k → ℝ) (H : Matrix (Fin k) (Fin k) ℝ),
      Antitone d ∧ (∀ i : Fin k, 0 ≤ d i) ∧
      Hᵀ * H = 1 ∧ H * Hᵀ = 1 ∧ SigHat = H * Matrix.diagonal d * Hᵀ ∧
      (0 < d ⟨r - 1, by omega⟩ →
        let H_r : Matrix (Fin k) (Fin r) ℝ := H.submatrix id (Fin.castLE hrk)
        let d_r : Fin r → ℝ := fun j => d (Fin.castLE hrk j)
        let Lam_hat : Matrix (Fin k) (Fin r) ℝ :=
          H_r * Matrix.diagonal (fun j => Real.sqrt (d_r j))
        let F_hat : Fin n → Fin r → ℝ :=
          fun i => (Matrix.diagonal (fun j => (Real.sqrt (d_r j))⁻¹) * H_rᵀ) *ᵥ X i
        let obj : Matrix (Fin k) (Fin r) ℝ → (Fin n → Fin r → ℝ) → ℝ :=
          fun Λ F => (n : ℝ)⁻¹ * ∑ i : Fin n,
            (X i - Λ *ᵥ F i) ⬝ᵥ (X i - Λ *ᵥ F i)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F_hat i) (F_hat i) = 1) ∧
        Lam_hatᵀ * Lam_hat = Matrix.diagonal d_r ∧
        obj Lam_hat F_hat = SigHat.trace - ∑ j : Fin r, d_r j ∧
        obj Lam_hat F_hat = (∑ j : Fin (k - r), d ⟨r + j.1, by omega⟩) ∧
        (∀ (Λ : Matrix (Fin k) (Fin r) ℝ) (F : Fin n → Fin r → ℝ),
          ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F i) (F i) = 1) →
          obj Lam_hat F_hat ≤ obj Λ F) ∧
        ((∀ (hr_lt : r < k), d ⟨r, hr_lt⟩ < d ⟨r - 1, by omega⟩) →
          ∀ (Λ : Matrix (Fin k) (Fin r) ℝ) (F : Fin n → Fin r → ℝ),
            ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F i) (F i) = 1) →
            obj Λ F = obj Lam_hat F_hat →
            Λ * Λᵀ = Lam_hat * Lam_hatᵀ ∧
              ∃ G : Matrix (Fin r) (Fin r) ℝ, Gᵀ * G = 1 ∧ Λ = Lam_hat * G)) := by
  intro SigHat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hSig_sym : SigHat.IsSymm := by
    ext a b
    simp [SigHat, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  have hSig_psd : SigHat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial], fun v => ?_⟩
    simp only [star_trivial, SigHat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sum_mulVec, dotProduct_sum]
    refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ => ?_)
    have h1 : v ⬝ᵥ (Matrix.vecMulVec (X i) (X i) *ᵥ v) = (X i ⬝ᵥ v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1]; exact sq_nonneg _
  obtain ⟨d, H, hd_anti, hHtH, hspec, _, _, _, _, htr_orth, _, hXt_props, _⟩ :=
    AppA.result_A_15_quadratic_form_trace_extrema hr1 hrk hSig_sym
  have hHHt : H * Hᵀ = 1 := by
    have hd : IsUnit H.det := by
      have h1 : Hᵀ.det * H.det = 1 := by rw [← Matrix.det_mul, hHtH, Matrix.det_one]
      rw [Matrix.det_transpose] at h1
      exact Ne.isUnit fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have hinv : H⁻¹ = Hᵀ := Matrix.inv_eq_left_inv hHtH
    rw [← hinv, Matrix.mul_nonsing_inv H hd]
  have hd_nn : ∀ i : Fin k, 0 ≤ d i := by
    intro i
    let hi : Fin k → ℝ := fun a => H a i
    have hHthi : Hᵀ *ᵥ hi = Pi.single i 1 := by
      ext b; have hc := congr_fun (congr_fun hHtH b) i
      simpa [hi, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Pi.single_apply] using hc
    have hquad : hi ⬝ᵥ (SigHat *ᵥ hi) = d i := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHthi,
        Matrix.diagonal_mulVec_single, mul_one]
      have hps : Pi.single i (d i) = d i • Pi.single i (1 : ℝ) := by
        ext b; simp [Pi.single_apply, mul_ite]
      rw [hps, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hvv : hi ⬝ᵥ (H *ᵥ Pi.single i 1) = 1 := by
        have hc := congr_fun (congr_fun hHtH i) i
        simpa [hi, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
      rw [hvv, mul_one]
    rw [← hquad]
    simpa [star_trivial] using hSig_psd.dotProduct_mulVec_nonneg hi
  refine ⟨d, H, hd_anti, hd_nn, hHtH, hHHt, hspec, fun hdr_pos => ?_⟩
  intro H_r d_r Lam_hat F_hat obj
  have hdr_pos_all : ∀ j : Fin r, 0 < d_r j := fun j =>
    lt_of_lt_of_le hdr_pos
      (hd_anti (show Fin.castLE hrk j ≤ ⟨r - 1, by omega⟩ by rw [Fin.le_def]; dsimp; omega))
  have hHrTHr : H_rᵀ * H_r = 1 := hXt_props.1
  have hHrSigHr : H_rᵀ * SigHat * H_r = Matrix.diagonal d_r := by
    rw [hspec]
    have hHTHr : Hᵀ * H_r = Matrix.of fun (i : Fin k) (j : Fin r) =>
        if i = Fin.castLE hrk j then 1 else 0 := by
      ext i j
      have hc := congr_fun (congr_fun hHtH i) (Fin.castLE hrk j)
      simpa [H_r, Matrix.mul_apply, Matrix.one_apply] using hc
    have h1 : H_rᵀ * (H * Matrix.diagonal d * Hᵀ) * H_r =
        (Hᵀ * H_r)ᵀ * Matrix.diagonal d * (Hᵀ * H_r) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [h1, hHTHr]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (Fin.castLE hrk j₂)]
    · rw [Finset.sum_eq_single (Fin.castLE hrk j₁)]
      · by_cases h12 : j₁ = j₂
        · subst h12; simp [d_r]
        · have hne : Fin.castLE hrk j₁ ≠ Fin.castLE hrk j₂ :=
            fun hc => h12 ((Fin.castLE_injective hrk) hc)
          simp [h12, hne]
      · intro a _ ha; simp [ha]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro b _ hb; simp [hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  -- (1) Normalization of F_hat and Lam_hat
  let Dsqrt : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => Real.sqrt (d_r j))
  let DinvSqrt : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => (Real.sqrt (d_r j))⁻¹)
  have hD_mul : Dsqrt * DinvSqrt = 1 := by
    dsimp [Dsqrt, DinvSqrt]
    rw [Matrix.diagonal_mul_diagonal]
    ext j₁ j₂; by_cases h : j₁ = j₂
    · subst h; simp [(Real.sqrt_pos.mpr (hdr_pos_all j₁)).ne']
    · simp [h]
  have hD_mul' : DinvSqrt * Dsqrt = 1 := by
    dsimp [Dsqrt, DinvSqrt]
    rw [Matrix.diagonal_mul_diagonal]
    ext j₁ j₂; by_cases h : j₁ = j₂
    · subst h; simp [(Real.sqrt_pos.mpr (hdr_pos_all j₁)).ne']
    · simp [h]
  have hD_sq : Dsqrt * Dsqrt = Matrix.diagonal d_r := by
    dsimp [Dsqrt]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j; exact Real.mul_self_sqrt (hdr_pos_all j).le
  have hFhat_norm : ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F_hat i) (F_hat i)) = 1 := by
    have houter : ∀ (A : Matrix (Fin r) (Fin k) ℝ) (x : Fin k → ℝ),
        Matrix.vecMulVec (A *ᵥ x) (A *ᵥ x) = A * Matrix.vecMulVec x x * Aᵀ := by
      intro A x; ext a b
      simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
    have h1 : ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F_hat i) (F_hat i)) =
        (DinvSqrt * H_rᵀ) * SigHat * (DinvSqrt * H_rᵀ)ᵀ := by
      change ((n : ℝ)⁻¹ • ∑ i : Fin n,
        Matrix.vecMulVec ((DinvSqrt * H_rᵀ) *ᵥ X i) ((DinvSqrt * H_rᵀ) *ᵥ X i)) =
        (DinvSqrt * H_rᵀ) * ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i)) *
          (DinvSqrt * H_rᵀ)ᵀ
      simp_rw [houter (DinvSqrt * H_rᵀ)]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, Matrix.mul_smul]
    rw [h1, Matrix.transpose_mul, Matrix.transpose_transpose,
      show DinvSqrtᵀ = DinvSqrt from Matrix.diagonal_transpose _]
    calc DinvSqrt * H_rᵀ * SigHat * (H_r * DinvSqrt)
      _ = DinvSqrt * (H_rᵀ * SigHat * H_r) * DinvSqrt := by simp only [Matrix.mul_assoc]
      _ = DinvSqrt * (Dsqrt * Dsqrt) * DinvSqrt := by rw [hHrSigHr, ← hD_sq]
      _ = (DinvSqrt * Dsqrt) * (Dsqrt * DinvSqrt) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul', hD_mul, Matrix.mul_one]
  have hLam_gram : Lam_hatᵀ * Lam_hat = Matrix.diagonal d_r := by
    dsimp [Lam_hat]
    calc (H_r * Dsqrt)ᵀ * (H_r * Dsqrt)
      _ = Dsqrtᵀ * (H_rᵀ * H_r) * Dsqrt := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d_r := by
        rw [hHrTHr, Matrix.mul_one, show Dsqrtᵀ = Dsqrt from Matrix.diagonal_transpose _, hD_sq]
  -- Algebraic identity for obj Λ F whenever n⁻¹ ∑ F_i F_i' = 1:
  -- obj Λ F = tr(SigHat) - ‖B_XF‖_F^2 + ‖Λ - B_XF‖_F^2 where B_XF = n⁻¹ ∑ X_i F_i'
  have hobj_decomp : ∀ (Λ : Matrix (Fin k) (Fin r) ℝ) (F : Fin n → Fin r → ℝ),
      ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F i) (F i) = 1) →
      let B_XF : Matrix (Fin k) (Fin r) ℝ :=
        (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (F i)
      obj Λ F = SigHat.trace - ‖B_XF‖ ^ 2 + ‖Λ - B_XF‖ ^ 2 := by
    intro Λ F hFF B_XF
    -- Express each term as a matrix trace
    have hpt : ∀ i : Fin n,
        (X i - Λ *ᵥ F i) ⬝ᵥ (X i - Λ *ᵥ F i) =
          (Matrix.vecMulVec (X i) (X i)).trace -
            2 * (Λᵀ * Matrix.vecMulVec (X i) (F i)).trace +
            (Λᵀ * Λ * Matrix.vecMulVec (F i) (F i)).trace := by
      intro i
      have t1 : X i ⬝ᵥ X i = (Matrix.vecMulVec (X i) (X i)).trace := by
        simp [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
      have t2 : X i ⬝ᵥ (Λ *ᵥ F i) = (Λᵀ * Matrix.vecMulVec (X i) (F i)).trace := by
        simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
      have t3 : (Λ *ᵥ F i) ⬝ᵥ (Λ *ᵥ F i) = (Λᵀ * Λ * Matrix.vecMulVec (F i) (F i)).trace := by
        rw [mulVec_dotProduct_eq_transpose Λ (F i) _, Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.vecMulVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_comm (Λ *ᵥ F i) (X i), t1, t2, t3]
      ring
    have hsum_obj : obj Λ F =
        SigHat.trace - 2 * (Λᵀ * B_XF).trace + (Λᵀ * Λ).trace := by
      dsimp [obj]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have s1 : (n : ℝ)⁻¹ * ∑ i : Fin n, (Matrix.vecMulVec (X i) (X i)).trace = SigHat.trace := by
        dsimp [SigHat]; rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      have s2 : (n : ℝ)⁻¹ * ∑ i : Fin n, (Λᵀ * Matrix.vecMulVec (X i) (F i)).trace =
          (Λᵀ * B_XF).trace := by
        dsimp [B_XF]; rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
          smul_eq_mul]
      have s3 : (n : ℝ)⁻¹ * ∑ i : Fin n, (Λᵀ * Λ * Matrix.vecMulVec (F i) (F i)).trace =
          (Λᵀ * Λ).trace := by
        have hm : (n : ℝ)⁻¹ • ∑ i : Fin n, (Λᵀ * Λ * Matrix.vecMulVec (F i) (F i)) = Λᵀ * Λ := by
          rw [← Matrix.mul_sum, ← Matrix.mul_smul, hFF, Matrix.mul_one]
        have ht := congr_arg Matrix.trace hm
        rwa [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul] at ht
      linarith [s1, s2, s3]
    have hfrob_diff : ‖Λ - B_XF‖ ^ 2 = (Λᵀ * Λ).trace - 2 * (Λᵀ * B_XF).trace + ‖B_XF‖ ^ 2 := by
      rw [frob_norm_sq_eq_trace (Λ - B_XF), frob_norm_sq_eq_trace B_XF,
        Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      have hsym_tr : (B_XFᵀ * Λ).trace = (Λᵀ * B_XF).trace := by
        rw [← Matrix.trace_transpose (B_XFᵀ * Λ), Matrix.transpose_mul, Matrix.transpose_transpose]
      linarith [hsym_tr]
    linarith [hsum_obj, hfrob_diff]
  -- Evaluate obj at (Lam_hat, F_hat): here B_XF = Lam_hat.
  have hBXF_hat : ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (F_hat i)) = Lam_hat := by
    have houter_r : ∀ (x : Fin k → ℝ) (A : Matrix (Fin r) (Fin k) ℝ),
        Matrix.vecMulVec x (A *ᵥ x) = Matrix.vecMulVec x x * Aᵀ := by
      intro x A; ext a j
      simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    change ((n : ℝ)⁻¹ • ∑ i : Fin n,
      Matrix.vecMulVec (X i) ((DinvSqrt * H_rᵀ) *ᵥ X i)) = Lam_hat
    simp_rw [houter_r _ (DinvSqrt * H_rᵀ)]
    rw [← Matrix.sum_mul, ← Matrix.smul_mul]
    change SigHat * (DinvSqrt * H_rᵀ)ᵀ = Lam_hat
    rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      show DinvSqrtᵀ = DinvSqrt from Matrix.diagonal_transpose _]
    have hSigHr : SigHat * H_r = H_r * Matrix.diagonal d_r := by
      have hSigH : SigHat * H = H * Matrix.diagonal d := by
        rw [hspec, Matrix.mul_assoc, hHtH, Matrix.mul_one]
      ext a j
      rw [mat_mul_diag_apply]
      have hc : (SigHat * H) a (Fin.castLE hrk j) =
          (H * Matrix.diagonal d) a (Fin.castLE hrk j) :=
        congrArg (fun M => M a (Fin.castLE hrk j)) hSigH
      rwa [mat_mul_diag_apply] at hc
    calc SigHat * (H_r * DinvSqrt)
      _ = (SigHat * H_r) * DinvSqrt := (Matrix.mul_assoc _ _ _).symm
      _ = H_r * (Dsqrt * Dsqrt) * DinvSqrt := by rw [hSigHr, ← hD_sq]
      _ = H_r * Dsqrt * (Dsqrt * DinvSqrt) := by simp only [Matrix.mul_assoc]
      _ = Lam_hat := by rw [hD_mul, Matrix.mul_one]
  have hobj_hat : obj Lam_hat F_hat = SigHat.trace - ∑ j : Fin r, d_r j := by
    have hd1 := hobj_decomp Lam_hat F_hat hFhat_norm
    dsimp only at hd1
    rw [hBXF_hat, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
      frob_norm_sq_eq_trace Lam_hat, hLam_gram, Matrix.trace_diagonal] at hd1
    exact hd1
  have htr_split : SigHat.trace - ∑ j : Fin r, d_r j =
      ∑ j : Fin (k - r), d ⟨r + j.1, by omega⟩ := by
    have htr_all : SigHat.trace = ∑ i : Fin k, d i := by
      rw [hspec, Matrix.trace_mul_comm (H * Matrix.diagonal d) Hᵀ, ← Matrix.mul_assoc,
        hHtH, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr_all]
    let S_top : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r)
    let S_bot : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => r ≤ i.1)
    have hdisj : Disjoint S_top S_bot := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : S_top ∪ S_bot = Finset.univ := by
      ext i; simp [S_top, S_bot, lt_or_ge i.1 r]
    have htop : (∑ i ∈ S_top, d i) = ∑ j : Fin r, d_r j := by
      have himg : S_top = Finset.univ.map ⟨Fin.castLE hrk, Fin.castLE_injective hrk⟩ := by
        ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
      rw [himg, Finset.sum_map]; rfl
    have hbot : (∑ i ∈ S_bot, d i) = ∑ j : Fin (k - r), d ⟨r + j.1, by omega⟩ := by
      let embB : Fin (k - r) ↪ Fin k :=
        ⟨fun j => ⟨r + j.1, by omega⟩, fun j₁ j₂ h => by ext; have := Fin.mk.inj h; omega⟩
      have himg : S_bot = Finset.univ.map embB := by
        ext i; simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨fun hi => ⟨⟨i.1 - r, by omega⟩, by ext; change r + (i.1 - r) = i.1; omega⟩, ?_⟩
        rintro ⟨j, rfl⟩; change r ≤ r + j.1; omega
      rw [himg, Finset.sum_map]; rfl
    rw [← hunion, Finset.sum_union hdisj, htop, hbot, add_sub_cancel_left]
  -- Key Loewner bound: for any F with n⁻¹ ∑ F_i F_i' = 1, B_XF * B_XFᵀ ≤ SigHat.
  have hBXF_loewner : ∀ F : Fin n → Fin r → ℝ,
      ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F i) (F i) = 1) →
      let B_XF : Matrix (Fin k) (Fin r) ℝ :=
        (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (F i)
      (SigHat - B_XF * B_XFᵀ).PosSemidef := by
    intro F hFF B_XF
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        hSig_sym.eq, Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
      -- Set c := B_XFᵀ *ᵥ v ∈ ℝ^r. Then n⁻¹ ∑_i (X_i ⬝ᵥ v - F_i ⬝ᵥ c)^2 ≥ 0.
      let c : Fin r → ℝ := B_XFᵀ *ᵥ v
      have hXF_c : (n : ℝ)⁻¹ * (∑ i : Fin n, (X i ⬝ᵥ v) * (F i ⬝ᵥ c)) = c ⬝ᵥ c := by
        have h1 : (n : ℝ)⁻¹ * (∑ i : Fin n, (X i ⬝ᵥ v) * (F i ⬝ᵥ c)) =
            (B_XFᵀ *ᵥ v) ⬝ᵥ c := by
          simp only [B_XF, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.smul_apply,
            Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        exact h1
      have hFF_c : (n : ℝ)⁻¹ * (∑ i : Fin n, (F i ⬝ᵥ c) ^ 2) = c ⬝ᵥ c := by
        have h1 : (n : ℝ)⁻¹ * (∑ i : Fin n, (F i ⬝ᵥ c) ^ 2) =
            c ⬝ᵥ (((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F i) (F i)) *ᵥ c) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.sum_apply,
            Matrix.vecMulVec_apply, smul_eq_mul, sq, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [h1, hFF, Matrix.one_mulVec]
      have hXX_v : (n : ℝ)⁻¹ * (∑ i : Fin n, (X i ⬝ᵥ v) ^ 2) = v ⬝ᵥ (SigHat *ᵥ v) := by
        simp only [SigHat, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hBB_v : v ⬝ᵥ ((B_XF * B_XFᵀ) *ᵥ v) = c ⬝ᵥ c := by
        dsimp [c]
        rw [← Matrix.mulVec_mulVec v B_XF B_XFᵀ, dotProduct_comm,
          mulVec_dotProduct_eq_transpose B_XF (B_XFᵀ *ᵥ v) v]
      have hsq_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ⬝ᵥ v - F i ⬝ᵥ c) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hexp_sq : (n : ℝ)⁻¹ * (∑ i : Fin n, (X i ⬝ᵥ v - F i ⬝ᵥ c) ^ 2) =
          v ⬝ᵥ (SigHat *ᵥ v) - v ⬝ᵥ ((B_XF * B_XFᵀ) *ᵥ v) := by
        have hs : (∑ i : Fin n, (X i ⬝ᵥ v - F i ⬝ᵥ c) ^ 2) =
            (∑ i : Fin n, (X i ⬝ᵥ v) ^ 2) - 2 * (∑ i : Fin n, (X i ⬝ᵥ v) * (F i ⬝ᵥ c)) +
              (∑ i : Fin n, (F i ⬝ᵥ c) ^ 2) := by
          have hp : ∀ i : Fin n, (X i ⬝ᵥ v - F i ⬝ᵥ c) ^ 2 =
              (X i ⬝ᵥ v) ^ 2 - 2 * ((X i ⬝ᵥ v) * (F i ⬝ᵥ c)) + (F i ⬝ᵥ c) ^ 2 :=
            fun _ => by ring
          simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hs, mul_add, mul_sub, show (n : ℝ)⁻¹ * (2 * ∑ i, (X i ⬝ᵥ v) * (F i ⬝ᵥ c)) =
          2 * ((n : ℝ)⁻¹ * ∑ i, (X i ⬝ᵥ v) * (F i ⬝ᵥ c)) by ring,
          hXX_v, hXF_c, hFF_c, hBB_v]
        ring
      linarith
  -- (3) Global optimality
  have hglobal : ∀ (Λ : Matrix (Fin k) (Fin r) ℝ) (F : Fin n → Fin r → ℝ),
      ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (F i) (F i) = 1) →
      obj Lam_hat F_hat ≤ obj Λ F := by
    intro Λ F hFF
    let B_XF : Matrix (Fin k) (Fin r) ℝ :=
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (F i)
    have hdec := hobj_decomp Λ F hFF
    dsimp only at hdec
    obtain ⟨U_r, R_r, hUr, hB_fac⟩ := exists_orthonormal_col_factor hrk B_XF
    have hfrob_B : ‖B_XF‖ ^ 2 = (U_rᵀ * (B_XF * B_XFᵀ) * U_r).trace := by
      rw [frob_norm_sq_eq_trace_transpose B_XF]
      conv_lhs => rw [hB_fac]
      rw [Matrix.transpose_mul, Matrix.trace_mul_comm (U_r * R_r) (R_rᵀ * U_rᵀ)]
      have hm : R_rᵀ * U_rᵀ * (U_r * R_r) = R_rᵀ * R_r := by
        calc R_rᵀ * U_rᵀ * (U_r * R_r)
          _ = R_rᵀ * (U_rᵀ * U_r) * R_r := by simp only [Matrix.mul_assoc]
          _ = R_rᵀ * R_r := by rw [hUr, Matrix.mul_one]
      have hm2 : U_rᵀ * (B_XF * B_XFᵀ) * U_r = R_r * R_rᵀ := by
        rw [hB_fac, Matrix.transpose_mul]
        calc U_rᵀ * (U_r * R_r * (R_rᵀ * U_rᵀ)) * U_r
          _ = (U_rᵀ * U_r) * R_r * R_rᵀ * (U_rᵀ * U_r) := by simp only [Matrix.mul_assoc]
          _ = R_r * R_rᵀ := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      rw [hm, hm2, Matrix.trace_mul_comm]
    have htr_le_Sig : (U_rᵀ * (B_XF * B_XFᵀ) * U_r).trace ≤ (U_rᵀ * SigHat * U_r).trace := by
      have hloew : (SigHat - B_XF * B_XFᵀ).PosSemidef := hBXF_loewner F hFF
      have hdiff_psd : (U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          hloew.conjTranspose_mul_mul_same U_r
      have htr_nn : 0 ≤ (U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r).trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_nonneg fun j _ => ?_
        have hq := hdiff_psd.dotProduct_mulVec_nonneg (Pi.single j 1)
        simp only [star_trivial] at hq
        rwa [quad_single_one] at hq
      have hsub_tr : (U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r).trace =
          (U_rᵀ * SigHat * U_r).trace - (U_rᵀ * (B_XF * B_XFᵀ) * U_r).trace := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
      linarith
    have hkyfan : (U_rᵀ * SigHat * U_r).trace ≤ ∑ j : Fin r, d_r j :=
      (htr_orth U_r hUr).2
    have hsq_nn : 0 ≤ ‖Λ - B_XF‖ ^ 2 := sq_nonneg _
    rw [hobj_hat, hdec]
    linarith [hfrob_B, htr_le_Sig, hkyfan, hsq_nn]
  refine ⟨hFhat_norm, hLam_gram, hobj_hat, hobj_hat.trans htr_split, hglobal, ?_⟩
  -- (4) Uniqueness up to O(r) under eigengap
  intro hGap Λ F hFF hopt
  let B_XF : Matrix (Fin k) (Fin r) ℝ :=
    (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (F i)
  have hdec := hobj_decomp Λ F hFF
  dsimp only at hdec
  obtain ⟨U_r, R_r, hUr, hB_fac⟩ := exists_orthonormal_col_factor hrk B_XF
  have hfrob_B : ‖B_XF‖ ^ 2 = (U_rᵀ * (B_XF * B_XFᵀ) * U_r).trace := by
    rw [frob_norm_sq_eq_trace_transpose B_XF]
    conv_lhs => rw [hB_fac]
    rw [Matrix.transpose_mul, Matrix.trace_mul_comm (U_r * R_r) (R_rᵀ * U_rᵀ)]
    have hm : R_rᵀ * U_rᵀ * (U_r * R_r) = R_rᵀ * R_r := by
      calc R_rᵀ * U_rᵀ * (U_r * R_r)
        _ = R_rᵀ * (U_rᵀ * U_r) * R_r := by simp only [Matrix.mul_assoc]
        _ = R_rᵀ * R_r := by rw [hUr, Matrix.mul_one]
    have hm2 : U_rᵀ * (B_XF * B_XFᵀ) * U_r = R_r * R_rᵀ := by
      rw [hB_fac, Matrix.transpose_mul]
      calc U_rᵀ * (U_r * R_r * (R_rᵀ * U_rᵀ)) * U_r
        _ = (U_rᵀ * U_r) * R_r * R_rᵀ * (U_rᵀ * U_r) := by simp only [Matrix.mul_assoc]
        _ = R_r * R_rᵀ := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
    rw [hm, hm2, Matrix.trace_mul_comm]
  have hloew : (SigHat - B_XF * B_XFᵀ).PosSemidef := hBXF_loewner F hFF
  have hdiff_psd : (U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hloew.conjTranspose_mul_mul_same U_r
  have htr_diff_nn : 0 ≤ (U_rᵀ * SigHat * U_r).trace - (U_rᵀ * (B_XF * B_XFᵀ) * U_r).trace := by
    have htr_nn : 0 ≤ (U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r).trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_nonneg fun j _ => ?_
      have hq := hdiff_psd.dotProduct_mulVec_nonneg (Pi.single j 1)
      simp only [star_trivial] at hq
      rwa [quad_single_one] at hq
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub] at htr_nn
  have hkyfan : (U_rᵀ * SigHat * U_r).trace ≤ ∑ j : Fin r, d_r j := (htr_orth U_r hUr).2
  have hsq_nn : 0 ≤ ‖Λ - B_XF‖ ^ 2 := sq_nonneg _
  -- Equality forces Λ = B_XF, tr(U_rᵀ (SigHat - B Bᵀ) U_r) = 0, AND tr(U_rᵀ SigHat U_r) = ∑ d_r.
  have hΛ_eq_B : Λ = B_XF := by
    have h0 : ‖Λ - B_XF‖ ^ 2 = 0 := by linarith [hopt, hobj_hat, hdec, hfrob_B, htr_diff_nn, hkyfan]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have htr_kyfan_eq : (U_rᵀ * SigHat * U_r).trace = ∑ j : Fin r, d_r j := by
    linarith [hopt, hobj_hat, hdec, hfrob_B, htr_diff_nn, hkyfan, hsq_nn]
  have htr_diff_zero : (U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    linarith [hopt, hobj_hat, hdec, hfrob_B, htr_kyfan_eq, hsq_nn]
  -- Step 1: eigengap + tr(U_rᵀ SigHat U_r) = ∑_{j < r} d_j forces U_r = H_r * Q_0 for Q_0 ∈ O(r).
  have hUr_span : ∃ Q0 : Matrix (Fin r) (Fin r) ℝ, Q0ᵀ * Q0 = 1 ∧ U_r = H_r * Q0 := by
    let Ym : Matrix (Fin k) (Fin r) ℝ := Hᵀ * U_r
    have hYmTYm : Ymᵀ * Ym = 1 := by
      dsimp [Ym]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc U_rᵀ * H * (Hᵀ * U_r)
        _ = U_rᵀ * (H * Hᵀ) * U_r := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hHHt, Matrix.mul_one, hUr]
    rcases Nat.eq_or_lt_of_le hrk with hrk_eq | hrk_lt
    · subst hrk_eq
      have hHr_eq : H_r = H := by ext a b; rfl
      refine ⟨Ym, hYmTYm, ?_⟩
      rw [hHr_eq]
      dsimp [Ym]
      rw [← Matrix.mul_assoc, hHHt, Matrix.one_mul]
    · -- When r < k, gap δ = d_{r-1} - d_r > 0 forces Ym_{i, j} = 0 for all i ≥ r.
      let P_Y : Matrix (Fin k) (Fin k) ℝ := Ym * Ymᵀ
      let w : Fin k → ℝ := fun i => P_Y i i
      have hw_sum_sq : ∀ i : Fin k, w i = ∑ j : Fin r, (Ym i j) ^ 2 := fun i => by
        simp [w, P_Y, Matrix.mul_apply, sq]
      have hw0 : ∀ i, 0 ≤ w i := fun i => by
        rw [hw_sum_sq i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hw1 : ∀ i, w i ≤ 1 := by
        intro i
        have hPP : P_Y * P_Y = P_Y := by
          dsimp [P_Y]
          calc Ym * Ymᵀ * (Ym * Ymᵀ) = Ym * (Ymᵀ * Ym) * Ymᵀ := by simp only [Matrix.mul_assoc]
            _ = Ym * Ymᵀ := by rw [hYmTYm, Matrix.mul_one]
        have hsq_le : (w i) ^ 2 ≤ w i := by
          have hPii : P_Y i i = ∑ b : Fin k, (P_Y i b) ^ 2 := by
            have hc := congr_fun (congr_fun hPP i) i
            have hPT : ∀ b, P_Y b i = P_Y i b := fun b => by simp [P_Y, Matrix.mul_apply, mul_comm]
            rw [← hc, Matrix.mul_apply]
            exact Finset.sum_congr rfl fun b _ => by rw [hPT b, sq]
          have hle := Finset.single_le_sum (fun b _ => sq_nonneg (P_Y i b)) (Finset.mem_univ i)
          dsimp [w]; linarith
        nlinarith
      have hw_tot : ∑ i : Fin k, w i = (r : ℝ) := by
        change P_Y.trace = (r : ℝ)
        dsimp [P_Y]; rw [Matrix.trace_mul_comm, hYmTYm, Matrix.trace_one, Fintype.card_fin]
      have htr_dw : (U_rᵀ * SigHat * U_r).trace = ∑ i : Fin k, d i * w i := by
        have h1 : U_rᵀ * SigHat * U_r = Ymᵀ * Matrix.diagonal d * Ym := by
          dsimp [Ym]; rw [hspec, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm (Ymᵀ * Matrix.diagonal d) Ym,
          ← Matrix.mul_assoc Ym Ymᵀ, Matrix.trace_mul_comm P_Y]
        simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, w]
      let S_top : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r)
      let S_bot : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => r ≤ i.1)
      have hdisj : Disjoint S_top S_bot := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hunion : S_top ∪ S_bot = Finset.univ := by
        ext i; simp [S_top, S_bot, lt_or_ge i.1 r]
      have htop_d : (∑ j : Fin r, d_r j) = ∑ i ∈ S_top, d i := by
        have himg : S_top = Finset.univ.map ⟨Fin.castLE hrk, Fin.castLE_injective hrk⟩ := by
          ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
        rw [himg, Finset.sum_map]; rfl
      have hcard_top : (S_top.card : ℝ) = (r : ℝ) := by
        have himg : S_top = Finset.univ.map ⟨Fin.castLE hrk, Fin.castLE_injective hrk⟩ := by
          ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
        rw [himg, Finset.card_map, Finset.card_fin]
      let piv : Fin k := ⟨r - 1, by omega⟩
      have hgap_ident : (∑ j : Fin r, d_r j) - (∑ i : Fin k, d i * w i) =
          (∑ i ∈ S_top, (d i - d piv) * (1 - w i)) + (∑ i ∈ S_bot, (d piv - d i) * w i) := by
        have hdw_split : ∑ i : Fin k, d i * w i =
            (∑ i ∈ S_top, d i * w i) + (∑ i ∈ S_bot, d i * w i) := by
          rw [← hunion, Finset.sum_union hdisj]
        have hw_split : (∑ i ∈ S_top, w i) + (∑ i ∈ S_bot, w i) = (r : ℝ) := by
          rw [← Finset.sum_union hdisj, hunion, hw_tot]
        rw [htop_d, hdw_split]
        have p1 : ∑ i ∈ S_top, (d i - d piv) * (1 - w i) =
            (∑ i ∈ S_top, d i) - (∑ i ∈ S_top, d i * w i) -
              d piv * ((S_top.card : ℝ) - ∑ i ∈ S_top, w i) := by
          simp_rw [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]; ring
        have p2 : ∑ i ∈ S_bot, (d piv - d i) * w i =
            d piv * (∑ i ∈ S_bot, w i) - (∑ i ∈ S_bot, d i * w i) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [p1, p2, hcard_top, ← hw_split]; ring
      have hnn1 : 0 ≤ ∑ i ∈ S_top, (d i - d piv) * (1 - w i) :=
        Finset.sum_nonneg fun i hi => mul_nonneg
          (by
            have := (Finset.mem_filter.mp hi).2
            linarith [hd_anti (show i ≤ piv by rw [Fin.le_def]; dsimp [piv]; omega)])
          (by linarith [hw1 i])
      have hbot_term_nn : ∀ i ∈ S_bot, 0 ≤ (d piv - d i) * w i := fun i hi =>
        mul_nonneg
          (by
            have := (Finset.mem_filter.mp hi).2
            linarith [hd_anti (show piv ≤ i by rw [Fin.le_def]; dsimp [piv]; omega)])
          (hw0 i)
      have hbot_sum0 : ∑ i ∈ S_bot, (d piv - d i) * w i = 0 := by
        have hnn2 := Finset.sum_nonneg hbot_term_nn
        linarith [htr_kyfan_eq, htr_dw, hgap_ident, hnn1, hnn2]
      have hw_bot0 : ∀ i : Fin k, r ≤ i.1 → ∀ j : Fin r, Ym i j = 0 := by
        intro i hi j
        have himem : i ∈ S_bot := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hbot_term_nn).mp hbot_sum0 i himem
        have hdpiv_gt : d i < d piv :=
          lt_of_le_of_lt
            (hd_anti (show (⟨r, hrk_lt⟩ : Fin k) ≤ i by rw [Fin.le_def]; exact hi))
            (hGap hrk_lt)
        have hwi0 : w i = 0 :=
          (mul_eq_zero.mp hterm0).resolve_left (sub_ne_zero.mpr hdpiv_gt.ne')
        rw [hw_sum_sq i] at hwi0
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (Ym i b)).mp hwi0 j
          (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hj0
      let Q0 : Matrix (Fin r) (Fin r) ℝ := H_rᵀ * U_r
      have hUr_eq : U_r = H_r * Q0 := by
        have hHY : H * Ym = U_r := by dsimp only [Ym]; rw [← Matrix.mul_assoc, hHHt, Matrix.one_mul]
        rw [← hHY]
        ext a j
        simp only [Matrix.mul_apply, H_r, Matrix.submatrix_apply, id_eq]
        rw [← hunion, Finset.sum_union hdisj]
        have hb0 : ∑ i ∈ S_bot, H a i * Ym i j = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hw_bot0 i (Finset.mem_filter.mp hi).2 j, mul_zero]
        have himg : S_top = Finset.univ.map ⟨Fin.castLE hrk, Fin.castLE_injective hrk⟩ := by
          ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩
        rw [hb0, add_zero, himg, Finset.sum_map]
        rfl
      have hQ0TQ0 : Q0ᵀ * Q0 = 1 := by
        calc Q0ᵀ * Q0 = (H_r * Q0)ᵀ * (H_r * Q0) := by
              rw [Matrix.transpose_mul H_r Q0, Matrix.mul_assoc,
                ← Matrix.mul_assoc H_rᵀ H_r Q0, hHrTHr, Matrix.one_mul]
          _ = 1 := by rw [← hUr_eq, hUr]
      exact ⟨Q0, hQ0TQ0, hUr_eq⟩
  obtain ⟨Q0, hQ0TQ0, hUr_eq⟩ := hUr_span
  have hQ0Q0T : Q0 * Q0ᵀ = 1 := by
    have hd : IsUnit Q0.det := by
      have h1 : Q0ᵀ.det * Q0.det = 1 := by rw [← Matrix.det_mul, hQ0TQ0, Matrix.det_one]
      rw [Matrix.det_transpose] at h1
      exact Ne.isUnit fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have hinv : Q0⁻¹ = Q0ᵀ := Matrix.inv_eq_left_inv hQ0TQ0
    rw [← hinv, Matrix.mul_nonsing_inv Q0 hd]
  -- Step 2: tr(U_rᵀ (SigHat - B_XF * B_XFᵀ) U_r) = 0 with PSD matrix => U_rᵀ (SigHat - B Bᵀ) U_r = 0.
  have hMdiff_zero : U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r = 0 := by
    obtain ⟨U_m, mu_m, _, hUm, _, hspec_m, _, _⟩ :=
      AppA.ordered_spectral_decomposition hdiff_psd.isHermitian.isSymm
    have hmu_nn : ∀ j : Fin r, 0 ≤ mu_m j := by
      intro j
      let vj : Fin r → ℝ := U_m *ᵥ Pi.single j 1
      have hUtvj : U_mᵀ *ᵥ vj = Pi.single j 1 := by
        dsimp [vj]; rw [Matrix.mulVec_mulVec, hUm, Matrix.one_mulVec]
      have hq : vj ⬝ᵥ ((U_rᵀ * (SigHat - B_XF * B_XFᵀ) * U_r) *ᵥ vj) = mu_m j := by
        rw [hspec_m, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtvj,
          Matrix.diagonal_mulVec_single, mul_one]
        have hps : Pi.single j (mu_m j) = mu_m j • Pi.single j (1 : ℝ) := by
          ext b; simp [Pi.single_apply, mul_ite]
        rw [hps, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have hvv : vj ⬝ᵥ (U_m *ᵥ Pi.single j 1) = 1 := by
          have hc := congr_fun (congr_fun hUm j) j
          simpa [vj, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
        rw [hvv, mul_one]
      rw [← hq]; simpa [star_trivial] using hdiff_psd.dotProduct_mulVec_nonneg vj
    have hsum_mu0 : ∑ j : Fin r, mu_m j = 0 := by
      rw [← htr_diff_zero, hspec_m, Matrix.trace_mul_comm (U_m * Matrix.diagonal mu_m) U_mᵀ,
        ← Matrix.mul_assoc, hUm, Matrix.one_mul, Matrix.trace_diagonal]
    have hall0 : ∀ j : Fin r, mu_m j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hmu_nn a).mp hsum_mu0 j (Finset.mem_univ j)
    rw [hspec_m, show Matrix.diagonal mu_m = 0 by ext a b; by_cases h : a = b <;> simp [h, hall0],
      Matrix.mul_zero, Matrix.zero_mul]
  -- Deduce B_XF * B_XFᵀ = Lam_hat * Lam_hatᵀ.
  have hBB_eq_LamLam : B_XF * B_XFᵀ = Lam_hat * Lam_hatᵀ := by
    have hUrUrT : U_r * U_rᵀ = H_r * H_rᵀ := by
      rw [hUr_eq, Matrix.transpose_mul, ← Matrix.mul_assoc (H_r * Q0) Q0ᵀ H_rᵀ,
        Matrix.mul_assoc H_r Q0 Q0ᵀ, hQ0Q0T, Matrix.mul_one]
    have hUrB : U_r * U_rᵀ * B_XF = B_XF := by
      conv_lhs => rw [hB_fac]
      calc U_r * U_rᵀ * (U_r * R_r)
        _ = U_r * (U_rᵀ * U_r) * R_r := by simp only [Matrix.mul_assoc]
        _ = B_XF := by rw [hUr, Matrix.mul_one, ← hB_fac]
    have h1 : U_rᵀ * (B_XF * B_XFᵀ) * U_r = U_rᵀ * SigHat * U_r := by
      have hs := sub_eq_zero.mp (by rwa [Matrix.mul_sub, Matrix.sub_mul] at hMdiff_zero)
      exact hs.symm
    calc B_XF * B_XFᵀ
      _ = (U_r * U_rᵀ * B_XF) * (U_r * U_rᵀ * B_XF)ᵀ := by rw [hUrB]
      _ = U_r * (U_rᵀ * (B_XF * B_XFᵀ) * U_r) * U_rᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      _ = U_r * (U_rᵀ * SigHat * U_r) * U_rᵀ := by rw [h1]
      _ = (H_r * Q0) * (Q0ᵀ * (H_rᵀ * SigHat * H_r) * Q0) * (Q0ᵀ * H_rᵀ) := by
        rw [hUr_eq, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = H_r * (Q0 * Q0ᵀ) * Matrix.diagonal d_r * (Q0 * Q0ᵀ) * H_rᵀ := by
        rw [hHrSigHr]; simp only [Matrix.mul_assoc]
      _ = H_r * Matrix.diagonal d_r * H_rᵀ := by
        rw [hQ0Q0T, Matrix.mul_one, Matrix.mul_one]
      _ = Lam_hat * Lam_hatᵀ := by
        change _ = (H_r * Dsqrt) * (H_r * Dsqrt)ᵀ
        rw [Matrix.transpose_mul H_r Dsqrt, show Dsqrtᵀ = Dsqrt from Matrix.diagonal_transpose _]
        calc H_r * Matrix.diagonal d_r * H_rᵀ
          _ = H_r * (Dsqrt * Dsqrt) * H_rᵀ := by rw [hD_sq]
          _ = (H_r * Dsqrt) * (Dsqrt * H_rᵀ) := by simp only [Matrix.mul_assoc]
  rw [hΛ_eq_B]
  refine ⟨hBB_eq_LamLam, ?_⟩
  -- Construct G = DinvSqrt * H_rᵀ * B_XF and verify Gᵀ * G = 1 and B_XF = Lam_hat * G.
  let G : Matrix (Fin r) (Fin r) ℝ := DinvSqrt * H_rᵀ * B_XF
  have hLamG : Lam_hat * G = B_XF := by
    change (H_r * Dsqrt) * (DinvSqrt * H_rᵀ * B_XF) = B_XF
    have hUrUrT : U_r * U_rᵀ = H_r * H_rᵀ := by
      rw [hUr_eq, Matrix.transpose_mul, ← Matrix.mul_assoc (H_r * Q0) Q0ᵀ H_rᵀ,
        Matrix.mul_assoc H_r Q0 Q0ᵀ, hQ0Q0T, Matrix.mul_one]
    have hHrHrB : H_r * H_rᵀ * B_XF = B_XF := by
      rw [← hUrUrT]
      conv_lhs => rw [hB_fac]
      calc U_r * U_rᵀ * (U_r * R_r)
        _ = U_r * (U_rᵀ * U_r) * R_r := by simp only [Matrix.mul_assoc]
        _ = B_XF := by rw [hUr, Matrix.mul_one, ← hB_fac]
    calc H_r * Dsqrt * (DinvSqrt * H_rᵀ * B_XF)
      _ = H_r * (Dsqrt * DinvSqrt) * H_rᵀ * B_XF := by simp only [Matrix.mul_assoc]
      _ = B_XF := by rw [hD_mul, Matrix.mul_one, hHrHrB]
  have hGGT : G * Gᵀ = 1 := by
    dsimp only [G]
    rw [Matrix.transpose_mul (DinvSqrt * H_rᵀ) B_XF, Matrix.transpose_mul DinvSqrt H_rᵀ,
      Matrix.transpose_transpose, show DinvSqrtᵀ = DinvSqrt from Matrix.diagonal_transpose _]
    have hLamLam : Lam_hat * Lam_hatᵀ = H_r * Matrix.diagonal d_r * H_rᵀ := by
      change (H_r * Dsqrt) * (H_r * Dsqrt)ᵀ = _
      rw [Matrix.transpose_mul H_r Dsqrt, show Dsqrtᵀ = Dsqrt from Matrix.diagonal_transpose _,
        ← hD_sq]
      simp only [Matrix.mul_assoc]
    calc DinvSqrt * H_rᵀ * B_XF * (B_XFᵀ * (H_r * DinvSqrt))
      _ = DinvSqrt * H_rᵀ * (B_XF * B_XFᵀ) * H_r * DinvSqrt := by simp only [Matrix.mul_assoc]
      _ = DinvSqrt * (H_rᵀ * H_r) * Matrix.diagonal d_r * (H_rᵀ * H_r) * DinvSqrt := by
        rw [hBB_eq_LamLam, hLamLam]; simp only [Matrix.mul_assoc]
      _ = DinvSqrt * (Dsqrt * Dsqrt) * DinvSqrt := by
        rw [hHrTHr, Matrix.mul_one, Matrix.mul_one, hD_sq]
      _ = (DinvSqrt * Dsqrt) * (Dsqrt * DinvSqrt) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul', hD_mul, Matrix.mul_one]
  have hGTG : Gᵀ * G = 1 := by
    have hd : IsUnit G.det := by
      have h1 : G.det * Gᵀ.det = 1 := by rw [← Matrix.det_mul, hGGT, Matrix.det_one]
      rw [Matrix.det_transpose] at h1
      exact Ne.isUnit fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have hinv : G⁻¹ = Gᵀ := Matrix.inv_eq_right_inv hGGT
    rw [← hinv, Matrix.nonsing_inv_mul G hd]
  exact ⟨G, hGTG, hLamG.symm⟩

/-! ### Fixed-`k` Inconsistency, `Assumption 11.1`, Large-`k` Consistency & Factor-Augmented Regression -/

/-- Deterministic Ky Fan / Davis-Kahan rank-`r` spectral projector perturbation bound:
if `SigmaMat = H * diag(d) * Hᵀ` is symmetric (`Hᵀ * H = 1`, `Antitone d`) with eigengap
`δ = d_{r-1} - d_r > 0` (`1 ≤ r < k`), and `U_hat : Matrix (Fin k) (Fin r) ℝ` has orthonormal
columns (`U_hatᵀ * U_hat = 1`) maximizing `tr(Uᵀ * SigHat * U)` (so `tr(H_rᵀ * SigHat * H_r) ≤
tr(U_hatᵀ * SigHat * U_hat)`), then:
`(d_{r-1} - d_r) * ‖U_hat * U_hatᵀ - H_r * H_rᵀ‖_F^2 ≤ 4 * r * ‖SigHat - SigmaMat‖_F`. -/
private lemma rank_r_projector_perturbation {k r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r < k)
    {SigmaMat SigHat H : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hHtH : Hᵀ * H = 1) (hd_anti : Antitone d)
    (hspec : SigmaMat = H * Matrix.diagonal d * Hᵀ)
    {U_hat : Matrix (Fin k) (Fin r) ℝ} (hUhat : U_hatᵀ * U_hat = 1)
    (hmax : ((H.submatrix id (Fin.castLE hr_lt.le))ᵀ * SigHat *
        H.submatrix id (Fin.castLE hr_lt.le)).trace ≤ (U_hatᵀ * SigHat * U_hat).trace) :
    let H_r := H.submatrix id (Fin.castLE hr_lt.le)
    (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ‖U_hat * U_hatᵀ - H_r * H_rᵀ‖ ^ 2 ≤
      4 * (r : ℝ) * ‖SigHat - SigmaMat‖ := by
  intro H_r
  have hHHt : H * Hᵀ = 1 := by
    have hd : IsUnit H.det := by
      have h1 : Hᵀ.det * H.det = 1 := by rw [← Matrix.det_mul, hHtH, Matrix.det_one]
      rw [Matrix.det_transpose] at h1
      exact Ne.isUnit fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    rw [← Matrix.inv_eq_left_inv hHtH, Matrix.mul_nonsing_inv H hd]
  have hHrTHr : H_rᵀ * H_r = 1 := by
    ext j₁ j₂
    have hc := congr_fun (congr_fun hHtH (Fin.castLE hr_lt.le j₁)) (Fin.castLE hr_lt.le j₂)
    simpa [H_r, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hr_lt.le).eq_iff] using hc
  let E := SigHat - SigmaMat
  -- Step 1: Upper bound tr(H_rᵀ SigmaMat H_r) - tr(U_hatᵀ SigmaMat U_hat) ≤ 2 * r * ‖E‖_F
  have htr_E_bound : ∀ Q : Matrix (Fin k) (Fin r) ℝ, Qᵀ * Q = 1 →
      |(Qᵀ * E * Q).trace| ≤ (r : ℝ) * ‖E‖ := by
    intro Q hQ
    -- |(Qᵀ E Q).trace| = |∑_j ∑_{a, b} Q_{aj} E_{ab} Q_{bj}| ≤ ∑_j ‖E‖_F = r * ‖E‖_F.
    have hcol : ∀ j : Fin r,
        |∑ a : Fin k, ∑ b : Fin k, Q a j * E a b * Q b j| ≤ ‖E‖ := by
      intro j
      let qj : Fin k → ℝ := fun a => Q a j
      have hqj_sq : ∑ a : Fin k, (qj a) ^ 2 = 1 := by
        have hc := congr_fun (congr_fun hQ j) j
        simpa [qj, Matrix.mul_apply, sq] using hc
      -- Cauchy-Schwarz in ℝ^{k × k} between E_{ab} and q_a q_b.
      let vE : EuclideanSpace ℝ (Fin k × Fin k) := WithLp.toLp 2 fun ab => E ab.1 ab.2
      let vQ : EuclideanSpace ℝ (Fin k × Fin k) := WithLp.toLp 2 fun ab => qj ab.1 * qj ab.2
      have hinner : ⟪vQ, vE⟫ = ∑ a : Fin k, ∑ b : Fin k, Q a j * E a b * Q b j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp only [vQ, vE, qj, dotProduct, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hvE_norm : ‖vE‖ = ‖E‖ := by
        have hsq : ‖vE‖ ^ 2 = ‖E‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, frob_norm_sq_eq_trace E]
          simp only [vE, sq, Fintype.sum_prod_type, Matrix.trace,
            Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.sum_comm
        rw [← Real.sqrt_sq (norm_nonneg vE), hsq, Real.sqrt_sq (norm_nonneg E)]
      have hvQ_norm : ‖vQ‖ = 1 := by
        have hsq : ‖vQ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [vQ, Fintype.sum_prod_type, mul_pow]
          calc ∑ a : Fin k, ∑ b : Fin k, (qj a) ^ 2 * (qj b) ^ 2
            _ = (∑ a : Fin k, (qj a) ^ 2) * (∑ b : Fin k, (qj b) ^ 2) :=
              (Finset.sum_mul_sum _ _ _ _).symm
            _ = 1 := by rw [hqj_sq, mul_one]
        rw [← Real.sqrt_sq (norm_nonneg vQ), hsq, Real.sqrt_one]
      rw [← hinner]
      calc |⟪vQ, vE⟫| ≤ ‖vQ‖ * ‖vE‖ := abs_real_inner_le_norm vQ vE
        _ = ‖E‖ := by rw [hvQ_norm, hvE_norm, one_mul]
    have htr_sum : (Qᵀ * E * Q).trace =
        ∑ j : Fin r, ∑ a : Fin k, ∑ b : Fin k, Q a j * E a b * Q b j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_comm
    rw [htr_sum]
    calc |∑ j : Fin r, ∑ a : Fin k, ∑ b : Fin k, Q a j * E a b * Q b j|
      _ ≤ ∑ j : Fin r, |∑ a : Fin k, ∑ b : Fin k, Q a j * E a b * Q b j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin r, ‖E‖ := Finset.sum_le_sum fun j _ => hcol j
      _ = (r : ℝ) * ‖E‖ := by simp
  have htr_diff_upp : (H_rᵀ * SigmaMat * H_r).trace - (U_hatᵀ * SigmaMat * U_hat).trace ≤
      2 * (r : ℝ) * ‖E‖ := by
    have hSig_eq : SigHat = SigmaMat + E := by dsimp [E]; abel
    have h1 : (H_rᵀ * SigHat * H_r).trace =
        (H_rᵀ * SigmaMat * H_r).trace + (H_rᵀ * E * H_r).trace := by
      rw [hSig_eq, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have h2 : (U_hatᵀ * SigHat * U_hat).trace =
        (U_hatᵀ * SigmaMat * U_hat).trace + (U_hatᵀ * E * U_hat).trace := by
      rw [hSig_eq, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have b1 := (abs_le.mp (htr_E_bound H_r hHrTHr)).1
    have b2 := (abs_le.mp (htr_E_bound U_hat hUhat)).2
    linarith [hmax, h1, h2, b1, b2]
  -- Step 2: Lower bound tr(H_rᵀ SigmaMat H_r) - tr(U_hatᵀ SigmaMat U_hat) ≥ (d_{r-1} - d_r) * (r - ‖H_rᵀ U_hat‖_F^2)
  let Ym : Matrix (Fin k) (Fin r) ℝ := Hᵀ * U_hat
  have hYmTYm : Ymᵀ * Ym = 1 := by
    dsimp [Ym]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc U_hatᵀ * H * (Hᵀ * U_hat) = U_hatᵀ * (H * Hᵀ) * U_hat := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hHHt, Matrix.mul_one, hUhat]
  let P_Y : Matrix (Fin k) (Fin k) ℝ := Ym * Ymᵀ
  let w : Fin k → ℝ := fun i => P_Y i i
  have hw_sq : ∀ i : Fin k, w i = ∑ j : Fin r, (Ym i j) ^ 2 := fun i => by
    simp [w, P_Y, Matrix.mul_apply, sq]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    rw [hw_sq i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw1 : ∀ i, w i ≤ 1 := by
    intro i
    have hPP : P_Y * P_Y = P_Y := by
      dsimp [P_Y]
      calc Ym * Ymᵀ * (Ym * Ymᵀ) = Ym * (Ymᵀ * Ym) * Ymᵀ := by simp only [Matrix.mul_assoc]
        _ = Ym * Ymᵀ := by rw [hYmTYm, Matrix.mul_one]
    have hsq_le : (w i) ^ 2 ≤ w i := by
      have hPii : P_Y i i = ∑ b : Fin k, (P_Y i b) ^ 2 := by
        have hc := congr_fun (congr_fun hPP i) i
        have hPT : ∀ b, P_Y b i = P_Y i b := fun b => by simp [P_Y, Matrix.mul_apply, mul_comm]
        rw [← hc, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun b _ => by rw [hPT b, sq]
      have hle := Finset.single_le_sum (fun b _ => sq_nonneg (P_Y i b)) (Finset.mem_univ i)
      dsimp [w]; linarith
    nlinarith
  have hw_tot : ∑ i : Fin k, w i = (r : ℝ) := by
    change P_Y.trace = (r : ℝ)
    dsimp [P_Y]; rw [Matrix.trace_mul_comm, hYmTYm, Matrix.trace_one, Fintype.card_fin]
  have htr_Uhat : (U_hatᵀ * SigmaMat * U_hat).trace = ∑ i : Fin k, d i * w i := by
    have h1 : U_hatᵀ * SigmaMat * U_hat = Ymᵀ * Matrix.diagonal d * Ym := by
      dsimp [Ym]; rw [hspec, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (Ymᵀ * Matrix.diagonal d) Ym,
      ← Matrix.mul_assoc Ym Ymᵀ, Matrix.trace_mul_comm P_Y]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, w]
  let S_top : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r)
  let S_bot : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => r ≤ i.1)
  have hdisj : Disjoint S_top S_bot := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : S_top ∪ S_bot = Finset.univ := by
    ext i; simp [S_top, S_bot, lt_or_ge i.1 r]
  have htr_Hr : (H_rᵀ * SigmaMat * H_r).trace = ∑ i ∈ S_top, d i := by
    have hHTHr : Hᵀ * H_r = Matrix.of fun (i : Fin k) (j : Fin r) =>
        if i = Fin.castLE hr_lt.le j then 1 else 0 := by
      ext i j
      have hc := congr_fun (congr_fun hHtH i) (Fin.castLE hr_lt.le j)
      simpa [H_r, Matrix.mul_apply, Matrix.one_apply] using hc
    have h1 : H_rᵀ * SigmaMat * H_r = (Hᵀ * H_r)ᵀ * Matrix.diagonal d * (Hᵀ * H_r) := by
      rw [hspec, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    have hdiag_r : (H_rᵀ * SigmaMat * H_r).trace = ∑ j : Fin r, d (Fin.castLE hr_lt.le j) := by
      rw [h1, hHTHr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (Fin.castLE hr_lt.le j)]
      · rw [Finset.sum_eq_single (Fin.castLE hr_lt.le j)]
        · simp
        · intro a _ ha; simp [ha]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro b _ hb; simp [hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have himg : S_top = Finset.univ.map ⟨Fin.castLE hr_lt.le, Fin.castLE_injective hr_lt.le⟩ := by
      ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [hdiag_r, himg, Finset.sum_map]; rfl
  have hcard_top : (S_top.card : ℝ) = (r : ℝ) := by
    have himg : S_top = Finset.univ.map ⟨Fin.castLE hr_lt.le, Fin.castLE_injective hr_lt.le⟩ := by
      ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  have hw_split : (∑ i ∈ S_top, w i) + (∑ i ∈ S_bot, w i) = (r : ℝ) := by
    rw [← Finset.sum_union hdisj, hunion, hw_tot]
  have htr_diff_low : (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * (∑ i ∈ S_bot, w i) ≤
      (H_rᵀ * SigmaMat * H_r).trace - (U_hatᵀ * SigmaMat * U_hat).trace := by
    let piv : Fin k := ⟨r - 1, by omega⟩
    have hdw_split : ∑ i : Fin k, d i * w i =
        (∑ i ∈ S_top, d i * w i) + (∑ i ∈ S_bot, d i * w i) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hident : (∑ i ∈ S_top, d i) - (∑ i : Fin k, d i * w i) =
        (∑ i ∈ S_top, (d i - d piv) * (1 - w i)) + (∑ i ∈ S_bot, (d piv - d i) * w i) := by
      rw [hdw_split]
      have p1 : ∑ i ∈ S_top, (d i - d piv) * (1 - w i) =
          (∑ i ∈ S_top, d i) - (∑ i ∈ S_top, d i * w i) -
            d piv * ((S_top.card : ℝ) - ∑ i ∈ S_top, w i) := by
        simp_rw [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]; ring
      have p2 : ∑ i ∈ S_bot, (d piv - d i) * w i =
          d piv * (∑ i ∈ S_bot, w i) - (∑ i ∈ S_bot, d i * w i) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [p1, p2, hcard_top, ← hw_split]; ring
    have hnn1 : 0 ≤ ∑ i ∈ S_top, (d i - d piv) * (1 - w i) :=
      Finset.sum_nonneg fun i hi => mul_nonneg
        (by
          have := (Finset.mem_filter.mp hi).2
          linarith [hd_anti (show i ≤ piv by rw [Fin.le_def]; dsimp [piv]; omega)])
        (by linarith [hw1 i])
    have hlow2 : (d piv - d ⟨r, hr_lt⟩) * (∑ i ∈ S_bot, w i) ≤
        ∑ i ∈ S_bot, (d piv - d i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hw0 i)
      have := (Finset.mem_filter.mp hi).2
      linarith [hd_anti (show (⟨r, hr_lt⟩ : Fin k) ≤ i by rw [Fin.le_def]; exact this)]
    rw [htr_Hr, htr_Uhat, hident]
    linarith
  -- Step 3: Relate ‖U_hat * U_hatᵀ - H_r * H_rᵀ‖_F^2 = 2 * (r - ∑_{i ∈ S_top} w_i) = 2 * ∑_{i ∈ S_bot} w_i.
  have hproj_frob : ‖U_hat * U_hatᵀ - H_r * H_rᵀ‖ ^ 2 = 2 * ∑ i ∈ S_bot, w i := by
    rw [frob_norm_sq_eq_trace (U_hat * U_hatᵀ - H_r * H_rᵀ)]
    have hP1_sym : (U_hat * U_hatᵀ)ᵀ = U_hat * U_hatᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hP2_sym : (H_r * H_rᵀ)ᵀ = H_r * H_rᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hP1_id : (U_hat * U_hatᵀ) * (U_hat * U_hatᵀ) = U_hat * U_hatᵀ := by
      calc U_hat * U_hatᵀ * (U_hat * U_hatᵀ) = U_hat * (U_hatᵀ * U_hat) * U_hatᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U_hat * U_hatᵀ := by rw [hUhat, Matrix.mul_one]
    have hP2_id : (H_r * H_rᵀ) * (H_r * H_rᵀ) = H_r * H_rᵀ := by
      calc H_r * H_rᵀ * (H_r * H_rᵀ) = H_r * (H_rᵀ * H_r) * H_rᵀ := by
            simp only [Matrix.mul_assoc]
        _ = H_r * H_rᵀ := by rw [hHrTHr, Matrix.mul_one]
    have htr1 : (U_hat * U_hatᵀ).trace = (r : ℝ) := by
      rw [Matrix.trace_mul_comm, hUhat, Matrix.trace_one, Fintype.card_fin]
    have htr2 : (H_r * H_rᵀ).trace = (r : ℝ) := by
      rw [Matrix.trace_mul_comm, hHrTHr, Matrix.trace_one, Fintype.card_fin]
    have hcross_eq : ((U_hat * U_hatᵀ) * (H_r * H_rᵀ)).trace = ∑ i ∈ S_top, w i := by
      have himg : S_top = Finset.univ.map ⟨Fin.castLE hr_lt.le, Fin.castLE_injective hr_lt.le⟩ := by
        ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
      calc ((U_hat * U_hatᵀ) * (H_r * H_rᵀ)).trace
        _ = (H_rᵀ * (U_hat * U_hatᵀ * H_r)).trace := by
          rw [← Matrix.mul_assoc (U_hat * U_hatᵀ) H_r H_rᵀ, Matrix.trace_mul_comm]
        _ = ((H_rᵀ * U_hat) * (H_rᵀ * U_hat)ᵀ).trace := by
          rw [Matrix.transpose_mul H_rᵀ U_hat, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        _ = ∑ j₁ : Fin r, ∑ j₂ : Fin r, ((H_rᵀ * U_hat) j₁ j₂) ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
        _ = ∑ i ∈ S_top, w i := by
          rw [himg, Finset.sum_map]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [hw_sq]
          rfl
    rw [Matrix.transpose_sub, hP1_sym, hP2_sym, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hP1_id, hP2_id, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, htr1, htr2,
      Matrix.trace_mul_comm (H_r * H_rᵀ) (U_hat * U_hatᵀ), hcross_eq]
    linarith [hw_split]
  rw [hproj_frob]
  linarith [htr_diff_low, htr_diff_upp]

private lemma fixed_k_outer_ne_and_no_rot
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ} (hr_lt : r < k)
    {Λ : Matrix (Fin k) (Fin r) ℝ} {Ψ : Matrix (Fin k) (Fin k) ℝ}
    {H : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hHtH : Hᵀ * H = 1)
    (hspec : Λ * Λᵀ + Ψ = H * Matrix.diagonal d * Hᵀ)
    (hΨΛ_ne : Ψ * Λ ≠ 0)
    {Lam_hat : ℕ → Ω → Matrix (Fin k) (Fin r) ℝ}
    (hLamLam_inm : TendstoInMeasure P (fun n ω => Lam_hat n ω * (Lam_hat n ω)ᵀ)
      atTop (fun _ =>
        let H_r : Matrix (Fin k) (Fin r) ℝ := H.submatrix id (Fin.castLE hr_lt.le)
        let D_r : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => d (Fin.castLE hr_lt.le j))
        H_r * D_r * H_rᵀ)) :
    let H_r : Matrix (Fin k) (Fin r) ℝ := H.submatrix id (Fin.castLE hr_lt.le)
    let D_r : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => d (Fin.castLE hr_lt.le j))
    H_r * D_r * H_rᵀ ≠ Λ * Λᵀ ∧
    ∀ G : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ,
      (∀ n ω, G n ω * (G n ω)ᵀ = 1) →
      ¬ TendstoInMeasure P (fun n ω => Lam_hat n ω * G n ω) atTop (fun _ => Λ) := by
  intro H_r D_r
  have hne_outer : H_r * D_r * H_rᵀ ≠ Λ * Λᵀ := by
    intro heq
    let H_perp : Matrix (Fin k) (Fin (k - r)) ℝ :=
      Matrix.of fun a (j : Fin (k - r)) => H a ⟨r + j.1, by omega⟩
    let D_perp : Matrix (Fin (k - r)) (Fin (k - r)) ℝ :=
      Matrix.diagonal (fun j : Fin (k - r) => d ⟨r + j.1, by omega⟩)
    have hHr_orth_Hperp : H_perpᵀ * H_r = 0 := by
      ext j₁ j₂
      have hne : (⟨r + j₁.1, by omega⟩ : Fin k) ≠ Fin.castLE hr_lt.le j₂ := by
        intro hc; have := Fin.mk.inj hc; change r + j₁.1 = j₂.1 at this; omega
      have h1 := congrArg (fun M => M ⟨r + j₁.1, by omega⟩ (Fin.castLE hr_lt.le j₂)) hHtH
      simpa only [H_perp, H_r, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply, hne, ↓reduceIte] using h1
    have hspec_split : Λ * Λᵀ + Ψ = H_r * D_r * H_rᵀ + H_perp * D_perp * H_perpᵀ := by
      rw [hspec]
      have hd1 : H * Matrix.diagonal d = Matrix.of fun a i => H a i * d i := by
        ext a i; exact mat_mul_diag_apply H d a i
      have hd2 : H_r * D_r = Matrix.of fun a j => H_r a j * d (Fin.castLE hr_lt.le j) := by
        ext a j; exact mat_mul_diag_apply H_r _ a j
      have hd3 : H_perp * D_perp = Matrix.of fun a j => H_perp a j * d ⟨r + j.1, by omega⟩ := by
        ext a j; exact mat_mul_diag_apply H_perp _ a j
      rw [hd1, hd2, hd3]
      let S_top : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r)
      let S_bot : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => r ≤ i.1)
      have hdisj : Disjoint S_top S_bot := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hunion : S_top ∪ S_bot = Finset.univ := by
        ext i; simp [S_top, S_bot, lt_or_ge i.1 r]
      ext a b
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        H_r, H_perp, Matrix.submatrix_apply, id_eq]
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · have himg : S_top = Finset.univ.map ⟨Fin.castLE hr_lt.le, Fin.castLE_injective hr_lt.le⟩ := by
          ext i; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
        rw [himg, Finset.sum_map]; rfl
      · let embB : Fin (k - r) ↪ Fin k :=
          ⟨fun j => ⟨r + j.1, by omega⟩, fun j₁ j₂ h => by ext; have := Fin.mk.inj h; omega⟩
        have himg : S_bot = Finset.univ.map embB := by
          ext i; simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          refine ⟨fun hi => ⟨⟨i.1 - r, by omega⟩, by ext; change r + (i.1 - r) = i.1; omega⟩, ?_⟩
          rintro ⟨j, rfl⟩; change r ≤ r + j.1; omega
        rw [himg, Finset.sum_map]; rfl
    have hΨ_eq_perp : Ψ = H_perp * D_perp * H_perpᵀ := by
      have h1 := hspec_split
      rw [heq] at h1
      exact add_left_cancel h1
    have hHperpΛ_zero : H_perpᵀ * Λ = 0 := by
      have hf0 : ‖H_perpᵀ * Λ‖ ^ 2 = 0 := by
        rw [frob_norm_sq_eq_trace_transpose (H_perpᵀ * Λ), Matrix.transpose_mul,
          Matrix.transpose_transpose]
        calc (H_perpᵀ * Λ * (Λᵀ * H_perp)).trace
          _ = (H_perpᵀ * (Λ * Λᵀ) * H_perp).trace := by simp only [Matrix.mul_assoc]
          _ = ((H_perpᵀ * H_r) * D_r * (H_rᵀ * H_perp)).trace := by
            rw [← heq]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hHr_orth_Hperp, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hf0)
    have hΨΛ0 : Ψ * Λ = 0 := by
      rw [hΨ_eq_perp, Matrix.mul_assoc (H_perp * D_perp) H_perpᵀ Λ, hHperpΛ_zero, Matrix.mul_zero]
    exact hΨΛ_ne hΨΛ0
  refine ⟨hne_outer, fun G hGGT hconv => ?_⟩
  have houter_cont : Continuous (fun M : Matrix (Fin k) (Fin r) ℝ => M * Mᵀ) := by
    rw [continuous_iff_continuousAt]
    intro M₀
    refine tendsto_matrix_of_entry fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_matrix_entry a j).mul (continuous_matrix_entry b j)).continuousAt
  have hconv_outer : TendstoInMeasure P
      (fun n ω => (Lam_hat n ω * G n ω) * (Lam_hat n ω * G n ω)ᵀ)
      atTop (fun _ => Λ * Λᵀ) :=
    tendstoInMeasure_comp_continuousAt_const houter_cont.continuousAt hconv
  have hrot_cancel : ∀ n ω,
      (Lam_hat n ω * G n ω) * (Lam_hat n ω * G n ω)ᵀ = Lam_hat n ω * (Lam_hat n ω)ᵀ := by
    intro n ω
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc (Lam_hat n ω * G n ω) (G n ω)ᵀ,
      Matrix.mul_assoc (Lam_hat n ω) (G n ω) (G n ω)ᵀ, hGGT n ω, Matrix.mul_one]
  have hconv_outer' : TendstoInMeasure P (fun n ω => Lam_hat n ω * (Lam_hat n ω)ᵀ)
      atTop (fun _ => Λ * Λᵀ) :=
    hconv_outer.congr (fun n => Eventually.of_forall fun ω => hrot_cancel n ω)
      (Eventually.of_forall fun _ => rfl)
  have hdist_pos : 0 < ‖H_r * D_r * H_rᵀ - Λ * Λᵀ‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne_outer)
  let ε := ‖H_r * D_r * H_rᵀ - Λ * Λᵀ‖ / 3
  have hε : 0 < ε := by positivity
  have t1 := (tendstoInMeasure_iff_norm.mp hLamLam_inm) ε hε
  have t2 := (tendstoInMeasure_iff_norm.mp hconv_outer') ε hε
  have hsum_lim : Tendsto
      (fun n => P {ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - H_r * D_r * H_rᵀ‖} +
        P {ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - Λ * Λᵀ‖})
      atTop (𝓝 0) := by
    simpa only [zero_add] using t1.add t2
  have hone_le : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
      P {ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - H_r * D_r * H_rᵀ‖} +
        P {ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - Λ * Λᵀ‖} := by
    intro n
    have huniv : (Set.univ : Set Ω) ⊆
        {ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - H_r * D_r * H_rᵀ‖} ∪
          {ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - Λ * Λᵀ‖} := by
      intro ω _
      rw [Set.mem_union]
      change ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - H_r * D_r * H_rᵀ‖ ∨
        ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - Λ * Λᵀ‖
      by_contra hnot; push Not at hnot
      have htri : ‖H_r * D_r * H_rᵀ - Λ * Λᵀ‖ ≤
          ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - H_r * D_r * H_rᵀ‖ +
            ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - Λ * Λᵀ‖ := by
        have heq : H_r * D_r * H_rᵀ - Λ * Λᵀ =
            -(Lam_hat n ω * (Lam_hat n ω)ᵀ - H_r * D_r * H_rᵀ) +
              (Lam_hat n ω * (Lam_hat n ω)ᵀ - Λ * Λᵀ) := by abel
        rw [heq]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      dsimp only [ε] at hnot
      linarith [hnot.1, hnot.2, htri]
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - H_r * D_r * H_rᵀ‖} ∪
            {ω | ε ≤ ‖Lam_hat n ω * (Lam_hat n ω)ᵀ - Λ * Λᵀ‖}) := measure_mono huniv
      _ ≤ _ := measure_union_le _ _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hsum_lim).2 (1 : ℝ≥0∞) (zero_lt_one : (0 : ℝ≥0∞) < 1))
  exact lt_irrefl (1 : ℝ≥0∞) ((hone_le N).trans_lt (hN N le_rfl))

/-- ECON Result (11.14 fixed-k inconsistency of principal components factor loadings).
Fixed-`k` Inconsistency of Principal-Components Factor Loadings (`1 ≤ r < k`):
Given i.i.d. observations `X_0, X_1, ...` in `L²(P)` with second-moment matrix
`Σ = 𝔼[X_0 X_0'] = Λ Λ' + Ψ` (`Σ.PosSemidef`) having ordered spectral decomposition
`Σ = H diag(d) Hᵀ` (`Hᵀ H = I_k`, `Antitone d`) with eigengap `d_{r+1} < d_r`:
(1) For any measurable sequence of sample top-`r` eigenvector blocks `Û_n` (`Û_nᵀ Û_n = I_r` and
`Σ̂_n Û_n = Û_n diag(d̂_{n,r})` maximizing `tr(Uᵀ Σ̂_n U)` where `Σ̂_n = n⁻¹ ∑_{i < n} X_i X_i'`),
setting `Λ̂_n = Û_n diag(√d̂_{n,r})`, we have `Û_n Û_nᵀ →p H_r H_rᵀ` and
`Λ̂_n Λ̂_nᵀ →p H_r D_r H_rᵀ`.
(2) Structural inconsistency: whenever `Ψ.PosSemidef`, `Λ.rank = r`, and `Ψ * Λ ≠ 0` (in particular
whenever `Ψ.PosDef`), `H_r D_r H_rᵀ ≠ Λ Λᵀ`. Consequently, for every sequence of orthogonal
rotations `G_n : Ω → Matrix (Fin r) (Fin r) ℝ` (`G_n(ω) * G_n(ω)ᵀ = I_r`), `Λ̂_n * G_n` does NOT
converge in probability to `Λ`. -/
theorem result_11_14_fixed_k_inconsistency_principal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r < k)
    {X : ℕ → Ω → Fin k → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hL2 : ∀ a : Fin k, MemLp (fun ω => X 0 ω a) 2 P)
    {Λ : Matrix (Fin k) (Fin r) ℝ} {Ψ : Matrix (Fin k) (Fin k) ℝ}
    (_hΨ_psd : Ψ.PosSemidef)
    (hSig_eq : matExpect P (fun ω => Matrix.vecMulVec (X 0 ω) (X 0 ω)) = Λ * Λᵀ + Ψ)
    {H : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hHtH : Hᵀ * H = 1) (hd_anti : Antitone d)
    (hspec : Λ * Λᵀ + Ψ = H * Matrix.diagonal d * Hᵀ)
    (hGap : d ⟨r, hr_lt⟩ < d ⟨r - 1, by omega⟩) :
    let SigmaMat := Λ * Λᵀ + Ψ
    let H_r : Matrix (Fin k) (Fin r) ℝ := H.submatrix id (Fin.castLE hr_lt.le)
    let D_r : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => d (Fin.castLE hr_lt.le j))
    let SigHat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
      fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)
    TendstoInMeasure P SigHat atTop (fun _ => SigmaMat) ∧
    (∀ (U_hat : ℕ → Ω → Matrix (Fin k) (Fin r) ℝ) (d_hat : ℕ → Ω → Fin r → ℝ),
      (∀ n ω, (U_hat n ω)ᵀ * U_hat n ω = 1) →
      (∀ n ω j, 0 ≤ d_hat n ω j) →
      (∀ n ω, SigHat n ω * U_hat n ω = U_hat n ω * Matrix.diagonal (d_hat n ω)) →
      (∀ n ω, (H_rᵀ * SigHat n ω * H_r).trace ≤ ((U_hat n ω)ᵀ * SigHat n ω * U_hat n ω).trace) →
      let Lam_hat : ℕ → Ω → Matrix (Fin k) (Fin r) ℝ :=
        fun n ω => U_hat n ω * Matrix.diagonal (fun j => Real.sqrt (d_hat n ω j))
      TendstoInMeasure P (fun n ω => U_hat n ω * (U_hat n ω)ᵀ) atTop (fun _ => H_r * H_rᵀ) ∧
      TendstoInMeasure P (fun n ω => Lam_hat n ω * (Lam_hat n ω)ᵀ)
        atTop (fun _ => H_r * D_r * H_rᵀ) ∧
      (Ψ * Λ ≠ 0 →
        H_r * D_r * H_rᵀ ≠ Λ * Λᵀ ∧
        ∀ G : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ,
          (∀ n ω, G n ω * (G n ω)ᵀ = 1) →
          ¬ TendstoInMeasure P (fun n ω => Lam_hat n ω * G n ω) atTop (fun _ => Λ))) := by
  intro SigmaMat H_r D_r SigHat
  -- (0) WLLN: SigHat →p SigmaMat
  have hSigHat_inm : TendstoInMeasure P SigHat atTop (fun _ => SigmaMat) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let fab : (Fin k → ℝ) → ℝ := fun x => x a * x b
    have hfab_m : Measurable fab := (measurable_pi_apply a).mul (measurable_pi_apply b)
    have hw := Hansen_PSE.Ch07.theorem_7_4
      (hindep.comp _ (fun _ => hfab_m))
      (fun i => (hident i).comp hfab_m)
      ((hL2 a).integrable_mul (hL2 b))
    have hmean_ab : (∫ ω, (fab ∘ X 0) ω ∂P) = SigmaMat a b := by
      have hc := congrArg (fun M => M a b) hSig_eq
      simpa only [matExpect, Matrix.of_apply, Matrix.vecMulVec_apply, fab, Function.comp_apply]
        using hc
    rw [hmean_ab] at hw
    refine hw.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [SigHat, fab, Function.comp_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
  refine ⟨hSigHat_inm, ?_⟩
  intro U_hat d_hat hUhat hd_nn hSigU hmax Lam_hat
  -- (1) Projector convergence U_hat U_hatᵀ →p H_r H_rᵀ via rank_r_projector_perturbation.
  have hgap_pos : 0 < d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩ := sub_pos.mpr hGap
  have hProj_inm : TendstoInMeasure P (fun n ω => U_hat n ω * (U_hat n ω)ᵀ)
      atTop (fun _ => H_r * H_rᵀ) := by
    -- Entrywise convergence follows from Frobenius norm bound.
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    -- Note |M a b| ≤ ‖M‖_F, and ‖Proj_n - Proj‖_F^2 ≤ (4 r / gap) * ‖SigHat_n - SigmaMat‖_F,
    -- and the convergence `hSigHat_inm` is already stated in that Frobenius norm.
    have hSig_norm := tendstoInMeasure_iff_norm.mp hSigHat_inm
    let δ_mat : ℝ := (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ε ^ 2 / (4 * (r : ℝ) * (k : ℝ) + 1)
    have hδ_pos : 0 < δ_mat := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hSig_norm δ_mat hδ_pos)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    change ε ≤ ‖(U_hat n ω * (U_hat n ω)ᵀ) a b - (H_r * H_rᵀ) a b‖ at hω
    change δ_mat ≤ ‖SigHat n ω - SigmaMat‖
    by_contra hlt
    have hlt' : ‖SigHat n ω - SigmaMat‖ < δ_mat := not_le.mp hlt
    -- `‖SigHat n ω - SigmaMat‖` is the Frobenius norm, since `open scoped Matrix.Norms.Frobenius`
    -- is active in this file.
    have hpert := rank_r_projector_perturbation hr1 hr_lt hHtH hd_anti hspec
      (hUhat n ω) (hmax n ω)
    have hentry_le_frob :
        ((U_hat n ω * (U_hat n ω)ᵀ - H_r * H_rᵀ) a b) ^ 2 ≤
          ‖U_hat n ω * (U_hat n ω)ᵀ - H_r * H_rᵀ‖ ^ 2 :=
      matrix_entry_sq_le_frob_sq (U_hat n ω * (U_hat n ω)ᵀ - H_r * H_rᵀ) a b
    have hε2_le : ε ^ 2 ≤ ((U_hat n ω * (U_hat n ω)ᵀ - H_r * H_rᵀ) a b) ^ 2 := by
      rw [Real.norm_eq_abs] at hω
      rw [Matrix.sub_apply]
      exact sq_le_sq.mpr (by rwa [abs_of_pos hε])
    have hrk_ge1 : (1 : ℝ) ≤ (r : ℝ) * (k : ℝ) := by
      have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.le_trans hr1 hr_lt.le)
      nlinarith
    have h4r_lt : 4 * (r : ℝ) * ‖SigHat n ω - SigmaMat‖ <
        (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ε ^ 2 := by
      have hden_pos : 0 < 4 * (r : ℝ) * (k : ℝ) + 1 := by positivity
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.le_trans hr1 hr_lt.le)
      have h4rk : 4 * (r : ℝ) < 4 * (r : ℝ) * (k : ℝ) + 1 := by nlinarith
      calc 4 * (r : ℝ) * ‖SigHat n ω - SigmaMat‖
        _ ≤ 4 * (r : ℝ) * ((d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ε ^ 2 /
              (4 * (r : ℝ) * (k : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_left hlt'.le (by positivity)
        _ = (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ε ^ 2 *
              (4 * (r : ℝ) / (4 * (r : ℝ) * (k : ℝ) + 1)) := by ring
        _ < (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ε ^ 2 * 1 := by
          refine mul_lt_mul_of_pos_left ?_ (mul_pos hgap_pos (sq_pos_of_pos hε))
          rwa [div_lt_one hden_pos]
        _ = (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ε ^ 2 := mul_one _
    have hlow_ε : (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ε ^ 2 ≤
        (d ⟨r - 1, by omega⟩ - d ⟨r, hr_lt⟩) * ‖U_hat n ω * (U_hat n ω)ᵀ - H_r * H_rᵀ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hε2_le.trans hentry_le_frob) hgap_pos.le
    linarith [hpert, h4r_lt, hlow_ε]
  -- (2) Lam_hat * Lam_hatᵀ = SigHat * (U_hat * U_hatᵀ) →p SigmaMat * (H_r * H_rᵀ) = H_r * D_r * H_rᵀ.
  have hLamLam_ident : ∀ n ω,
      Lam_hat n ω * (Lam_hat n ω)ᵀ = SigHat n ω * (U_hat n ω * (U_hat n ω)ᵀ) := by
    intro n ω
    dsimp only [Lam_hat]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hsq_d : Matrix.diagonal (fun j => Real.sqrt (d_hat n ω j)) *
        Matrix.diagonal (fun j => Real.sqrt (d_hat n ω j)) = Matrix.diagonal (d_hat n ω) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j; exact Real.mul_self_sqrt (hd_nn n ω j)
    calc U_hat n ω * Matrix.diagonal (fun j => Real.sqrt (d_hat n ω j)) *
          (Matrix.diagonal (fun j => Real.sqrt (d_hat n ω j)) * (U_hat n ω)ᵀ)
      _ = U_hat n ω * (Matrix.diagonal (fun j => Real.sqrt (d_hat n ω j)) *
            Matrix.diagonal (fun j => Real.sqrt (d_hat n ω j))) * (U_hat n ω)ᵀ := by
        simp only [Matrix.mul_assoc]
      _ = (U_hat n ω * Matrix.diagonal (d_hat n ω)) * (U_hat n ω)ᵀ := by rw [hsq_d]
      _ = SigHat n ω * (U_hat n ω * (U_hat n ω)ᵀ) := by rw [← hSigU n ω, Matrix.mul_assoc]
  have hPop_ident : SigmaMat * (H_r * H_rᵀ) = H_r * D_r * H_rᵀ := by
    have hSigHr : SigmaMat * H_r = H_r * D_r := by
      have hSigH : SigmaMat * H = H * Matrix.diagonal d := by
        change (Λ * Λᵀ + Ψ) * H = _
        rw [hspec, Matrix.mul_assoc, hHtH, Matrix.mul_one]
      ext a j
      change (SigmaMat * H_r) a j = (H_r * Matrix.diagonal (fun j => d (Fin.castLE hr_lt.le j))) a j
      rw [mat_mul_diag_apply]
      have hc : (SigmaMat * H) a (Fin.castLE hr_lt.le j) =
          (H * Matrix.diagonal d) a (Fin.castLE hr_lt.le j) :=
        congrArg (fun M => M a (Fin.castLE hr_lt.le j)) hSigH
      rwa [mat_mul_diag_apply] at hc
    rw [← Matrix.mul_assoc, hSigHr]
  have hLamLam_inm : TendstoInMeasure P (fun n ω => Lam_hat n ω * (Lam_hat n ω)ᵀ)
      atTop (fun _ => H_r * D_r * H_rᵀ) := by
    have hprod_inm := rrr_tendstoInMeasure_matrix_mul_const hSigHat_inm hProj_inm
    rw [← hPop_ident]
    exact hprod_inm.congr (fun n => Eventually.of_forall fun ω => (hLamLam_ident n ω).symm)
      (Eventually.of_forall fun _ => rfl)
  exact ⟨hProj_inm, hLamLam_inm, fun hΨΛ_ne =>
    fixed_k_outer_ne_and_no_rot hr_lt hHtH hspec hΨΛ_ne hLamLam_inm⟩

/-- ECON Assumption 11.1.
Approximate/Large-`k` Pervasive Factor Model Conditions for a sequence of `k × r` factor loading
matrices `Λ_k` and `k × k` idiosyncratic covariance matrices `Ψ_k` (`k : ℕ`):
(1) `Ψ_k` is symmetric positive semidefinite with uniformly bounded spectral quadratic form
`v ⬝ᵥ (Ψ_k *ᵥ v) ≤ B * (v ⬝ᵥ v)` (`0 ≤ B`).
(2) `Λ_k' Λ_k` grows pervasively: there exists `c : ℕ → ℝ` with `Tendsto c atTop atTop` such that
`c k * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Λ_kᵀ * Λ_k) *ᵥ v)` for all `k` and `v`. -/
structure Assumption11_1 {r : ℕ}
    (Lam : ∀ k : ℕ, Matrix (Fin k) (Fin r) ℝ)
    (Psi : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ) : Prop where
  psd_Psi : ∀ k : ℕ, (Psi k).PosSemidef
  bounded_Psi : ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : ℕ) (v : Fin k → ℝ), v ⬝ᵥ (Psi k *ᵥ v) ≤ B * (v ⬝ᵥ v)
  pervasive_Lam : ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧
    ∀ (k : ℕ) (v : Fin r → ℝ), c k * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((Lam k)ᵀ * Lam k) *ᵥ v)

/-- Quadratic-form bound on `D_k⁻¹ * Λ_kᵀ * Ψ_k * Λ_k * D_k⁻¹` under `Assumption11_1`: whenever
`0 < c k`, `D_k = Λ_kᵀ * Λ_k` is positive definite and for every `v : Fin r → ℝ`,
`v ⬝ᵥ ((D_k⁻¹ * Λ_kᵀ * Ψ_k * Λ_k * D_k⁻¹) *ᵥ v) ≤ (B / c k) * (v ⬝ᵥ v)`. -/
private lemma assumption11_1_quad_bound {r : ℕ}
    {Lam : ∀ k : ℕ, Matrix (Fin k) (Fin r) ℝ} {Psi : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ}
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hPsi_psd : ∀ k, (Psi k).PosSemidef)
    (hPsi_bd : ∀ (k : ℕ) (w : Fin k → ℝ), w ⬝ᵥ (Psi k *ᵥ w) ≤ B * (w ⬝ᵥ w))
    {c : ℕ → ℝ}
    (hLam_lb : ∀ (k : ℕ) (v : Fin r → ℝ), c k * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((Lam k)ᵀ * Lam k) *ᵥ v))
    {k : ℕ} (hck : 0 < c k) :
    let D_k := (Lam k)ᵀ * Lam k
    D_k.PosDef ∧
      ∀ v : Fin r → ℝ,
        0 ≤ v ⬝ᵥ ((D_k⁻¹ * (Lam k)ᵀ * Psi k * Lam k * D_k⁻¹) *ᵥ v) ∧
        v ⬝ᵥ ((D_k⁻¹ * (Lam k)ᵀ * Psi k * Lam k * D_k⁻¹) *ᵥ v) ≤ (B / c k) * (v ⬝ᵥ v) := by
  intro D_k
  have hDk_pd : D_k.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose], fun v hv => ?_⟩
    simp only [star_trivial]
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv
    have hvv : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun a _ => mul_self_nonneg (v a))
      ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩
    exact lt_of_lt_of_le (mul_pos hck hvv) (hLam_lb k v)
  have hdDk : IsUnit D_k.det := (Matrix.isUnit_iff_isUnit_det _).mp hDk_pd.isUnit
  have hDksym : D_kᵀ = D_k := hDk_pd.isHermitian.isSymm.eq
  have hDkinv_sym : (D_k⁻¹)ᵀ = D_k⁻¹ := by rw [Matrix.transpose_nonsing_inv, hDksym]
  refine ⟨hDk_pd, fun v => ?_⟩
  let y : Fin r → ℝ := D_k⁻¹ *ᵥ v
  let w : Fin k → ℝ := Lam k *ᵥ y
  have hquad_eq : v ⬝ᵥ ((D_k⁻¹ * (Lam k)ᵀ * Psi k * Lam k * D_k⁻¹) *ᵥ v) =
      w ⬝ᵥ (Psi k *ᵥ w) := by
    dsimp only [w, y]
    rw [mulVec_dotProduct_eq_transpose (Lam k) (D_k⁻¹ *ᵥ v) _,
      mulVec_dotProduct_eq_transpose D_k⁻¹ v _, hDkinv_sym]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad_eq]
  refine ⟨by simpa [star_trivial] using (hPsi_psd k).dotProduct_mulVec_nonneg w, ?_⟩
  have hww_eq : w ⬝ᵥ w = y ⬝ᵥ (D_k *ᵥ y) := by
    dsimp only [w, D_k]
    rw [mulVec_dotProduct_eq_transpose (Lam k) y _, Matrix.mulVec_mulVec]
  -- Bound y ⬝ᵥ (D_k *ᵥ y) ≤ (c k)⁻¹ * (v ⬝ᵥ v). Write D_k = U diag(μ) Uᵀ. Every eigenvalue
  -- μ_a ≥ c_k, so y ⬝ᵥ D_k y = ∑ μ_a⁻¹ (Uᵀ v)_a^2 ≤ c_k⁻¹ (v ⬝ᵥ v).
  have hyDy_le : y ⬝ᵥ (D_k *ᵥ y) ≤ (c k)⁻¹ * (v ⬝ᵥ v) := by
    obtain ⟨U, mu, _, hUtU, hUUt, hD_spec, _, _⟩ :=
      AppA.ordered_spectral_decomposition hDk_pd.isHermitian.isSymm
    have hmu_ge : ∀ a : Fin r, c k ≤ mu a := by
      intro a
      let ua : Fin r → ℝ := U *ᵥ Pi.single a 1
      have hUtua : Uᵀ *ᵥ ua = Pi.single a 1 := by
        dsimp [ua]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      have hua_norm : ua ⬝ᵥ ua = 1 := by
        have hc := congr_fun (congr_fun hUtU a) a
        simpa [ua, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
      have hq : ua ⬝ᵥ (D_k *ᵥ ua) = mu a := by
        rw [hD_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtua,
          Matrix.diagonal_mulVec_single, mul_one]
        have hps : Pi.single a (mu a) = mu a • Pi.single a (1 : ℝ) := by
          ext b; simp [Pi.single_apply, mul_ite]
        rw [hps, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          show ua ⬝ᵥ (U *ᵥ Pi.single a 1) = 1 from hua_norm, mul_one]
      have hlb := hLam_lb k ua
      rwa [hua_norm, mul_one, show ((Lam k)ᵀ * Lam k) = D_k from rfl, hq] at hlb
    have hDinv_spec : D_k⁻¹ = U * Matrix.diagonal (fun a => (mu a)⁻¹) * Uᵀ := by
      apply Matrix.inv_eq_right_inv
      calc D_k * (U * Matrix.diagonal (fun a => (mu a)⁻¹) * Uᵀ)
        _ = U * (Matrix.diagonal mu * (Uᵀ * U) * Matrix.diagonal (fun a => (mu a)⁻¹)) * Uᵀ := by
          conv_lhs => rw [hD_spec]
          simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hd1 : Matrix.diagonal (fun a => mu a * (mu a)⁻¹) = 1 := by
            ext a b; by_cases h : a = b
            · subst h; simp [(lt_of_lt_of_le hck (hmu_ge a)).ne']
            · simp [h]
          rw [hd1, Matrix.mul_one, hUUt]
    have hyDy_v : y ⬝ᵥ (D_k *ᵥ y) = v ⬝ᵥ (D_k⁻¹ *ᵥ v) := by
      dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdDk, Matrix.one_mulVec,
        dotProduct_comm]
    have hvv_U : v ⬝ᵥ v = ∑ a : Fin r, ((Uᵀ *ᵥ v) a) ^ 2 := by
      calc v ⬝ᵥ v = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by rw [hUUt, Matrix.one_mulVec]
        _ = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec v U Uᵀ, dotProduct_comm,
            mulVec_dotProduct_eq_transpose U _ v]
        _ = _ := by simp [dotProduct, sq]
    rw [hyDy_v, hDinv_spec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec v U (Matrix.diagonal (fun a => (mu a)⁻¹) * Uᵀ),
      dotProduct_comm, mulVec_dotProduct_eq_transpose U _ v,
      ← Matrix.mulVec_mulVec v (Matrix.diagonal (fun a => (mu a)⁻¹)) Uᵀ,
      dotProduct_comm, hvv_U, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_le_sum fun a _ => ?_
    have hinv_le : (mu a)⁻¹ ≤ (c k)⁻¹ := inv_anti₀ hck (hmu_ge a)
    have hsq : (Uᵀ *ᵥ v) a * ((mu a)⁻¹ * (Uᵀ *ᵥ v) a) = (mu a)⁻¹ * ((Uᵀ *ᵥ v) a) ^ 2 := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  calc w ⬝ᵥ (Psi k *ᵥ w)
    _ ≤ B * (w ⬝ᵥ w) := hPsi_bd k w
    _ = B * (y ⬝ᵥ (D_k *ᵥ y)) := by rw [hww_eq]
    _ ≤ B * ((c k)⁻¹ * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hyDy_le hB_nn
    _ = (B / c k) * (v ⬝ᵥ v) := by rw [div_eq_mul_inv, mul_assoc]

/-- ECON Result (11.14 large-k consistency of idealized principal components factor estimator).
Large-`k` Consistency of the Idealized Principal-Components Factor Estimator
`F̂_k = (Λ_k' Λ_k)⁻¹ Λ_k' X_k` (`X_k = Λ_k F + u_k`) under `Assumption11_1 Lam Psi`:
(1) Eventually as `k → ∞`, `D_k = Λ_k' Λ_k` is positive definite and `F̂_k = F + D_k⁻¹ Λ_k' u_k`.
(2) Under `condDistrib (u k) F P` with `P[u_k | σ(F)] = 0` and `P[u_k u_k' | σ(F)] = Ψ_k` a.s.,
`F̂_k` has conditional mean `F` and conditional covariance `V_k = D_k⁻¹ Λ_k' Ψ_k Λ_k D_k⁻¹` whose
quadratic form is bounded by `(B / c_k) ‖v‖² → 0`.
(3) As `k → ∞`, `F̂_k - F →p 0` (`TendstoInMeasure P (fun k ω => toLp 2 (Fhat k ω - F ω)) atTop 0`). -/
theorem result_11_14_large_k_consistency_idealized
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ}
    {Lam : ∀ k : ℕ, Matrix (Fin k) (Fin r) ℝ}
    {Psi : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ}
    (hAssump : Assumption11_1 Lam Psi)
    {F : Ω → Fin r → ℝ} {u : ∀ k : ℕ, Ω → Fin k → ℝ}
    (hF_meas : Measurable F)
    (hu_L2 : ∀ (k : ℕ) (j : Fin k), MemLp (fun ω => u k ω j) 2 P)
    (hce_zero : ∀ (k : ℕ) (j : Fin k),
      P[fun ω => u k ω j | MeasurableSpace.comap F inferInstance] =ᵐ[P] 0)
    (hce_cov : ∀ (k : ℕ) (i j : Fin k),
      P[fun ω => u k ω i * u k ω j | MeasurableSpace.comap F inferInstance] =ᵐ[P]
        fun _ => Psi k i j) :
    let D : ℕ → Matrix (Fin r) (Fin r) ℝ := fun k => (Lam k)ᵀ * Lam k
    let X : ∀ k : ℕ, Ω → Fin k → ℝ := fun k ω => Lam k *ᵥ F ω + u k ω
    let Fhat : ℕ → Ω → Fin r → ℝ := fun k ω => ((D k)⁻¹ * (Lam k)ᵀ) *ᵥ X k ω
    (∀ᶠ k in atTop, (D k).PosDef ∧
      (∀ ω : Ω, Fhat k ω = F ω + ((D k)⁻¹ * (Lam k)ᵀ) *ᵥ u k ω) ∧
      (∀ a : Fin r,
        P[fun ω => Fhat k ω a - F ω a | MeasurableSpace.comap F inferInstance] =ᵐ[P] 0)) ∧
    Tendsto
      (fun k : ℕ => Matrix.trace ((D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹))
      atTop (𝓝 0) ∧
    TendstoInMeasure P (fun k ω => WithLp.toLp 2 (Fhat k ω - F ω)) atTop (fun _ => 0) := by
  intro D X Fhat
  obtain ⟨B, hB_nn, hPsi_bd⟩ := hAssump.bounded_Psi
  obtain ⟨c, hc_top, hLam_lb⟩ := hAssump.pervasive_Lam
  have hev_pos : ∀ᶠ k in atTop, 0 < c k := (Filter.tendsto_atTop.mp hc_top 1).mono fun k hk =>
    lt_of_lt_of_le zero_lt_one hk
  -- (1) Eventual PosDef, exact representation Fhat_k = F + D_k⁻¹ Λ_kᵀ u_k, and E[Fhat_k - F | F] = 0
  have hev_rep : ∀ᶠ k in atTop, (D k).PosDef ∧
      (∀ ω : Ω, Fhat k ω = F ω + ((D k)⁻¹ * (Lam k)ᵀ) *ᵥ u k ω) ∧
      (∀ a : Fin r,
        P[fun ω => Fhat k ω a - F ω a | MeasurableSpace.comap F inferInstance] =ᵐ[P] 0) := by
    filter_upwards [hev_pos] with k hck
    obtain ⟨hDk_pd, _⟩ := assumption11_1_quad_bound hB_nn hAssump.psd_Psi hPsi_bd hLam_lb hck
    have hdDk : IsUnit (D k).det := (Matrix.isUnit_iff_isUnit_det _).mp hDk_pd.isUnit
    have hrep : ∀ ω : Ω, Fhat k ω = F ω + ((D k)⁻¹ * (Lam k)ᵀ) *ᵥ u k ω := by
      intro ω
      dsimp only [Fhat, X, D]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hdDk, Matrix.one_mulVec]
    refine ⟨hDk_pd, hrep, fun a => ?_⟩
    have herr_eq : (fun ω => Fhat k ω a - F ω a) =
        ∑ j : Fin k, fun ω => ((D k)⁻¹ * (Lam k)ᵀ) a j * u k ω j := by
      ext ω; rw [hrep ω]; simp [Matrix.mulVec, dotProduct]
    rw [herr_eq]
    have hcs := condExp_finsetSum (s := Finset.univ)
      (fun j _ => ((hu_L2 k j).integrable one_le_two).const_mul (((D k)⁻¹ * (Lam k)ᵀ) a j))
      (MeasurableSpace.comap F inferInstance)
    have hterm0 : ∀ j : Fin k,
        P[fun ω => ((D k)⁻¹ * (Lam k)ᵀ) a j * u k ω j |
          MeasurableSpace.comap F inferInstance] =ᵐ[P] 0 := fun j => by
      filter_upwards [condExp_smul (((D k)⁻¹ * (Lam k)ᵀ) a j) (fun ω => u k ω j)
        (MeasurableSpace.comap F inferInstance), hce_zero k j] with ω h1 h2
      rw [Pi.zero_apply] at h2 ⊢
      exact h1.trans (by simp [Pi.smul_apply, h2])
    filter_upwards [hcs, ae_all_iff.mpr hterm0] with ω hs ht
    rw [hs, Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by simpa [Pi.zero_apply] using ht j
  -- (2) Trace of V_k = D_k⁻¹ Λ_kᵀ Ψ_k Λ_k D_k⁻¹ tends to 0 (≤ r * B / c_k → 0)
  let V : ℕ → Matrix (Fin r) (Fin r) ℝ :=
    fun k => (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹
  have htr_tendsto : Tendsto (fun k => (V k).trace) atTop (𝓝 0) := by
    have hupper_tendsto : Tendsto (fun k => (r : ℝ) * (B / c k)) atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun k => (c k)⁻¹) atTop (𝓝 0) :=
        Filter.Tendsto.inv_tendsto_atTop hc_top
      have hdiv0 : Tendsto (fun k => B * (c k)⁻¹) atTop (𝓝 (B * 0)) := hinv0.const_mul B
      simpa [div_eq_mul_inv] using hdiv0.const_mul (r : ℝ)
    refine squeeze_zero' ?_ ?_ hupper_tendsto
    · filter_upwards [hev_pos] with k hck
      obtain ⟨_, hqb⟩ := assumption11_1_quad_bound hB_nn hAssump.psd_Psi hPsi_bd hLam_lb hck
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_nonneg fun a _ => ?_
      have h1 := (hqb (Pi.single a 1)).1
      rwa [show (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹ = V k from rfl,
        quad_single_one (V k) a] at h1
    · filter_upwards [hev_pos] with k hck
      obtain ⟨_, hqb⟩ := assumption11_1_quad_bound hB_nn hAssump.psd_Psi hPsi_bd hLam_lb hck
      simp only [Matrix.trace, Matrix.diag_apply]
      calc ∑ a : Fin r, V k a a
        _ ≤ ∑ _a : Fin r, (B / c k) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hb := (hqb (Pi.single a 1)).2
          have h1 : (Pi.single a (1 : ℝ)) ⬝ᵥ (Pi.single a (1 : ℝ)) = 1 := by
            simp [dotProduct, Pi.single_apply]
          rwa [h1, mul_one, show (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹ = V k from rfl,
            quad_single_one (V k) a] at hb
        _ = (r : ℝ) * (B / c k) := by simp
  -- (3) Unconditional second moment 𝔼‖Fhat_k - F‖_2^2 = tr(V_k) → 0 => Fhat_k - F →p 0 via Markov.
  have hFhat_inm : TendstoInMeasure P
      (fun k ω => WithLp.toLp 2 (Fhat k ω - F ω)) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    -- Note P[u_k i * u_k j] = P[P[u_k i * u_k j | F]] = Psi k i j.
    have hu_cov_uncond : ∀ (k : ℕ) (i j : Fin k),
        ∫ ω, u k ω i * u k ω j ∂P = Psi k i j := by
      intro k i j
      rw [← integral_condExp hF_meas.comap_le, integral_congr_ae (hce_cov k i j),
        integral_const, probReal_univ, one_smul]
    -- On k with c k > 0, (Fhat k ω - F ω) a = (((D k)⁻¹ * (Lam k)ᵀ) *ᵥ u k ω) a,
    -- whose L² expectation is V k a a ≤ (B / c k).
    have hVaa_tendsto : Tendsto (fun k : ℕ => ENNReal.ofReal (V k a a / ε ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (V k).trace / ε ^ 2) atTop (𝓝 0) := by
        simpa using htr_tendsto.div_const (ε ^ 2)
      have hVaa0 : Tendsto (fun k : ℕ => V k a a / ε ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ h0
        · filter_upwards [hev_pos] with k hck
          obtain ⟨_, hqb⟩ := assumption11_1_quad_bound hB_nn hAssump.psd_Psi hPsi_bd hLam_lb hck
          have hnn : 0 ≤ V k a a := by
            have h1 := (hqb (Pi.single a 1)).1
            rwa [show (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹ = V k from rfl,
              quad_single_one (V k) a] at h1
          exact div_nonneg hnn (sq_nonneg ε)
        · filter_upwards [hev_pos] with k hck
          obtain ⟨_, hqb⟩ := assumption11_1_quad_bound hB_nn hAssump.psd_Psi hPsi_bd hLam_lb hck
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
          rw [Matrix.trace]
          simp only [Matrix.diag_apply]
          exact Finset.single_le_sum (f := fun b : Fin r => V k b b)
            (fun b _ => by
              have h1 := (hqb (Pi.single b 1)).1
              rwa [show (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹ = V k from rfl,
                quad_single_one (V k) b] at h1)
            (Finset.mem_univ a)
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hVaa0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hVaa_tendsto
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev_rep] with k ⟨_, hrep_k, _⟩
    let W_k : Matrix (Fin r) (Fin k) ℝ := (D k)⁻¹ * (Lam k)ᵀ
    let diff_a : Ω → ℝ := fun ω => ∑ j : Fin k, W_k a j * u k ω j
    have hdiff_L2 : MemLp diff_a 2 P :=
      memLp_finsetSum Finset.univ fun j _ => (hu_L2 k j).const_mul _
    have hdiff_sq_int : ∫ ω, (diff_a ω) ^ 2 ∂P = V k a a := by
      have hsq_exp : ∀ ω : Ω, (diff_a ω) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, (W_k a i * W_k a j) * (u k ω i * u k ω j) := by
        intro ω
        dsimp only [diff_a]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq_exp]
      rw [rrr_integral_sum fun i =>
        integrable_finsetSum Finset.univ fun j _ =>
          (memLp2_integrable_mul_fn (hu_L2 k i) (hu_L2 k j)).const_mul _]
      have hV_eq : V k = W_k * Psi k * W_kᵀ := by
        dsimp only [V, W_k, D]
        have hDsym : ((Lam k)ᵀ * Lam k)ᵀ = (Lam k)ᵀ * Lam k := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hDsym]
        simp only [Matrix.mul_assoc]
      rw [hV_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rrr_integral_sum fun j =>
        (memLp2_integrable_mul_fn (hu_L2 k i) (hu_L2 k j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, hu_cov_uncond k i j]; ring
    have hae_meas : AEMeasurable (fun ω => ENNReal.ofReal ((diff_a ω) ^ 2)) P :=
      (ENNReal.continuous_ofReal.comp (continuous_pow 2)).measurable.comp_aemeasurable
        hdiff_L2.aestronglyMeasurable.aemeasurable
    have hmarkov := mul_meas_ge_le_lintegral₀ hae_meas (ENNReal.ofReal (ε ^ 2))
    have hlint : ∫⁻ ω, ENNReal.ofReal ((diff_a ω) ^ 2) ∂P = ENNReal.ofReal (V k a a) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hdiff_L2.integrable_sq
        (ae_of_all P fun ω => sq_nonneg _), hdiff_sq_int]
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hne0 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
    have hne_top : ENNReal.ofReal (ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_div_of_pos hε2_pos,
      ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hne_top), mul_comm]
    refine (mul_le_mul_of_nonneg_left (measure_mono fun ω hω => ?_) zero_le).trans
      (hmarkov.trans (by rw [hlint]))
    change ε ≤ ‖(Fhat k ω - F ω) a - 0‖ at hω
    have hfa : (Fhat k ω - F ω) a = diff_a ω := by
      rw [hrep_k ω, add_sub_cancel_left]; simp [diff_a, W_k, Matrix.mulVec, dotProduct]
    rw [sub_zero, hfa, Real.norm_eq_abs] at hω
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by rwa [abs_of_pos hε]))
  exact ⟨hev_rep, htr_tendsto, hFhat_inm⟩

/-- ECON Result (11.14 large-k consistency of idealized principal components factor estimator).
Conditional covariance of the idealized estimator `F̂ = D⁻¹ Λ' X`, `X = Λ F + u`, `D = Λ' Λ`, at a
fixed `k`: if `D` is invertible, `u ∈ L²(P)` and `P[u u' | σ(F)] = Ψ` a.s., then
`P[(F̂ - F)_a (F̂ - F)_b | σ(F)] = (D⁻¹ Λ' Ψ Λ D⁻¹)_{ab}` a.s. for all `a, b`. -/
theorem result_11_14_large_k_consistency_idealized_condVar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ} (Lam : Matrix (Fin k) (Fin r) ℝ) (Psi : Matrix (Fin k) (Fin k) ℝ)
    (hD : IsUnit (Lamᵀ * Lam).det)
    {F : Ω → Fin r → ℝ} {u : Ω → Fin k → ℝ}
    (hu_L2 : ∀ j : Fin k, MemLp (fun ω => u ω j) 2 P)
    (hce_cov : ∀ i j : Fin k,
      P[fun ω => u ω i * u ω j | MeasurableSpace.comap F inferInstance] =ᵐ[P]
        fun _ => Psi i j) :
    let D := Lamᵀ * Lam
    let Fhat : Ω → Fin r → ℝ := fun ω => (D⁻¹ * Lamᵀ) *ᵥ (Lam *ᵥ F ω + u ω)
    ∀ a b : Fin r,
      P[fun ω => (Fhat ω a - F ω a) * (Fhat ω b - F ω b) | MeasurableSpace.comap F inferInstance]
        =ᵐ[P] fun _ => (D⁻¹ * Lamᵀ * Psi * Lam * D⁻¹) a b := by
  intro D Fhat a b
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin r) (Fin k) ℝ, W = D⁻¹ * Lamᵀ := ⟨_, rfl⟩
  have hWL : W * Lam = 1 := by
    rw [hW, Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul _ hD
  have herr : ∀ ω, Fhat ω - F ω = W *ᵥ u ω := by
    intro ω
    show (D⁻¹ * Lamᵀ) *ᵥ (Lam *ᵥ F ω + u ω) - F ω = W *ᵥ u ω
    rw [← hW, Matrix.mulVec_add, Matrix.mulVec_mulVec, hWL, Matrix.one_mulVec,
      add_sub_cancel_left]
  have hprod : (fun ω => (Fhat ω a - F ω a) * (Fhat ω b - F ω b)) =
      ∑ p : Fin k × Fin k, fun ω => (W a p.1 * W b p.2) * (u ω p.1 * u ω p.2) := by
    ext ω
    have ha : Fhat ω a - F ω a = (W *ᵥ u ω) a := by rw [← herr ω]; rfl
    have hb : Fhat ω b - F ω b = (W *ᵥ u ω) b := by rw [← herr ω]; rfl
    rw [ha, hb, Finset.sum_apply, Fintype.sum_prod_type]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k)),
      Integrable (fun ω => (W a p.1 * W b p.2) * (u ω p.1 * u ω p.2)) P :=
    fun p _ => ((hu_L2 p.1).integrable_mul (hu_L2 p.2)).const_mul _
  have hterm : ∀ p : Fin k × Fin k,
      P[fun ω => (W a p.1 * W b p.2) * (u ω p.1 * u ω p.2) | MeasurableSpace.comap F inferInstance]
        =ᵐ[P] fun _ => (W a p.1 * W b p.2) * Psi p.1 p.2 := by
    intro p
    refine (condExp_smul (W a p.1 * W b p.2) (fun ω => u ω p.1 * u ω p.2) _).trans ?_
    filter_upwards [hce_cov p.1 p.2] with ω hω
    simp [hω]
  have hDT : Dᵀ = D := by
    show (Lamᵀ * Lam)ᵀ = Lamᵀ * Lam
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hWT : Wᵀ = Lam * D⁻¹ := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hDT]
  have hmat : D⁻¹ * Lamᵀ * Psi * Lam * D⁻¹ = W * Psi * Wᵀ := by
    rw [hWT, hW]; simp only [Matrix.mul_assoc]
  rw [hprod]
  refine (condExp_finsetSum hint _).trans ?_
  filter_upwards [ae_all_iff.mpr hterm] with ω hω
  rw [Finset.sum_apply, Finset.sum_congr rfl fun p _ => hω p, hmat, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma feasible_pca_ols_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ} (hr1 : 1 ≤ r)
    {Λ : Matrix (Fin k) (Fin r) ℝ} {μ : Fin r → ℝ} {σ2 : ℝ}
    (hσ2 : 0 ≤ σ2)
    (hμ_strict : StrictAnti μ) (hμ_pos : ∀ j : Fin r, 0 < μ j)
    {H_r : Matrix (Fin k) (Fin r) ℝ} {β : Fin r → ℝ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → Fin k → ℝ}
    {U_hat : ℕ → Ω → Matrix (Fin k) (Fin r) ℝ} {d_hat : ℕ → Ω → Fin r → ℝ}
    (hUhat : ∀ (n : ℕ) (ω : Ω), (U_hat n ω)ᵀ * U_hat n ω = 1)
    (hSigU : ∀ (n : ℕ) (ω : Ω),
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)) * U_hat n ω =
        U_hat n ω * Matrix.diagonal (d_hat n ω))
    (hYX_inm : ∀ a : Fin k, TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω * X i ω a)
      atTop (fun _ => (Λ *ᵥ β) a))
    (hsgn_col_inm : ∀ j : Fin r,
      let sgn : ℕ → Ω → Fin r → ℝ := fun n ω j =>
        if 0 ≤ ((H_rᵀ * U_hat n ω) j j) then (1 : ℝ) else -1
      (∀ a : Fin k, TendstoInMeasure P
        (fun (n : ℕ) ω => sgn n ω j * U_hat n ω a j) atTop (fun _ => H_r a j)) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => d_hat n ω j) atTop (fun _ => μ j + σ2))
    (hpop_limit : (Matrix.diagonal (fun j => (Real.sqrt (μ j + σ2))⁻¹) * H_rᵀ * Λ) *ᵥ β =
      Matrix.diagonal (fun j => (Real.sqrt (1 + σ2 * (μ j)⁻¹))⁻¹) *ᵥ β) :
    let Fhat_pca : ℕ → Ω → ℕ → Fin r → ℝ := fun n ω i =>
      (Matrix.diagonal (fun j => (Real.sqrt (d_hat n ω j))⁻¹) * (U_hat n ω)ᵀ) *ᵥ X i ω
    let betaHat_pca : ℕ → Ω → Fin r → ℝ := fun n ω =>
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (Fhat_pca n ω i) (Fhat_pca n ω i))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • Fhat_pca n ω i)
    let sgn : ℕ → Ω → Fin r → ℝ := fun n ω j =>
      if 0 ≤ ((H_rᵀ * U_hat n ω) j j) then 1 else -1
    TendstoInMeasure P
      (fun n ω => WithLp.toLp 2 (Matrix.diagonal (sgn n ω) *ᵥ betaHat_pca n ω))
      atTop
      (fun _ => WithLp.toLp 2
        (Matrix.diagonal (fun j => (Real.sqrt (1 + σ2 * (μ j)⁻¹))⁻¹) *ᵥ β)) := by
  intro Fhat_pca betaHat_pca sgn
  let D_sig_inv_sqrt : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun j => (Real.sqrt (μ j + σ2))⁻¹)
  let SigHat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)
  rw [← hpop_limit, tendstoInMeasure_euclideanSpace_iff_coord]
  intro j
  let approx_j : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt (d_hat n ω j))⁻¹ *
      ∑ a : Fin k, (sgn n ω j * U_hat n ω a j) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω * X i ω a)
  have happrox_inm : TendstoInMeasure P approx_j atTop
      (fun _ => ((D_sig_inv_sqrt * H_rᵀ * Λ) *ᵥ β) j) := by
    have hd_pos_j : 0 < μ j + σ2 := by linarith [hμ_pos j]
    have hinv_sqrt_cont : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) (μ j + σ2) :=
      ContinuousAt.inv₀ Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hd_pos_j).ne'
    have hscale_inm := tendstoInMeasure_comp_continuousAt_const hinv_sqrt_cont
      (hsgn_col_inm j).2
    have hsum_a : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ a : Fin k, (sgn n ω j * U_hat n ω a j) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω * X i ω a))
        atTop (fun _ => ∑ a : Fin k, H_r a j * (Λ *ᵥ β) a) :=
      rrr_tendstoInMeasure_finset_sum_const Finset.univ fun a _ =>
        rrr_tendstoInMeasure_mul_const ((hsgn_col_inm j).1 a) (hYX_inm a)
    have hprod_j := rrr_tendstoInMeasure_mul_const hscale_inm hsum_a
    have hlim_eq : (Real.sqrt (μ j + σ2))⁻¹ * (∑ a : Fin k, H_r a j * (Λ *ᵥ β) a) =
        ((D_sig_inv_sqrt * H_rᵀ * Λ) *ᵥ β) j := by
      dsimp only [D_sig_inv_sqrt]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro c _ hcj; simp [hcj.symm]
      · intro h0; exact absurd (Finset.mem_univ j) h0
    rwa [hlim_eq] at hprod_j
  have hrem_j : TendstoInMeasure P
      (fun (n : ℕ) ω => (Matrix.diagonal (sgn n ω) *ᵥ betaHat_pca n ω) j - approx_j n ω)
      atTop (fun _ => 0) := by
    have hd_vec_inm : TendstoInMeasure P
        (fun (n : ℕ) ω => WithLp.toLp 2 (d_hat n ω))
        atTop (fun _ => WithLp.toLp 2 fun c => μ c + σ2) := by
      rw [tendstoInMeasure_euclideanSpace_iff_coord]
      exact fun c => (hsgn_col_inm c).2
    let min_d : ℝ := μ ⟨r - 1, by omega⟩ + σ2
    have hmind_pos : 0 < min_d := by dsimp only [min_d]; linarith [hμ_pos ⟨r - 1, by omega⟩]
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hd_vec_inm) (min_d / 2) (half_pos hmind_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n _
    refine measure_mono fun ω hω => ?_
    by_contra hlt
    have hclose : ‖WithLp.toLp 2 (d_hat n ω) - WithLp.toLp 2 (fun c => μ c + σ2)‖ < min_d / 2 :=
      not_le.mp hlt
    have hd_all_pos : ∀ c : Fin r, 0 < d_hat n ω c := by
      intro c
      have hcoord_lt : |d_hat n ω c - (μ c + σ2)| < min_d / 2 := by
        have hsq : |d_hat n ω c - (μ c + σ2)| ^ 2 ≤
            ‖WithLp.toLp 2 (d_hat n ω) - WithLp.toLp 2 (fun b => μ b + σ2)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have h1 := Finset.single_le_sum
            (f := fun b : Fin r => (d_hat n ω b - (μ b + σ2)) ^ 2)
            (fun b _ => sq_nonneg _) (Finset.mem_univ c)
          simpa [sq_abs] using h1
        have hle_n : |d_hat n ω c - (μ c + σ2)| ≤
            ‖WithLp.toLp 2 (d_hat n ω) - WithLp.toLp 2 (fun b => μ b + σ2)‖ := by
          rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
        exact lt_of_le_of_lt hle_n hclose
      have hμ_ge : min_d ≤ μ c + σ2 := by
        dsimp only [min_d]
        rcases eq_or_lt_of_le (show c.1 ≤ r - 1 by omega) with heq | hlt_c
        · have hf : c = ⟨r - 1, by omega⟩ := Fin.ext heq
          rw [hf]
        · linarith [hμ_strict (show c < ⟨r - 1, by omega⟩ from hlt_c)]
      linarith [(abs_lt.mp hcoord_lt).1, hμ_ge]
    have hGram_one : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (Fhat_pca n ω i) (Fhat_pca n ω i)) = 1 := by
      let Dinv_n := Matrix.diagonal (fun c => (Real.sqrt (d_hat n ω c))⁻¹)
      let M_n : Matrix (Fin r) (Fin k) ℝ := Dinv_n * (U_hat n ω)ᵀ
      have houter : ∀ x : Fin k → ℝ,
          Matrix.vecMulVec (M_n *ᵥ x) (M_n *ᵥ x) =
            M_n * Matrix.vecMulVec x x * M_nᵀ := by
        intro x; ext c₁ c₂
        simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      change ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (M_n *ᵥ X i ω) (M_n *ᵥ X i ω)) = 1
      simp_rw [houter]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]
      change M_n * SigHat n ω * M_nᵀ = 1
      dsimp only [M_n]
      rw [Matrix.transpose_mul Dinv_n (U_hat n ω)ᵀ, Matrix.transpose_transpose,
        show Dinv_nᵀ = Dinv_n from Matrix.diagonal_transpose _]
      calc Dinv_n * (U_hat n ω)ᵀ * SigHat n ω * (U_hat n ω * Dinv_n)
        _ = Dinv_n * ((U_hat n ω)ᵀ * (SigHat n ω * U_hat n ω)) * Dinv_n := by
          simp only [Matrix.mul_assoc]
        _ = Dinv_n * Matrix.diagonal (d_hat n ω) * Dinv_n := by
          rw [hSigU n ω,
            ← Matrix.mul_assoc (U_hat n ω)ᵀ (U_hat n ω) (Matrix.diagonal (d_hat n ω)),
            hUhat n ω, Matrix.one_mul]
        _ = 1 := by
          dsimp only [Dinv_n]
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext c₁ c₂; by_cases h : c₁ = c₂
          · subst h
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            have hs0 : Real.sqrt (d_hat n ω c₁) ≠ 0 := (Real.sqrt_pos.mpr (hd_all_pos c₁)).ne'
            have hsq := Real.mul_self_sqrt (hd_all_pos c₁).le
            field_simp [hs0]; linarith
          · simp [h]
    have heq_exact : (Matrix.diagonal (sgn n ω) *ᵥ betaHat_pca n ω) j = approx_j n ω := by
      dsimp only [betaHat_pca]
      rw [hGram_one, inv_one, Matrix.one_mulVec, Matrix.mulVec_diagonal]
      have hFhat_j : ∀ i : ℕ, Fhat_pca n ω i j =
          (Real.sqrt (d_hat n ω j))⁻¹ * ∑ a : Fin k, U_hat n ω a j * X i ω a := by
        intro i
        dsimp only [Fhat_pca]
        rw [← Matrix.mulVec_mulVec (X i ω) _ (U_hat n ω)ᵀ, Matrix.mulVec_diagonal]
        rfl
      dsimp only [approx_j]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hFhat_j]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    change ε ≤ ‖(Matrix.diagonal (sgn n ω) *ᵥ betaHat_pca n ω) j - approx_j n ω - 0‖ at hω
    rw [heq_exact, sub_self, sub_zero, norm_zero] at hω
    exact absurd hω hε.not_ge
  have htot := rrr_tendstoInMeasure_add_const happrox_inm hrem_j
  exact htot.congr
    (fun n => Eventually.of_forall fun ω =>
      add_sub_cancel (approx_j n ω) ((Matrix.diagonal (sgn n ω) *ᵥ betaHat_pca n ω) j))
    (Eventually.of_forall fun _ => add_zero _)

/-- ECON Result (11.16 fixed-k probability limit of factor-augmented regression).
Fixed-`k` Probability Limit of Factor-Augmented Least Squares (`Y_i = F_i' β + e_i`, `X_i = Λ F_i + u_i`,
with the PCA limit exponent `-1/2`):
Given i.i.d. `(F_i, u_i, e_i)` (`i : ℕ`) in `L²(P)` with `𝔼[F F'] = I_r`, `𝔼[u u'] = Ψ` (`Ψ.PosSemidef`),
`𝔼[F u'] = 0`, `𝔼[F e] = 0`, `𝔼[u e] = 0`:
(1) Idealized factor-score regression (`F̃_i = D⁻¹ Λ' X_i`, `D = Λ' Λ`, `rank Λ = r`): the OLS
estimator `β̂_ideal = (∑_{i < n} F̃_i F̃_i')⁻¹ (∑_{i < n} F̃_i Y_i)` converges in probability to
`(I_r + D⁻¹ Λ' Ψ Λ D⁻¹)⁻¹ *ᵥ β`.
(2) Feasible PCA spherical-error specialization (`Ψ = σ² • I_k` with `0 ≤ σ²`, `Λ' Λ = diagonal μ`
with distinct positive factor strengths `μ_1 > ... > μ_r > 0`, `r ≤ k`): the top-`r` population
eigenvalues of `Σ = Λ Λ' + σ² I_k` are `d_j = μ_j + σ²`, the normalized columns `h_j = μ_j^{-1/2} Λ_{·,j}`
form top-`r` orthonormal eigenvectors (`H_rᵀ H_r = I_r`), and the idealized/population PCA factor
regression limit `D_Σ^{-1/2} H_rᵀ Λ *ᵥ β` equals `diagonal (fun j => (Real.sqrt (1 + σ² * (μ j)⁻¹))⁻¹) *ᵥ β`
(exponent `-1/2`, NOT `-1`), and for any feasible PCA eigenvectors `Û_n` (`Û_nᵀ Û_n = I_r`,
`Σ̂_n Û_n = Û_n diag(d̂_{n,r})` with `d̂_{n,1} ≥ ... ≥ d̂_{n,r}` maximizing sequential Rayleigh traces),
aligning column signs `s_{n,j} = if 0 ≤ (H_rᵀ Û_n)_{jj} then 1 else -1` gives
`diag(s_n) *ᵥ β̂_pca →p diagonal (fun j => (Real.sqrt (1 + σ² * (μ j)⁻¹))⁻¹) *ᵥ β`. -/
theorem result_11_16_fixed_k_probability_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ}
    {F : ℕ → Ω → Fin r → ℝ} {u : ℕ → Ω → Fin k → ℝ} {e : ℕ → Ω → ℝ}
    (β : Fin r → ℝ)
    (hindep : iIndepFun (fun i ω => (F i ω, u i ω, e i ω)) P)
    (hident : ∀ i : ℕ,
      IdentDistrib (fun ω => (F i ω, u i ω, e i ω)) (fun ω => (F 0 ω, u 0 ω, e 0 ω)) P P)
    (hF_L2 : ∀ a : Fin r, MemLp (fun ω => F 0 ω a) 2 P)
    (hu_L2 : ∀ j : Fin k, MemLp (fun ω => u 0 ω j) 2 P)
    (he_L2 : MemLp (e 0) 2 P)
    (hFF : matExpect P (fun ω => Matrix.vecMulVec (F 0 ω) (F 0 ω)) = 1)
    {Ψ : Matrix (Fin k) (Fin k) ℝ} (hΨ_psd : Ψ.PosSemidef)
    (hUU : matExpect P (fun ω => Matrix.vecMulVec (u 0 ω) (u 0 ω)) = Ψ)
    (hFu_orth : ∀ (a : Fin r) (j : Fin k), ∫ ω, F 0 ω a * u 0 ω j ∂P = 0)
    (hFe_orth : ∀ a : Fin r, ∫ ω, F 0 ω a * e 0 ω ∂P = 0)
    (hue_orth : ∀ j : Fin k, ∫ ω, u 0 ω j * e 0 ω ∂P = 0) :
    let Y : ℕ → Ω → ℝ := fun i ω => F i ω ⬝ᵥ β + e i ω
    -- (1) Idealized factor-augmented OLS limit
    (∀ (Λ : Matrix (Fin k) (Fin r) ℝ), Λ.rank = r →
      let D := Λᵀ * Λ
      let X : ℕ → Ω → Fin k → ℝ := fun i ω => Λ *ᵥ F i ω + u i ω
      let Ftil : ℕ → Ω → Fin r → ℝ := fun i ω => (D⁻¹ * Λᵀ) *ᵥ X i ω
      let betaHat_ideal : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω =>
        WithLp.toLp 2
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (Ftil i ω) (Ftil i ω))⁻¹ *ᵥ
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • Ftil i ω))
      D.PosDef ∧
      (1 + D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹).PosDef ∧
      TendstoInMeasure P betaHat_ideal atTop
        (fun _ => WithLp.toLp 2 ((1 + D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹)⁻¹ *ᵥ β))) ∧
    -- (2) Feasible PCA factor-augmented OLS limit under Ψ = σ² I_k (exponent -1/2)
    (∀ (Λ : Matrix (Fin k) (Fin r) ℝ) (μ : Fin r → ℝ) (σ2 : ℝ),
      1 ≤ r → r ≤ k → 0 ≤ σ2 → Ψ = σ2 • (1 : Matrix (Fin k) (Fin k) ℝ) →
      Λᵀ * Λ = Matrix.diagonal μ →
      StrictAnti μ → (∀ j : Fin r, 0 < μ j) →
      let H_r : Matrix (Fin k) (Fin r) ℝ :=
        Λ * Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹)
      let D_sig_r : Matrix (Fin r) (Fin r) ℝ :=
        Matrix.diagonal (fun j => μ j + σ2)
      let D_sig_inv_sqrt : Matrix (Fin r) (Fin r) ℝ :=
        Matrix.diagonal (fun j => (Real.sqrt (μ j + σ2))⁻¹)
      H_rᵀ * H_r = 1 ∧
      (Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * H_r = H_r * D_sig_r ∧
      (D_sig_inv_sqrt * H_rᵀ * Λ) *ᵥ β =
        Matrix.diagonal (fun j => (Real.sqrt (1 + σ2 * (μ j)⁻¹))⁻¹) *ᵥ β ∧
      (∀ (U_hat : ℕ → Ω → Matrix (Fin k) (Fin r) ℝ) (d_hat : ℕ → Ω → Fin r → ℝ),
        let X : ℕ → Ω → Fin k → ℝ := fun i ω => Λ *ᵥ F i ω + u i ω
        let SigHat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
          fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)
        (∀ n ω, (U_hat n ω)ᵀ * U_hat n ω = 1) →
        (∀ n ω, SigHat n ω * U_hat n ω = U_hat n ω * Matrix.diagonal (d_hat n ω)) →
        (∀ (n : ℕ) (ω : Ω) (m : ℕ) (_hm1 : 1 ≤ m) (hmr : m ≤ r),
          let H_m := H_r.submatrix id (Fin.castLE hmr)
          let U_m := (U_hat n ω).submatrix id (Fin.castLE hmr)
          (H_mᵀ * SigHat n ω * H_m).trace ≤ (U_mᵀ * SigHat n ω * U_m).trace) →
        let Fhat_pca : ℕ → Ω → ℕ → Fin r → ℝ := fun n ω i =>
          (Matrix.diagonal (fun j => (Real.sqrt (d_hat n ω j))⁻¹) * (U_hat n ω)ᵀ) *ᵥ X i ω
        let betaHat_pca : ℕ → Ω → Fin r → ℝ := fun n ω =>
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              Matrix.vecMulVec (Fhat_pca n ω i) (Fhat_pca n ω i))⁻¹ *ᵥ
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • Fhat_pca n ω i)
        let sgn : ℕ → Ω → Fin r → ℝ := fun n ω j =>
          if 0 ≤ ((H_rᵀ * U_hat n ω) j j) then 1 else -1
        TendstoInMeasure P
          (fun n ω => WithLp.toLp 2 (Matrix.diagonal (sgn n ω) *ᵥ betaHat_pca n ω))
          atTop
          (fun _ => WithLp.toLp 2
            (Matrix.diagonal (fun j => (Real.sqrt (1 + σ2 * (μ j)⁻¹))⁻¹) *ᵥ β)))) := by
  intro Y
  let Z : ℕ → Ω → (Fin r → ℝ) × (Fin k → ℝ) × ℝ := fun i ω => (F i ω, u i ω, e i ω)
  have hwlln_Z : ∀ {g : ((Fin r → ℝ) × (Fin k → ℝ) × ℝ) → ℝ},
      Measurable g → Integrable (fun ω => g (Z 0 ω)) P →
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Z i ω))
        atTop (fun _ => ∫ ω, g (Z 0 ω) ∂P) := fun hg hg_int =>
    Hansen_PSE.Ch07.theorem_7_4 (hindep.comp _ (fun _ => hg)) (fun i => (hident i).comp hg) hg_int
  -- Helper moments: n⁻¹ ∑ X_i Y_i →p Λ β and n⁻¹ ∑ X_i X_i' →p Λ Λ' + Ψ for any Λ.
  have hXY_SXX_inm : ∀ Λ : Matrix (Fin k) (Fin r) ℝ,
      let X : ℕ → Ω → Fin k → ℝ := fun i ω => Λ *ᵥ F i ω + u i ω
      TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))
        atTop (fun _ => Λ * Λᵀ + Ψ) ∧
      ∀ j : Fin k, TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω * X i ω j)
        atTop (fun _ => (Λ *ᵥ β) j) := by
    intro Λ X
    have hXj_L2 : ∀ j : Fin k, MemLp (fun ω => X 0 ω j) 2 P := fun j => by
      have heq : (fun ω => X 0 ω j) = fun ω => (∑ a : Fin r, Λ j a * F 0 ω a) + u 0 ω j := by
        ext ω; simp [X, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (memLp_finsetSum Finset.univ fun a _ => (hF_L2 a).const_mul _).add (hu_L2 j)
    have hY0_L2 : MemLp (Y 0) 2 P := by
      have heq : Y 0 = fun ω => (∑ a : Fin r, F 0 ω a * β a) + e 0 ω := by
        ext ω; simp [Y, dotProduct]
      rw [heq]
      exact (memLp_finsetSum Finset.univ fun a _ => (hF_L2 a).mul_const _).add he_L2
    have hX_fn_meas : ∀ j : Fin k, Measurable (fun z : (Fin r → ℝ) × (Fin k → ℝ) × ℝ =>
        (Λ *ᵥ z.1 + z.2.1) j) := fun j => by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum Finset.univ fun a _ =>
        ((measurable_pi_apply a).comp measurable_fst).const_mul _).add
        (((measurable_pi_apply j).comp measurable_fst).comp measurable_snd)
    have hY_fn_meas : Measurable (fun z : (Fin r → ℝ) × (Fin k → ℝ) × ℝ =>
        z.1 ⬝ᵥ β + z.2.2) := by
      simp only [dotProduct]
      exact (Finset.measurable_sum Finset.univ fun a _ =>
        ((measurable_pi_apply a).comp measurable_fst).mul_const _).add
        (measurable_snd.comp measurable_snd)
    -- Compute 𝔼[X_0 i * X_0 j] = (Λ * Λᵀ + Ψ) i j
    have hEXX : ∀ i j : Fin k, ∫ ω, X 0 ω i * X 0 ω j ∂P = (Λ * Λᵀ + Ψ) i j := by
      intro i j
      have hexp : ∀ ω : Ω, X 0 ω i * X 0 ω j =
          (∑ a : Fin r, ∑ b : Fin r, (Λ i a * Λ j b) * (F 0 ω a * F 0 ω b)) +
          (∑ a : Fin r, Λ i a * (F 0 ω a * u 0 ω j)) +
          (∑ b : Fin r, Λ j b * (F 0 ω b * u 0 ω i)) +
          (u 0 ω i * u 0 ω j) := by
        intro ω
        simp only [X, Pi.add_apply, Matrix.mulVec, dotProduct]
        have p1 : (∑ a, Λ i a * F 0 ω a) * (∑ b, Λ j b * F 0 ω b) =
            ∑ a, ∑ b, (Λ i a * Λ j b) * (F 0 ω a * F 0 ω b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        have p2 : (∑ a, Λ i a * F 0 ω a) * u 0 ω j = ∑ a, Λ i a * (F 0 ω a * u 0 ω j) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        have p3 : u 0 ω i * (∑ b, Λ j b * F 0 ω b) = ∑ b, Λ j b * (F 0 ω b * u 0 ω i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [add_mul, mul_add, mul_add, p1, p2, p3]; ring
      simp_rw [hexp]
      have i1 : Integrable (fun ω => ∑ a : Fin r, ∑ b : Fin r,
          (Λ i a * Λ j b) * (F 0 ω a * F 0 ω b)) P :=
        integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ =>
            ((hF_L2 a).integrable_mul (hF_L2 b)).const_mul _
      have i2 : Integrable (fun ω => ∑ a : Fin r, Λ i a * (F 0 ω a * u 0 ω j)) P :=
        integrable_finsetSum Finset.univ fun a _ =>
          ((hF_L2 a).integrable_mul (hu_L2 j)).const_mul _
      have i3 : Integrable (fun ω => ∑ b : Fin r, Λ j b * (F 0 ω b * u 0 ω i)) P :=
        integrable_finsetSum Finset.univ fun b _ =>
          ((hF_L2 b).integrable_mul (hu_L2 i)).const_mul _
      have i4 : Integrable (fun ω => u 0 ω i * u 0 ω j) P := (hu_L2 i).integrable_mul (hu_L2 j)
      rw [integral_add4 i1 i2 i3 i4]
      have z2 : ∫ ω, ∑ a : Fin r, Λ i a * (F 0 ω a * u 0 ω j) ∂P = 0 := by
        rw [rrr_integral_sum fun a =>
          (memLp2_integrable_mul_fn (hF_L2 a) (hu_L2 j)).const_mul _]
        exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, hFu_orth a j, mul_zero]
      have z3 : ∫ ω, ∑ b : Fin r, Λ j b * (F 0 ω b * u 0 ω i) ∂P = 0 := by
        rw [rrr_integral_sum fun b =>
          (memLp2_integrable_mul_fn (hF_L2 b) (hu_L2 i)).const_mul _]
        exact Finset.sum_eq_zero fun b _ => by rw [integral_const_mul, hFu_orth b i, mul_zero]
      have v1 : ∫ ω, ∑ a : Fin r, ∑ b : Fin r, (Λ i a * Λ j b) * (F 0 ω a * F 0 ω b) ∂P =
          (Λ * Λᵀ) i j := by
        rw [rrr_integral_sum fun a =>
          integrable_finsetSum Finset.univ fun b _ =>
            (memLp2_integrable_mul_fn (hF_L2 a) (hF_L2 b)).const_mul _]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [rrr_integral_sum fun b =>
          (memLp2_integrable_mul_fn (hF_L2 a) (hF_L2 b)).const_mul _]
        have hFF_ab : ∀ b : Fin r, ∫ ω, F 0 ω a * F 0 ω b ∂P =
            (1 : Matrix (Fin r) (Fin r) ℝ) a b := fun b => by
          simpa [matExpect, Matrix.vecMulVec_apply] using congrArg (fun M => M a b) hFF
        simp_rw [integral_const_mul, hFF_ab, Matrix.one_apply]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro h0; exact absurd (Finset.mem_univ a) h0
      have v4 : ∫ ω, u 0 ω i * u 0 ω j ∂P = Ψ i j := by
        simpa [matExpect, Matrix.vecMulVec_apply] using congrArg (fun M => M i j) hUU
      rw [v1, z2, z3, v4, add_zero, add_zero, Matrix.add_apply]
    -- Compute 𝔼[Y_0 * X_0 j] = (Λ *ᵥ β) j
    have hEYX : ∀ j : Fin k, ∫ ω, Y 0 ω * X 0 ω j ∂P = (Λ *ᵥ β) j := by
      intro j
      have hexp : ∀ ω : Ω, Y 0 ω * X 0 ω j =
          (∑ a : Fin r, ∑ b : Fin r, (β a * Λ j b) * (F 0 ω a * F 0 ω b)) +
          (∑ a : Fin r, β a * (F 0 ω a * u 0 ω j)) +
          (∑ b : Fin r, Λ j b * (F 0 ω b * e 0 ω)) +
          (u 0 ω j * e 0 ω) := by
        intro ω
        simp only [Y, X, Pi.add_apply, Matrix.mulVec, dotProduct]
        have p1 : (∑ a, F 0 ω a * β a) * (∑ b, Λ j b * F 0 ω b) =
            ∑ a, ∑ b, (β a * Λ j b) * (F 0 ω a * F 0 ω b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        have p2 : (∑ a, F 0 ω a * β a) * u 0 ω j = ∑ a, β a * (F 0 ω a * u 0 ω j) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        have p3 : e 0 ω * (∑ b, Λ j b * F 0 ω b) = ∑ b, Λ j b * (F 0 ω b * e 0 ω) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [add_mul, mul_add, mul_add, p1, p2, p3]; ring
      simp_rw [hexp]
      have i1 : Integrable (fun ω => ∑ a : Fin r, ∑ b : Fin r,
          (β a * Λ j b) * (F 0 ω a * F 0 ω b)) P :=
        integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ =>
            (memLp2_integrable_mul_fn (hF_L2 a) (hF_L2 b)).const_mul _
      have i2 : Integrable (fun ω => ∑ a : Fin r, β a * (F 0 ω a * u 0 ω j)) P :=
        integrable_finsetSum Finset.univ fun a _ =>
          (memLp2_integrable_mul_fn (hF_L2 a) (hu_L2 j)).const_mul _
      have i3 : Integrable (fun ω => ∑ b : Fin r, Λ j b * (F 0 ω b * e 0 ω)) P :=
        integrable_finsetSum Finset.univ fun b _ =>
          (memLp2_integrable_mul_fn (hF_L2 b) he_L2).const_mul _
      have i4 : Integrable (fun ω => u 0 ω j * e 0 ω) P := memLp2_integrable_mul_fn (hu_L2 j) he_L2
      rw [integral_add4 i1 i2 i3 i4, hue_orth j, add_zero]
      have z2 : ∫ ω, ∑ a : Fin r, β a * (F 0 ω a * u 0 ω j) ∂P = 0 := by
        rw [rrr_integral_sum fun a =>
          (memLp2_integrable_mul_fn (hF_L2 a) (hu_L2 j)).const_mul _]
        exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, hFu_orth a j, mul_zero]
      have z3 : ∫ ω, ∑ b : Fin r, Λ j b * (F 0 ω b * e 0 ω) ∂P = 0 := by
        rw [rrr_integral_sum fun b =>
          (memLp2_integrable_mul_fn (hF_L2 b) he_L2).const_mul _]
        exact Finset.sum_eq_zero fun b _ => by rw [integral_const_mul, hFe_orth b, mul_zero]
      rw [z2, z3, add_zero, add_zero, rrr_integral_sum fun a =>
        integrable_finsetSum Finset.univ fun b _ =>
          (memLp2_integrable_mul_fn (hF_L2 a) (hF_L2 b)).const_mul _]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rrr_integral_sum fun b =>
        (memLp2_integrable_mul_fn (hF_L2 a) (hF_L2 b)).const_mul _]
      have hFF_ab : ∀ b : Fin r, ∫ ω, F 0 ω a * F 0 ω b ∂P =
          (1 : Matrix (Fin r) (Fin r) ℝ) a b := fun b => by
        simpa [matExpect, Matrix.vecMulVec_apply] using congrArg (fun M => M a b) hFF
      simp_rw [integral_const_mul, hFF_ab, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hba; simp [hba.symm]
      · intro h0; exact absurd (Finset.mem_univ a) h0
    refine ⟨?_, fun j => ?_⟩
    · rw [Ch07.tendstoInMeasure_matrix_iff_entry]
      intro a b
      have hw := hwlln_Z ((hX_fn_meas a).mul (hX_fn_meas b))
        ((hXj_L2 a).integrable_mul (hXj_L2 b))
      dsimp only [Pi.mul_apply] at hw
      have hm : (∫ ω, ((Λ *ᵥ (Z 0 ω).1 + (Z 0 ω).2.1) a *
          (Λ *ᵥ (Z 0 ω).1 + (Z 0 ω).2.1) b) ∂P) = (Λ * Λᵀ + Ψ) a b := hEXX a b
      rw [hm] at hw
      refine hw.congr (fun n => Eventually.of_forall fun ω => ?_)
        (Eventually.of_forall fun _ => rfl)
      simp [X, Z, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    · have hw := hwlln_Z (hY_fn_meas.mul (hX_fn_meas j)) (hY0_L2.integrable_mul (hXj_L2 j))
      dsimp only [Pi.mul_apply] at hw
      have hm : (∫ ω, ((Z 0 ω).1 ⬝ᵥ β + (Z 0 ω).2.2) *
          (Λ *ᵥ (Z 0 ω).1 + (Z 0 ω).2.1) j ∂P) = (Λ *ᵥ β) j := hEYX j
      rw [hm] at hw
      exact hw
  refine ⟨?_, ?_⟩
  · -- Part (1): Idealized factor-score regression limit
    intro Λ hrank D X Ftil betaHat_ideal
    have hinj : Function.Injective Λ.mulVecLin := by
      have hnull := LinearMap.finrank_range_add_finrank_ker Λ.mulVecLin
      rw [Module.finrank_fin_fun] at hnull
      have hrange : Module.finrank ℝ (LinearMap.range Λ.mulVecLin) = Λ.rank := rfl
      rw [hrange, hrank] at hnull
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
    have hD_pd : D.PosDef := by
      simpa [D, conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.one.conjTranspose_mul_mul_same hinj
    have hdD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hD_pd.isUnit
    have hDsym : Dᵀ = D := hD_pd.isHermitian.isSymm.eq
    have hDinv_sym : (D⁻¹)ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hDsym]
    have hM_psd : (D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹).PosSemidef := by
      have hc := hΨ_psd.conjTranspose_mul_mul_same (Λ * D⁻¹)
      simpa [conjTranspose_eq_transpose_of_trivial, hDinv_sym, Matrix.mul_assoc] using hc
    have h1M_pd : (1 + D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹).PosDef :=
      Matrix.PosDef.one.add_posSemidef hM_psd
    obtain ⟨hSXX_inm, hYX_inm⟩ := hXY_SXX_inm Λ
    -- Sample Gram of Ftil = (D⁻¹ Λᵀ) * SigHat * (D⁻¹ Λᵀ)ᵀ →p 1 + D⁻¹ Λᵀ Ψ Λ D⁻¹.
    let W_id : Matrix (Fin r) (Fin k) ℝ := D⁻¹ * Λᵀ
    have hGram_ident : ∀ (n : ℕ) (ω : Ω),
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (Ftil i ω) (Ftil i ω)) =
          W_id * ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)) * W_idᵀ := by
      intro n ω
      have houter : ∀ x : Fin k → ℝ,
          Matrix.vecMulVec (W_id *ᵥ x) (W_id *ᵥ x) = W_id * Matrix.vecMulVec x x * W_idᵀ := by
        intro x; ext a b
        simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      change ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (W_id *ᵥ X i ω) (W_id *ᵥ X i ω)) = _
      simp_rw [houter]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, Matrix.mul_smul]
    have hGram_pop : W_id * (Λ * Λᵀ + Ψ) * W_idᵀ = 1 + D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹ := by
      dsimp [W_id]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hDinv_sym, Matrix.mul_add, Matrix.add_mul]
      have h1 : D⁻¹ * Λᵀ * (Λ * Λᵀ) * (Λ * D⁻¹) = 1 := by
        calc D⁻¹ * Λᵀ * (Λ * Λᵀ) * (Λ * D⁻¹)
          _ = (D⁻¹ * D) * (D * D⁻¹) := by dsimp [D]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdD, Matrix.mul_nonsing_inv _ hdD, Matrix.mul_one]
      rw [h1]; congr 1; simp only [Matrix.mul_assoc]
    have hGram_inm : TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (Ftil i ω) (Ftil i ω))
        atTop (fun _ => 1 + D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹) := by
      have hconj_cont : Continuous (fun S : Matrix (Fin k) (Fin k) ℝ => W_id * S * W_idᵀ) := by
        rw [continuous_iff_continuousAt]
        intro S₀
        refine tendsto_matrix_of_entry fun a b => ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact (continuous_finsetSum Finset.univ fun c _ =>
          (continuous_finsetSum Finset.univ fun d _ =>
            continuous_const.mul (continuous_matrix_entry d c)).mul continuous_const).continuousAt
      have hm := tendstoInMeasure_comp_continuousAt_const hconj_cont.continuousAt hSXX_inm
      rw [hGram_pop] at hm
      exact hm.congr (fun n => Eventually.of_forall fun ω => (hGram_ident n ω).symm)
        (Eventually.of_forall fun _ => rfl)
    have hGramInv_inm : TendstoInMeasure P
        (fun (n : ℕ) ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (Ftil i ω) (Ftil i ω))⁻¹)
        atTop (fun _ => (1 + D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹)⁻¹) :=
      tendstoInMeasure_comp_continuousAt_const
        (Ch07.continuousAt_inv_of_posDef h1M_pd) hGram_inm
    -- Sample RHS n⁻¹ ∑ Y_i • Ftil_i →p W_id *ᵥ (Λ *ᵥ β) = β.
    have hRHS_inm : ∀ a : Fin r, TendstoInMeasure P
        (fun (n : ℕ) ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • Ftil i ω) a)
        atTop (fun _ => β a) := by
      intro a
      have hsum_j : TendstoInMeasure P
          (fun (n : ℕ) ω => ∑ j : Fin k, W_id a j *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω * X i ω j))
          atTop (fun _ => ∑ j : Fin k, W_id a j * (Λ *ᵥ β) j) := by
        -- Use finite sum of TendstoInMeasure via CMT on each scalar multiple
        have hterm : ∀ j : Fin k, TendstoInMeasure P
            (fun (n : ℕ) ω => W_id a j * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω * X i ω j))
            atTop (fun _ => W_id a j * (Λ *ᵥ β) j) := fun j =>
          tendstoInMeasure_comp_continuousAt_const (continuous_const.mul continuous_id).continuousAt
            (hYX_inm j)
        exact rrr_tendstoInMeasure_finset_sum_const Finset.univ fun j _ => hterm j
      have hWΛβ : ∑ j : Fin k, W_id a j * (Λ *ᵥ β) j = β a := by
        have h1 : (W_id *ᵥ (Λ *ᵥ β)) a = β a := by
          dsimp [W_id]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ hdD, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct] using h1
      rw [hWΛβ] at hsum_j
      refine hsum_j.congr (fun n => Eventually.of_forall fun ω => ?_)
        (Eventually.of_forall fun _ => rfl)
      simp only [Ftil, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    -- Combine Gram⁻¹ and RHS.
    refine ⟨hD_pd, h1M_pd, ?_⟩
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    have hsum_b : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ b : Fin r,
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (Ftil i ω) (Ftil i ω))⁻¹ a b *
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • Ftil i ω) b)
        atTop (fun _ => ∑ b : Fin r,
          ((1 : Matrix (Fin r) (Fin r) ℝ) + D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹)⁻¹ a b * β b) :=
      rrr_tendstoInMeasure_finset_sum_const Finset.univ fun b _ =>
        rrr_tendstoInMeasure_mul_const
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hGramInv_inm) a b)
          (hRHS_inm b)
    exact hsum_b.congr (fun n => Eventually.of_forall fun ω => by
      simp [betaHat_ideal, Matrix.mulVec, dotProduct])
      (Eventually.of_forall fun _ => by simp [Matrix.mulVec, dotProduct])
  · -- Part (2): Feasible PCA regression under Ψ = σ² I_k with exponent -1/2
    intro Λ μ σ2 hr1 hrk hσ2 hΨ_eq hΛTΛ hμ_strict hμ_pos H_r D_sig_r D_sig_inv_sqrt
    have hHrTHr : H_rᵀ * H_r = 1 := by
      dsimp [H_r]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹) * Λᵀ *
            (Λ * Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹))
        _ = Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹) * (Λᵀ * Λ) *
              Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hΛTΛ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext j₁ j₂; by_cases h : j₁ = j₂
          · subst h
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            have hsq := Real.mul_self_sqrt (hμ_pos j₁).le
            have hs0 : Real.sqrt (μ j₁) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos j₁)).ne'
            field_simp [hs0]; linarith
          · simp [h]
    have hSigHr : (Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * H_r = H_r * D_sig_r := by
      have hΛ_eq : Λ = H_r * Matrix.diagonal (fun j => Real.sqrt (μ j)) := by
        dsimp [H_r]; rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        have hd1 : Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹ * Real.sqrt (μ j)) = 1 := by
          ext j₁ j₂; by_cases h : j₁ = j₂
          · subst h; simp [(Real.sqrt_pos.mpr (hμ_pos j₁)).ne']
          · simp [h]
        rw [hd1, Matrix.mul_one]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc Λ Λᵀ H_r]
      have hΛTHr : Λᵀ * H_r = Matrix.diagonal (fun j => Real.sqrt (μ j)) := by
        dsimp [H_r]; rw [← Matrix.mul_assoc, hΛTΛ, Matrix.diagonal_mul_diagonal]
        congr 1; funext j
        have hs0 : Real.sqrt (μ j) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos j)).ne'
        have hsq := Real.mul_self_sqrt (hμ_pos j).le
        field_simp [hs0]; linarith
      rw [hΛTHr]
      conv_lhs => arg 1; rw [hΛ_eq]
      rw [Matrix.mul_assoc H_r, Matrix.diagonal_mul_diagonal]
      have hd_mu : (fun j => Real.sqrt (μ j) * Real.sqrt (μ j)) = μ :=
        funext fun j => Real.mul_self_sqrt (hμ_pos j).le
      rw [hd_mu]
      ext a j
      simp [D_sig_r, Matrix.mul_diagonal, add_mul, mul_comm]
    -- The population limit: D_sig_inv_sqrt * H_rᵀ * Λ *ᵥ β = diag((1 + σ² μ⁻¹)^{-1/2}) *ᵥ β
    have hpop_limit : (D_sig_inv_sqrt * H_rᵀ * Λ) *ᵥ β =
        Matrix.diagonal (fun j => (Real.sqrt (1 + σ2 * (μ j)⁻¹))⁻¹) *ᵥ β := by
      congr 1
      dsimp [D_sig_inv_sqrt, H_r]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      have hassoc : Matrix.diagonal (fun j => (Real.sqrt (μ j + σ2))⁻¹) *
          (Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹) * Λᵀ) * Λ =
          Matrix.diagonal (fun j => (Real.sqrt (μ j + σ2))⁻¹) *
            Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹) * (Λᵀ * Λ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hΛTΛ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      have hμj_pos : 0 < μ j := hμ_pos j
      have hsum_pos : 0 < μ j + σ2 := by linarith
      have hratio : (μ j + σ2) / μ j = 1 + σ2 * (μ j)⁻¹ := by
        rw [add_div, div_self hμj_pos.ne', div_eq_mul_inv]
      rw [← hratio, Real.sqrt_div hsum_pos.le]
      have hs1 : Real.sqrt (μ j) ≠ 0 := (Real.sqrt_pos.mpr hμj_pos).ne'
      have hs2 : Real.sqrt (μ j + σ2) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
      have hsq : Real.sqrt (μ j) * Real.sqrt (μ j) = μ j := Real.mul_self_sqrt hμj_pos.le
      field_simp [hs1, hs2]
      linarith
    refine ⟨hHrTHr, hSigHr, hpop_limit, ?_⟩
    -- Feasible PCA convergence.
    intro U_hat d_hat X SigHat hUhat hSigU hRayleigh Fhat_pca betaHat_pca sgn
    -- Complete H_r to a full k × k orthogonal eigenbasis H_full of SigmaMat = Λ Λᵀ + σ² I_k.
    let S_col : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
      Submodule.span ℝ (Set.range fun j : Fin r => WithLp.toLp 2 (fun a => H_r a j))
    have hdim_Scol : Module.finrank ℝ S_col = r := by
      have hli : LinearIndependent ℝ (fun j : Fin r => WithLp.toLp 2 (fun a => H_r a j)) := by
        refine Orthonormal.linearIndependent ?_
        rw [orthonormal_iff_ite]
        intro j₁ j₂
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        have hc := congr_fun (congr_fun hHrTHr j₁) j₂
        simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hc
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hdim_perp : Module.finrank ℝ S_colᗮ = k - r := by
      have htot := Submodule.finrank_add_finrank_orthogonal S_col
      rw [finrank_euclideanSpace_fin, hdim_Scol] at htot
      omega
    let bPerp : OrthonormalBasis (Fin (k - r)) ℝ S_colᗮ :=
      (stdOrthonormalBasis ℝ S_colᗮ).reindex (Fintype.equivOfCardEq (by simp [hdim_perp]))
    let H_full : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a (i : Fin k) =>
      if hi : i.1 < r then H_r a ⟨i.1, hi⟩ else (bPerp ⟨i.1 - r, by omega⟩ : EuclideanSpace ℝ (Fin k)).ofLp a
    let d_full : Fin k → ℝ := fun i => if hi : i.1 < r then μ ⟨i.1, hi⟩ + σ2 else σ2
    have hHfull_orth : H_fullᵀ * H_full = 1 := by
      ext i₁ i₂
      simp only [H_full, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases h1 : i₁.1 < r <;> by_cases h2 : i₂.1 < r
      · simp only [h1, h2, ↓reduceDIte]
        have hc := congr_fun (congr_fun hHrTHr ⟨i₁.1, h1⟩) ⟨i₂.1, h2⟩
        have heq_iff : (⟨i₁.1, h1⟩ : Fin r) = ⟨i₂.1, h2⟩ ↔ i₁ = i₂ := by
          constructor
          · intro h; ext; exact Fin.mk.inj h
          · rintro rfl; rfl
        simpa [Matrix.mul_apply, Matrix.one_apply, heq_iff] using hc
      · simp only [h1, h2, ↓reduceDIte]
        have hne : i₁ ≠ i₂ := fun hc => h2 (hc ▸ h1)
        simp only [hne, ↓reduceIte]
        let v1 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun a => H_r a ⟨i₁.1, h1⟩)
        have hv1_mem : v1 ∈ S_col := Submodule.subset_span ⟨⟨i₁.1, h1⟩, rfl⟩
        have horth := (bPerp ⟨i₂.1 - r, by omega⟩).2 v1 hv1_mem
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
        simpa [v1, dotProduct] using horth
      · simp only [h1, h2, ↓reduceDIte]
        have hne : i₁ ≠ i₂ := fun hc => h1 (hc.symm ▸ h2)
        simp only [hne, ↓reduceIte]
        let v2 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun a => H_r a ⟨i₂.1, h2⟩)
        have hv2_mem : v2 ∈ S_col := Submodule.subset_span ⟨⟨i₂.1, h2⟩, rfl⟩
        have horth := (bPerp ⟨i₁.1 - r, by omega⟩).2 v2 hv2_mem
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
        simpa [v2, dotProduct] using horth
      · simp only [h1, h2, ↓reduceDIte]
        have hor := bPerp.orthonormal
        rw [orthonormal_iff_ite] at hor
        have h12 := hor ⟨i₁.1 - r, by omega⟩ ⟨i₂.1 - r, by omega⟩
        have hcoe : ⟪(bPerp ⟨i₁.1 - r, by omega⟩ : EuclideanSpace ℝ (Fin k)),
            (bPerp ⟨i₂.1 - r, by omega⟩ : EuclideanSpace ℝ (Fin k))⟫ =
            ⟪bPerp ⟨i₁.1 - r, by omega⟩, bPerp ⟨i₂.1 - r, by omega⟩⟫ := rfl
        rw [← hcoe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h12
        have heq_iff : (⟨i₁.1 - r, by omega⟩ : Fin (k - r)) = ⟨i₂.1 - r, by omega⟩ ↔ i₁ = i₂ := by
          constructor
          · intro h; ext; have := Fin.mk.inj h; omega
          · rintro rfl; rfl
        simpa [dotProduct, heq_iff] using h12
    have hd_full_anti : Antitone d_full := by
      intro i₁ i₂ hle
      dsimp [d_full]
      by_cases h1 : i₁.1 < r <;> by_cases h2 : i₂.1 < r
      · simp only [h1, h2, ↓reduceDIte]
        rcases eq_or_lt_of_le (show i₁.1 ≤ i₂.1 from hle) with heq | hlt
        · have hf : (⟨i₁.1, h1⟩ : Fin r) = ⟨i₂.1, h2⟩ := Fin.ext heq
          rw [hf]
        · linarith [hμ_strict (show (⟨i₁.1, h1⟩ : Fin r) < ⟨i₂.1, h2⟩ from hlt)]
      · simp only [h1, h2, ↓reduceDIte]; linarith [hμ_pos ⟨i₁.1, h1⟩]
      · exfalso; change i₁.1 ≤ i₂.1 at hle; omega
      · simp [h1, h2]
    have hHfull_HHt : H_full * H_fullᵀ = 1 := by
      have hd : IsUnit H_full.det := by
        have h1 : H_fullᵀ.det * H_full.det = 1 := by rw [← Matrix.det_mul, hHfull_orth, Matrix.det_one]
        rw [Matrix.det_transpose] at h1
        exact Ne.isUnit fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      rw [← Matrix.inv_eq_left_inv hHfull_orth, Matrix.mul_nonsing_inv H_full hd]
    have hSig_spec : Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ) =
        H_full * Matrix.diagonal d_full * H_fullᵀ := by
      have hSH : (Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * H_full =
          H_full * Matrix.diagonal d_full := by
        ext a i
        rw [Matrix.mul_diagonal]
        by_cases hi : i.1 < r
        · have hcol : ∀ b : Fin k, H_full b i = H_r b ⟨i.1, hi⟩ :=
            fun b => by simp [H_full, hi]
          have hc := congr_fun (congr_fun hSigHr a) ⟨i.1, hi⟩
          rw [Matrix.mul_diagonal] at hc
          simp only [Matrix.mul_apply] at hc ⊢
          simp_rw [hcol]
          simpa [H_full, d_full, D_sig_r, hi] using hc
        · -- For i ≥ r, col i of H_full is orthogonal to col(H_r) = col(Λ), so Λᵀ * col_i = 0.
          have hcol : (fun b => H_full b i) =
              fun b => (bPerp ⟨i.1 - r, by omega⟩ : EuclideanSpace ℝ (Fin k)).ofLp b :=
            funext fun b => by simp [H_full, hi]
          have hΛT_col : Λᵀ *ᵥ (fun b => H_full b i) = 0 := by
            have hΛ_Hr : Λ = H_r * Matrix.diagonal (fun j => Real.sqrt (μ j)) := by
              dsimp [H_r]; rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
              have hd1 : Matrix.diagonal (fun j => (Real.sqrt (μ j))⁻¹ * Real.sqrt (μ j)) = 1 := by
                ext j₁ j₂; by_cases h : j₁ = j₂
                · subst h; simp [(Real.sqrt_pos.mpr (hμ_pos j₁)).ne']
                · simp [h]
              rw [hd1, Matrix.mul_one]
            have hHrT_col : H_rᵀ *ᵥ (fun b => H_full b i) = 0 := by
              ext j
              let vj : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun b => H_r b j)
              have hvj_mem : vj ∈ S_col := Submodule.subset_span ⟨j, rfl⟩
              have horth := (bPerp ⟨i.1 - r, by omega⟩).2 vj hvj_mem
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
              rw [hcol]
              simpa [vj, Matrix.mulVec, dotProduct] using horth
            rw [hΛ_Hr, Matrix.transpose_mul,
              ← Matrix.mulVec_mulVec (fun b => H_full b i) (Matrix.diagonal (fun j => Real.sqrt (μ j)))ᵀ H_rᵀ,
              hHrT_col, Matrix.mulVec_zero]
          have hmul_i : ((Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ fun b => H_full b i) a =
              σ2 * H_full a i := by
            rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec (fun b => H_full b i) Λ Λᵀ,
              hΛT_col, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec, zero_add,
              Pi.smul_apply, smul_eq_mul]
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, d_full, hi, mul_comm] using hmul_i
      calc Λ * Λᵀ + σ2 • 1
        _ = (Λ * Λᵀ + σ2 • 1) * (H_full * H_fullᵀ) := by rw [hHfull_HHt, Matrix.mul_one]
        _ = H_full * Matrix.diagonal d_full * H_fullᵀ := by
          rw [← Matrix.mul_assoc, hSH]
    -- By sequential projector convergence (for each m = 1..r), EVERY rank-1 projector u_j u_jᵀ →p h_j h_jᵀ.
    obtain ⟨hSXX_raw, hYX_inm⟩ := hXY_SXX_inm Λ
    have hSigHat_inm : TendstoInMeasure P SigHat atTop
        (fun _ => Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
      rwa [← hΨ_eq]
    have hcol_proj_inm : ∀ j : Fin r,
        TendstoInMeasure P
          (fun n ω => Matrix.vecMulVec (fun a => U_hat n ω a j) (fun a => U_hat n ω a j))
          atTop (fun _ => Matrix.vecMulVec (fun a => H_r a j) (fun a => H_r a j)) := by
      -- Notice: for m = j + 1, U_m * U_mᵀ - U_{m-1} * U_{m-1}ᵀ = u_j u_jᵀ.
      -- And for EVERY m ∈ {1, ..., r}: if m < k, `rank_r_projector_perturbation` applies since
      -- d_full(m-1) > d_full(m) (by StrictAnti μ for m < r, and μ_{r-1} > 0 for m = r < k).
      -- And if m = k (which only happens when m = r = k), U_k * U_kᵀ = I_k = H_k * H_kᵀ identically.
      have hcum_inm : ∀ (m : ℕ) (hmr : m ≤ r),
          TendstoInMeasure P
            (fun n ω => (U_hat n ω).submatrix id (Fin.castLE hmr) *
              ((U_hat n ω).submatrix id (Fin.castLE hmr))ᵀ)
            atTop
            (fun _ => (H_r.submatrix id (Fin.castLE hmr)) *
              (H_r.submatrix id (Fin.castLE hmr))ᵀ) := by
        intro m hmr
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have h0 : ∀ n ω, (U_hat n ω).submatrix id (Fin.castLE hmr) *
              ((U_hat n ω).submatrix id (Fin.castLE hmr))ᵀ = 0 := fun _ _ => by
            ext a b; simp [Matrix.mul_apply]
          have h0' : (H_r.submatrix id (Fin.castLE hmr)) *
              (H_r.submatrix id (Fin.castLE hmr))ᵀ = 0 := by
            ext a b; simp [Matrix.mul_apply]
          rw [h0']
          exact (rrr_tendstoInMeasure_const_fn (P := P)
            (0 : Matrix (Fin k) (Fin k) ℝ)).congr
            (fun n => Eventually.of_forall fun ω => (h0 n ω).symm)
            (Eventually.of_forall fun _ => rfl)
        · have hmk : m ≤ k := hmr.trans hrk
          rcases Nat.eq_or_lt_of_le hmk with hmk_eq | hmk_lt
          · -- m = k (so m = r = k): both U_m and H_m are k × k orthogonal, so U_m U_mᵀ = 1 = H_m H_mᵀ.
            have hmr_eq : m = r := le_antisymm hmr (hmk_eq ▸ hrk)
            subst hmr_eq; subst hmk_eq
            have hcast_id : Fin.castLE (le_rfl : m ≤ m) = id := by ext j; rfl
            have hU1 : ∀ n ω, (U_hat n ω).submatrix id (Fin.castLE le_rfl) *
                ((U_hat n ω).submatrix id (Fin.castLE le_rfl))ᵀ = 1 := by
              intro n ω
              rw [hcast_id, Matrix.submatrix_id_id]
              have hd : IsUnit (U_hat n ω).det := by
                have h1 : (U_hat n ω)ᵀ.det * (U_hat n ω).det = 1 := by
                  rw [← Matrix.det_mul, hUhat n ω, Matrix.det_one]
                rw [Matrix.det_transpose] at h1
                exact Ne.isUnit fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
              rw [← Matrix.inv_eq_left_inv (hUhat n ω), Matrix.mul_nonsing_inv _ hd]
            have hH1 : (H_r.submatrix id (Fin.castLE le_rfl)) *
                (H_r.submatrix id (Fin.castLE le_rfl))ᵀ = 1 := by
              rw [hcast_id, Matrix.submatrix_id_id]
              have hd : IsUnit H_r.det := by
                have h1 : H_rᵀ.det * H_r.det = 1 := by rw [← Matrix.det_mul, hHrTHr, Matrix.det_one]
                rw [Matrix.det_transpose] at h1
                exact Ne.isUnit fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
              rw [← Matrix.inv_eq_left_inv hHrTHr, Matrix.mul_nonsing_inv _ hd]
            rw [hH1]
            exact (rrr_tendstoInMeasure_const_fn (P := P)
              (1 : Matrix (Fin m) (Fin m) ℝ)).congr
              (fun n => Eventually.of_forall fun ω => (hU1 n ω).symm)
              (Eventually.of_forall fun _ => rfl)
          · -- m < k: eigengap d_full(m-1) > d_full(m) holds.
            have hgap_m : d_full ⟨m, hmk_lt⟩ < d_full ⟨m - 1, by omega⟩ := by
              have hm1_lt : m - 1 < r := by omega
              dsimp [d_full]
              simp only [hm1_lt, ↓reduceDIte]
              by_cases hmr_lt : m < r
              · simp only [hmr_lt, ↓reduceDIte]
                linarith [hμ_strict (show (⟨m - 1, hm1_lt⟩ : Fin r) < ⟨m, hmr_lt⟩ by
                  change m - 1 < m; omega)]
              · simp only [hmr_lt, ↓reduceDIte]
                linarith [hμ_pos ⟨m - 1, hm1_lt⟩]
            have hgap_pos : 0 < d_full ⟨m - 1, by omega⟩ - d_full ⟨m, hmk_lt⟩ := sub_pos.mpr hgap_m
            have hHm_eq : H_full.submatrix id (Fin.castLE hmk_lt.le) =
                H_r.submatrix id (Fin.castLE hmr) := by
              ext a j
              change H_full a ⟨j.1, by omega⟩ = H_r a ⟨j.1, by omega⟩
              simp [H_full, lt_of_lt_of_le j.2 hmr]
            rw [Ch07.tendstoInMeasure_matrix_iff_entry]
            intro a b
            rw [tendstoInMeasure_iff_norm]
            intro ε hε
            let δ_m : ℝ := (d_full ⟨m - 1, by omega⟩ - d_full ⟨m, hmk_lt⟩) * ε ^ 2 /
              (4 * (m : ℝ) + 1)
            have hδ_pos : 0 < δ_m := by positivity
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              ((tendstoInMeasure_iff_norm.mp hSigHat_inm) δ_m hδ_pos)
              (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
            let U_m := (U_hat n ω).submatrix id (Fin.castLE hmr)
            let H_m := H_r.submatrix id (Fin.castLE hmr)
            change ε ≤ ‖(U_m * U_mᵀ) a b - (H_m * H_mᵀ) a b‖ at hω
            change δ_m ≤ ‖SigHat n ω - (Λ * Λᵀ + σ2 • 1)‖
            by_contra hlt
            have hlt' : ‖SigHat n ω - (Λ * Λᵀ + σ2 • 1)‖ < δ_m := not_le.mp hlt
            have hUm_orth : U_mᵀ * U_m = 1 := by
              ext j₁ j₂
              have hc := congr_fun (congr_fun (hUhat n ω) (Fin.castLE hmr j₁)) (Fin.castLE hmr j₂)
              simpa [U_m, Matrix.mul_apply, Matrix.one_apply,
                (Fin.castLE_injective hmr).eq_iff] using hc
            have hpert := rank_r_projector_perturbation hm_pos hmk_lt hHfull_orth hd_full_anti
              hSig_spec hUm_orth (by rw [hHm_eq]; exact hRayleigh n ω m hm_pos hmr)
            dsimp only at hpert
            rw [hHm_eq] at hpert
            have hentry_le : ((U_m * U_mᵀ - H_m * H_mᵀ) a b) ^ 2 ≤ ‖U_m * U_mᵀ - H_m * H_mᵀ‖ ^ 2 :=
              matrix_entry_sq_le_frob_sq (U_m * U_mᵀ - H_m * H_mᵀ) a b
            have hε2_le : ε ^ 2 ≤ ((U_m * U_mᵀ - H_m * H_mᵀ) a b) ^ 2 := by
              rw [Real.norm_eq_abs] at hω
              rw [Matrix.sub_apply]
              exact sq_le_sq.mpr (by rwa [abs_of_pos hε])
            have hden_pos : 0 < 4 * (m : ℝ) + 1 := by positivity
            have h4m_lt : 4 * (m : ℝ) * ‖SigHat n ω - (Λ * Λᵀ + σ2 • 1)‖ <
                (d_full ⟨m - 1, by omega⟩ - d_full ⟨m, hmk_lt⟩) * ε ^ 2 := by
              calc 4 * (m : ℝ) * ‖SigHat n ω - (Λ * Λᵀ + σ2 • 1)‖
                _ ≤ 4 * (m : ℝ) * δ_m := mul_le_mul_of_nonneg_left hlt'.le (by positivity)
                _ = (d_full ⟨m - 1, by omega⟩ - d_full ⟨m, hmk_lt⟩) * ε ^ 2 *
                      (4 * (m : ℝ) / (4 * (m : ℝ) + 1)) := by dsimp [δ_m]; ring
                _ < (d_full ⟨m - 1, by omega⟩ - d_full ⟨m, hmk_lt⟩) * ε ^ 2 * 1 := by
                  refine mul_lt_mul_of_pos_left ?_ (mul_pos hgap_pos (sq_pos_of_pos hε))
                  rw [div_lt_one hden_pos]; linarith
                _ = _ := mul_one _
            have hlow_ε := mul_le_mul_of_nonneg_left (hε2_le.trans hentry_le) hgap_pos.le
            linarith [hpert, h4m_lt, hlow_ε]
      intro j
      have hj1 : j.1 + 1 ≤ r := j.2
      have hj0 : j.1 ≤ r := j.2.le
      have hsub := rrr_tendstoInMeasure_sub_const (hcum_inm (j.1 + 1) hj1) (hcum_inm j.1 hj0)
      have hdiff_mat : ∀ M : Matrix (Fin k) (Fin r) ℝ,
          (M.submatrix id (Fin.castLE hj1)) * (M.submatrix id (Fin.castLE hj1))ᵀ -
            (M.submatrix id (Fin.castLE hj0)) * (M.submatrix id (Fin.castLE hj0))ᵀ =
          Matrix.vecMulVec (fun a => M a j) (fun a => M a j) := by
        intro M; ext a b
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.submatrix_apply, id_eq, Fin.sum_univ_castSucc, Matrix.vecMulVec_apply]
        have hcast_last : Fin.castLE hj1 (Fin.last j.1) = j := by ext; rfl
        have hcast_succ : ∀ t : Fin j.1, Fin.castLE hj1 (Fin.castSucc t) = Fin.castLE hj0 t :=
          fun _ => rfl
        simp_rw [hcast_succ, hcast_last]
        ring
      exact hsub.congr (fun n => Eventually.of_forall fun ω => hdiff_mat (U_hat n ω))
        (Eventually.of_forall fun _ => hdiff_mat H_r)
    -- Deduce sign-aligned eigenvector convergence: sgn_{n,j} • u_{n,j} →p h_j AND d_hat_{n,j} →p μ_j + σ².
    have hsgn_col_inm : ∀ j : Fin r,
        (∀ a : Fin k, TendstoInMeasure P
          (fun n ω => sgn n ω j * U_hat n ω a j) atTop (fun _ => H_r a j)) ∧
        TendstoInMeasure P (fun n ω => d_hat n ω j) atTop (fun _ => μ j + σ2) := by
      intro j
      let P_j : Matrix (Fin k) (Fin k) ℝ := Matrix.vecMulVec (fun a => H_r a j) (fun a => H_r a j)
      let P_hat_j : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
        fun n ω => Matrix.vecMulVec (fun a => U_hat n ω a j) (fun a => U_hat n ω a j)
      -- First: d_hat_{n,j} = tr(SigHat_n * P_hat_j) →p tr(SigmaMat * P_j) = μ_j + σ².
      have hdhat_eq : ∀ n ω, d_hat n ω j = Matrix.trace (SigHat n ω * P_hat_j n ω) := by
        intro n ω
        have hcol : ∑ b : Fin k, (SigHat n ω * U_hat n ω) b j * U_hat n ω b j = d_hat n ω j := by
          simp_rw [hSigU n ω, Matrix.mul_diagonal]
          have hc : ∑ b : Fin k, U_hat n ω b j * U_hat n ω b j = 1 := by
            simpa [Matrix.mul_apply] using congr_fun (congr_fun (hUhat n ω) j) j
          calc ∑ b : Fin k, (U_hat n ω b j * d_hat n ω j) * U_hat n ω b j
            _ = d_hat n ω j * ∑ b : Fin k, U_hat n ω b j * U_hat n ω b j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            _ = d_hat n ω j := by rw [hc, mul_one]
        rw [← hcol]
        simp only [P_hat_j, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.vecMulVec_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      have hdpop_eq : Matrix.trace ((Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * P_j) =
          μ j + σ2 := by
        have hcol : ∑ b : Fin k, ((Λ * Λᵀ + σ2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * H_r) b j * H_r b j =
            μ j + σ2 := by
          simp_rw [hSigHr]
          dsimp [D_sig_r]
          simp_rw [Matrix.mul_diagonal]
          have hc : ∑ b : Fin k, H_r b j * H_r b j = 1 := by
            simpa [Matrix.mul_apply] using congr_fun (congr_fun hHrTHr j) j
          calc ∑ b : Fin k, (H_r b j * (μ j + σ2)) * H_r b j
            _ = (μ j + σ2) * ∑ b : Fin k, H_r b j * H_r b j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            _ = μ j + σ2 := by rw [hc, mul_one]
        rw [← hcol]
        simp only [P_j, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      have htr_cont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => Matrix.trace M) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact continuous_finsetSum Finset.univ fun a _ => continuous_matrix_entry a a
      have hd_inm := tendstoInMeasure_comp_continuousAt_const htr_cont.continuousAt
        (rrr_tendstoInMeasure_matrix_mul_const hSigHat_inm (hcol_proj_inm j))
      rw [hdpop_eq] at hd_inm
      have hd_inm' := hd_inm.congr (fun n => Eventually.of_forall fun ω => (hdhat_eq n ω).symm)
        (Eventually.of_forall fun _ => rfl)
      -- Second: for unit vectors u, h ∈ ℝ^k, ‖sgn(h ⬝ᵥ u) • u - h‖₂² = 2 * (1 - |h ⬝ᵥ u|) ≤ 2 * (1 - (h ⬝ᵥ u)²) = ‖u uᵀ - h hᵀ‖_F².
      refine ⟨fun a => ?_, hd_inm'⟩
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendstoInMeasure_iff_norm.mp (hcol_proj_inm j)) ε hε)
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      change ε ≤ ‖sgn n ω j * U_hat n ω a j - H_r a j‖ at hω
      change ε ≤ ‖P_hat_j n ω - P_j‖
      let uj : Fin k → ℝ := fun b => U_hat n ω b j
      let hj : Fin k → ℝ := fun b => H_r b j
      have huj_sq : ∑ b : Fin k, (uj b) ^ 2 = 1 := by
        simpa [uj, Matrix.mul_apply, sq] using congr_fun (congr_fun (hUhat n ω) j) j
      have hhj_sq : ∑ b : Fin k, (hj b) ^ 2 = 1 := by
        simpa [hj, Matrix.mul_apply, sq] using congr_fun (congr_fun hHrTHr j) j
      let c_in : ℝ := (H_rᵀ * U_hat n ω) j j
      have hcin_eq : c_in = ∑ b : Fin k, hj b * uj b := by simp [c_in, hj, uj, Matrix.mul_apply]
      have hsgn_cin : sgn n ω j * c_in = |c_in| := by
        dsimp [sgn, c_in]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
      have hsgn_sq : (sgn n ω j) ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have habs_le1 : |c_in| ≤ 1 := by
        let vu : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 uj
        let vh : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 hj
        have hnu : ‖vu‖ = 1 := by
          have hs : ‖vu‖ ^ 2 = 1 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simpa [vu] using huj_sq
          rw [← Real.sqrt_sq (norm_nonneg vu), hs, Real.sqrt_one]
        have hnh : ‖vh‖ = 1 := by
          have hs : ‖vh‖ ^ 2 = 1 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simpa [vh] using hhj_sq
          rw [← Real.sqrt_sq (norm_nonneg vh), hs, Real.sqrt_one]
        have hin : ⟪vh, vu⟫ = c_in := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hcin_eq]
          rfl
        have hcs := abs_real_inner_le_norm vh vu
        rwa [hin, hnh, hnu, one_mul] at hcs
      have hvec_sq_le_proj : (sgn n ω j * uj a - hj a) ^ 2 ≤ ‖P_hat_j n ω - P_j‖ ^ 2 := by
        have hterm_le : (sgn n ω j * uj a - hj a) ^ 2 ≤
            ∑ b : Fin k, (sgn n ω j * uj b - hj b) ^ 2 :=
          Finset.single_le_sum (f := fun b : Fin k => (sgn n ω j * uj b - hj b) ^ 2)
            (fun b _ => sq_nonneg _) (Finset.mem_univ a)
        have hvec_sum : ∑ b : Fin k, (sgn n ω j * uj b - hj b) ^ 2 = 2 * (1 - |c_in|) := by
          have hp : ∀ b : Fin k, (sgn n ω j * uj b - hj b) ^ 2 =
              (sgn n ω j) ^ 2 * (uj b) ^ 2 - 2 * (sgn n ω j * (hj b * uj b)) + (hj b) ^ 2 :=
            fun _ => by ring
          simp_rw [hp, hsgn_sq, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, huj_sq, hhj_sq, ← hcin_eq, hsgn_cin]
          ring
        have hproj_sq : ‖P_hat_j n ω - P_j‖ ^ 2 = 2 * (1 - c_in ^ 2) := by
          rw [frob_norm_sq_eq_trace]
          have hp : ∀ b₁ b₂ : Fin k,
              (uj b₁ * uj b₂ - hj b₁ * hj b₂) ^ 2 =
                (uj b₁) ^ 2 * (uj b₂) ^ 2 - 2 * ((hj b₁ * uj b₁) * (hj b₂ * uj b₂)) +
                  (hj b₁) ^ 2 * (hj b₂) ^ 2 := fun _ _ => by ring
          have htr : ((P_hat_j n ω - P_j)ᵀ * (P_hat_j n ω - P_j)).trace =
              ∑ b₁ : Fin k, ∑ b₂ : Fin k, (uj b₁ * uj b₂ - hj b₁ * hj b₂) ^ 2 := by
            simp only [P_hat_j, P_j, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, sq]
            exact Finset.sum_comm
          rw [htr]
          simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
          rw [huj_sq, hhj_sq, ← hcin_eq]; ring
        have hcin_sq : c_in ^ 2 = |c_in| * |c_in| := by rw [← sq_abs, sq]
        have h1_sub : 1 - |c_in| ≤ 1 - c_in ^ 2 := by
          have hmul : |c_in| * |c_in| ≤ 1 * |c_in| :=
            mul_le_mul_of_nonneg_right habs_le1 (abs_nonneg c_in)
          linarith [hcin_sq, hmul]
        linarith [hterm_le, hvec_sum, hproj_sq, h1_sub]
      have hε2 : ε ^ 2 ≤ (sgn n ω j * uj a - hj a) ^ 2 := by
        rw [Real.norm_eq_abs] at hω
        exact sq_le_sq.mpr (by rwa [abs_of_pos hε])
      have hsq_le := hε2.trans hvec_sq_le_proj
      rw [← Real.sqrt_sq hε.le, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    -- Finally, invoke `feasible_pca_ols_tail`.
    exact feasible_pca_ols_tail hr1 hσ2 hμ_strict hμ_pos hUhat hSigU hYX_inm
      hsgn_col_inm hpop_limit

/-- ECON Result (11.16 sequential consistency of factor-augmented regression).
Sequential `(n → ∞, then k → ∞)` Consistency of Factor-Augmented Regression under
`Assumption11_1 Lam Psi`:
Setting `D_k = Λ_k' Λ_k` and `β*_k = (I_r + D_k⁻¹ Λ_k' Ψ_k Λ_k D_k⁻¹)⁻¹ *ᵥ β` (the `n → ∞`
probability limit from `Result 11.16`), as `k → ∞`:
(1) `D_k⁻¹ Λ_k' Ψ_k Λ_k D_k⁻¹ → 0` entrywise and in Frobenius norm.
(2) `β*_k → β` in `EuclideanSpace ℝ (Fin r)`. -/
theorem result_11_16_sequential_consistency_factor_augmented {r : ℕ}
    {Lam : ∀ k : ℕ, Matrix (Fin k) (Fin r) ℝ}
    {Psi : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ}
    (hAssump : Assumption11_1 Lam Psi)
    (β : Fin r → ℝ) :
    let D : ℕ → Matrix (Fin r) (Fin r) ℝ := fun k => (Lam k)ᵀ * Lam k
    let M : ℕ → Matrix (Fin r) (Fin r) ℝ :=
      fun k => (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹
    let betaStar : ℕ → EuclideanSpace ℝ (Fin r) :=
      fun k => WithLp.toLp 2 ((1 + M k)⁻¹ *ᵥ β)
    Tendsto M atTop (𝓝 0) ∧
      Tendsto betaStar atTop (𝓝 (WithLp.toLp 2 β)) := by
  intro D M betaStar
  obtain ⟨B, hB_nn, hPsi_bd⟩ := hAssump.bounded_Psi
  obtain ⟨c, hc_top, hLam_lb⟩ := hAssump.pervasive_Lam
  have hev_pos : ∀ᶠ k in atTop, 0 < c k := (Filter.tendsto_atTop.mp hc_top 1).mono fun k hk =>
    lt_of_lt_of_le zero_lt_one hk
  -- Every entry |M k a b| ≤ B / c k → 0.
  have hM_tendsto : Tendsto M atTop (𝓝 0) := by
    refine tendsto_matrix_of_entry fun a b => ?_
    simp only [Matrix.zero_apply]
    have hupper : Tendsto (fun k : ℕ => B / c k) atTop (𝓝 0) := by
      have hinv0 := Filter.Tendsto.inv_tendsto_atTop hc_top
      simpa [div_eq_mul_inv] using hinv0.const_mul B
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hev_pos] with k hck
    obtain ⟨hDk_pd, hqb⟩ := assumption11_1_quad_bound hB_nn hAssump.psd_Psi hPsi_bd hLam_lb hck
    have hDsym : (D k)ᵀ = D k := hDk_pd.isHermitian.isSymm.eq
    have hDinv_sym : ((D k)⁻¹)ᵀ = (D k)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hDsym]
    have hMk_psd : (M k).PosSemidef := by
      have hc := (hAssump.psd_Psi k).conjTranspose_mul_mul_same (Lam k * (D k)⁻¹)
      simpa [M, conjTranspose_eq_transpose_of_trivial, hDinv_sym, Matrix.mul_assoc] using hc
    have hMk_sym : (M k)ᵀ = M k := hMk_psd.isHermitian.isSymm.eq
    -- For PSD symmetric M_k, |M_k a b| ≤ (M_k a a + M_k b b) / 2 ≤ B / c_k.
    have haa : M k a a ≤ B / c k := by
      have hb1 := (hqb (Pi.single a 1)).2
      have h1 : (Pi.single a (1 : ℝ)) ⬝ᵥ (Pi.single a (1 : ℝ)) = 1 := by
        simp [dotProduct, Pi.single_apply]
      rwa [h1, mul_one, show (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹ = M k from rfl,
        quad_single_one (M k) a] at hb1
    have hbb : M k b b ≤ B / c k := by
      have hb1 := (hqb (Pi.single b 1)).2
      have h1 : (Pi.single b (1 : ℝ)) ⬝ᵥ (Pi.single b (1 : ℝ)) = 1 := by
        simp [dotProduct, Pi.single_apply]
      rwa [h1, mul_one, show (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹ = M k from rfl,
        quad_single_one (M k) b] at hb1
    have hpm1 := (hqb (Pi.single a 1 + Pi.single b 1)).1
    have hpm2 := (hqb (Pi.single a 1 - Pi.single b 1)).1
    rw [show (D k)⁻¹ * (Lam k)ᵀ * Psi k * Lam k * (D k)⁻¹ = M k from rfl] at hpm1 hpm2
    -- Direct 2-point quadratic evaluation: (e_a ± e_b) ⬝ᵥ M_k *ᵥ (e_a ± e_b) = M_k a a ± 2 M_k a b + M_k b b ≥ 0.
    have hexp_plus : (Pi.single a (1 : ℝ) + Pi.single b 1) ⬝ᵥ
        (M k *ᵥ (Pi.single a 1 + Pi.single b 1)) = M k a a + 2 * M k a b + M k b b := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      have hba : M k b a = M k a b := congr_fun (congr_fun hMk_sym a) b
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, hba]; ring
    have hexp_minus : (Pi.single a (1 : ℝ) - Pi.single b 1) ⬝ᵥ
        (M k *ᵥ (Pi.single a 1 - Pi.single b 1)) = M k a a - 2 * M k a b + M k b b := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
      have hba : M k b a = M k a b := congr_fun (congr_fun hMk_sym a) b
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, hba]; ring
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hpm1, hexp_plus, haa, hbb], by linarith [hpm2, hexp_minus, haa, hbb]⟩
  refine ⟨hM_tendsto, ?_⟩
  -- Continuity of Inv.inv at 1 : Matrix (Fin r) (Fin r) ℝ via Ch07.continuousAt_inv_of_posDef.
  have h1M_tendsto : Tendsto (fun k => (1 : Matrix (Fin r) (Fin r) ℝ) + M k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hM_tendsto
  have hinv_tendsto : Tendsto (fun k => ((1 : Matrix (Fin r) (Fin r) ℝ) + M k)⁻¹) atTop (𝓝 1⁻¹) :=
    (Ch07.continuousAt_inv_of_posDef Matrix.PosDef.one).tendsto.comp h1M_tendsto
  rw [inv_one] at hinv_tendsto
  have hact_cont : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => WithLp.toLp 2 (A *ᵥ β)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun b _ =>
      (continuous_matrix_entry a b).mul continuous_const
  have hres := hact_cont.continuousAt.tendsto.comp hinv_tendsto
  rw [Matrix.one_mulVec] at hres
  exact hres

/-! ### Wishart Distribution, Sample Covariance Law & Hotelling `T²` (Section 11.17) -/

/-- ECON Theorem 11.10.
Central Wishart distribution `W_m(d, SigmaMat)` on `m × m` real matrices (Definition 11.2):
the pushforward law of `∑ i : Fin d, (Z_i)(Z_i)'` where `Z_1, ..., Z_d` are mutually independent
`N(0, SigmaMat)` random vectors in `ℝ^m`. -/
def wishartMeasure (d m : ℕ) (SigmaMat : Matrix (Fin m) (Fin m) ℝ) :
    Measure (Matrix (Fin m) (Fin m) ℝ) :=
  (Measure.pi fun _ : Fin d => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).map
    (fun z => ∑ i : Fin d, Matrix.vecMulVec (z i).ofLp (z i).ofLp)

private instance isProbabilityMeasure_wishartMeasure (d m : ℕ)
    (SigmaMat : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure (wishartMeasure d m SigmaMat) := by
  have hmeas : Measurable (fun z : Fin d → EuclideanSpace ℝ (Fin m) =>
      ∑ i : Fin d, Matrix.vecMulVec (z i).ofLp (z i).ofLp) := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun s => ?_
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (((EuclideanSpace.proj r).continuous.measurable.comp (measurable_pi_apply i))).mul
        (((EuclideanSpace.proj s).continuous.measurable.comp (measurable_pi_apply i)))
  refine ⟨?_⟩
  rw [wishartMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma measurable_matrix_det {q : ℕ} :
    Measurable (fun A : Matrix (Fin q) (Fin q) ℝ => A.det) := by
  have heq : (fun A : Matrix (Fin q) (Fin q) ℝ => A.det) =
      fun A => ∑ σ : Equiv.Perm (Fin q), Equiv.Perm.sign σ • ∏ i : Fin q, A (σ i) i := by
    ext A; exact Matrix.det_apply A
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  have hprod : Measurable (fun A : Matrix (Fin q) (Fin q) ℝ => ∏ i : Fin q, A (σ i) i) :=
    Finset.measurable_prod Finset.univ fun i _ => measurable_matrix_entry (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simp only [hs, one_smul]; exact hprod
  · simp only [hs, Units.neg_smul, one_smul]; exact hprod.neg

private lemma measurable_matrix_inv_entry {q : ℕ} (r c : Fin q) :
    Measurable (fun A : Matrix (Fin q) (Fin q) ℝ => A⁻¹ r c) := by
  have heq : (fun A : Matrix (Fin q) (Fin q) ℝ => A⁻¹ r c) =
      fun A => (A.det)⁻¹ * (A.updateRow c (Pi.single r 1)).det := by
    ext A
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [heq]
  refine measurable_matrix_det.inv.mul (measurable_matrix_det.comp ?_)
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  by_cases hic : i = c
  · subst hic
    have hcst : (fun A : Matrix (Fin q) (Fin q) ℝ => A.updateRow i (Pi.single r 1) i j) =
        fun _ => (Pi.single r (1 : ℝ) : Fin q → ℝ) j := by ext A; simp
    rw [hcst]; exact measurable_const
  · have hproj : (fun A : Matrix (Fin q) (Fin q) ℝ => A.updateRow c (Pi.single r 1) i j) =
        fun A => A i j := by ext A; simp [hic]
    rw [hproj]; exact measurable_matrix_entry i j

private lemma exists_orthogonal_first_row {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ,
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ ∀ j : Fin d, Q ⟨0, hd⟩ j = u.ofLp j := by
  classical
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d)))
  have hdim_K : Module.finrank ℝ K = 1 := finrank_span_singleton hu_ne
  have hdim_sum : Module.finrank ℝ K + Module.finrank ℝ (Kᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal K
  have hdim_perp : Module.finrank ℝ (Kᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d - 1 := by omega
  let b_perp : OrthonormalBasis (Fin (d - 1)) ℝ (Kᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
    (stdOrthonormalBasis ℝ (Kᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))).reindex (finCongr hdim_perp)
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i =>
    if hi : (i : ℕ) = 0 then u else (b_perp ⟨(i : ℕ) - 1, by omega⟩ : EuclideanSpace ℝ (Fin d))
  have hv_norm : ∀ i : Fin d, ‖v i‖ = 1 := by
    intro i; dsimp [v]
    split_ifs with hi
    · exact hu
    · exact (Submodule.norm_coe _).trans (b_perp.orthonormal.1 _)
  have hv_orth : ∀ {i k : Fin d}, i ≠ k → ⟪v i, v k⟫ = 0 := by
    intro i k hik; dsimp [v]
    have hu_mem : u ∈ K := Submodule.subset_span (Set.mem_singleton u)
    split_ifs with hi hk
    · exfalso; apply hik; ext; omega
    · exact (b_perp ⟨(k : ℕ) - 1, by omega⟩).2 u hu_mem
    · rw [real_inner_comm]
      exact (b_perp ⟨(i : ℕ) - 1, by omega⟩).2 u hu_mem
    · have hne : (⟨(i : ℕ) - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨(k : ℕ) - 1, by omega⟩ := by
        intro heq; apply hik; ext
        have hval : (i : ℕ) - 1 = (k : ℕ) - 1 := congr_arg Fin.val heq
        omega
      exact b_perp.orthonormal.2 hne
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (v i).ofLp j
  have hQQt : Q * Qᵀ = 1 := by
    ext i k
    have hentry : (Q * Qᵀ) i k = ⟪v i, v k⟫ := by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hentry, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    · simp [hik, hv_orth hik]
  exact ⟨Q, hQQt, mul_eq_one_comm.mp hQQt, fun j => by simp [Q, v]⟩

private lemma map_toEuclideanCLM_multivariateGaussian_iota {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) M μ) (M * S * Mᵀ) := by
  have hT : (M * S * Mᵀ).PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hInt : Integrable (fun x : EuclideanSpace ℝ ι => x) (multivariateGaussian μ S) :=
    ProbabilityTheory.IsGaussian.integrable_id
  have hMemLp : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (multivariateGaussian μ S) := ProbabilityTheory.IsGaussian.memLp_two_id
  refine IsGaussian.ext ?_ ?_
  · simp only [id_eq]
    rw [integral_id_multivariateGaussian, integral_map (by fun_prop) (by fun_prop),
      ContinuousLinearMap.integral_comp_id_comm hInt, integral_id_multivariateGaussian]
  · ext u w
    set_option backward.isDefEq.respectTransparency false in
    have h_adj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (map_star (Matrix.toEuclideanCLM (𝕜 := ℝ)) M).symm
    rw [covarianceBilin_map hMemLp, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hT, h_adj]
    simp only [Matrix.ofLp_toEuclideanCLM]
    have key : ∀ u' w' : ι → ℝ,
        u' ⬝ᵥ (M * S * Mᵀ).mulVec w' = Mᵀ.mulVec u' ⬝ᵥ S.mulVec (Mᵀ.mulVec w') := by
      intro u' w'
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; ext i
      change ∑ j, u' j * M j i = ∑ j, M j i * u' j
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact (key u.ofLp w.ofLp).symm

private lemma measure_prod_map_prod {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    [SigmaFinite (μ₁.map f₁)] [SigmaFinite (μ₂.map f₂)] :
    (μ₁.prod μ₂).map (Prod.map f₁ f₂) = (μ₁.map f₁).prod (μ₂.map f₂) := by
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (hf₁.prodMap hf₂) (hs.prod ht)]
  have hpre : Prod.map f₁ f₂ ⁻¹' (s ×ˢ t) = (f₁ ⁻¹' s) ×ˢ (f₂ ⁻¹' t) := by ext ⟨x, y⟩; rfl
  rw [hpre, Measure.prod_prod, Measure.map_apply hf₁ hs, Measure.map_apply hf₂ ht]

private lemma measure_prod_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    (μ.prod ν).map Prod.swap = ν.prod μ := by
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply measurable_swap (hs.prod ht)]
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext ⟨x, y⟩; simp
  rw [hpre, Measure.prod_prod, mul_comm]

private lemma measure_pi_map_curry_fin (n : ℕ) {κ α : Type*} [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    (Measure.pi fun _ : Fin n × κ => μ).map (fun g (i : Fin n) (a : κ) => g (i, a)) =
      Measure.pi fun _ : Fin n => Measure.pi fun _ : κ => μ := by
  induction n with
  | zero =>
    have hmeas : Measurable (fun (g : Fin 0 × κ → α) (i : Fin 0) (a : κ) => g (i, a)) :=
      Measurable.of_eval fun i => Fin.elim0 i
    let z0 : Fin 0 × κ → α := fun p => Fin.elim0 p.1
    let w0 : Fin 0 → κ → α := fun i => Fin.elim0 i
    rw [Measure.pi_of_empty (fun _ : Fin 0 × κ => μ) z0,
      Measure.pi_of_empty (fun _ : Fin 0 => Measure.pi fun _ : κ => μ) w0,
      Measure.map_dirac' hmeas]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    let e_idx : Fin (n + 1) × κ ≃ κ ⊕ (Fin n × κ) :=
      { toFun := fun p => Fin.cases (.inl p.2) (fun i => .inr (i, p.2)) p.1
        invFun := Sum.elim (fun a => (0, a)) (fun p => (p.1.succ, p.2))
        left_inv := fun ⟨j, a⟩ => by refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun s => by rcases s with a | ⟨i, a⟩ <;> simp }
    have hmp1 := measurePreserving_piCongrLeft (fun _ : κ ⊕ (Fin n × κ) => μ) e_idx
    have hmp2 := measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ (Fin n × κ) => μ)
    let curry_n : (Fin n × κ → α) → (Fin n → κ → α) := fun g i a => g (i, a)
    have hcurry_n_meas : Measurable curry_n :=
      Measurable.of_eval fun i => Measurable.of_eval fun a => measurable_pi_apply (i, a)
    have hcurry_succ_meas : Measurable (fun (g : Fin (n + 1) × κ → α) (j : Fin (n + 1)) (a : κ) => g (j, a)) :=
      Measurable.of_eval fun j => Measurable.of_eval fun a => measurable_pi_apply (j, a)
    let split_fn := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => κ → α) 0
    suffices hsplit :
        ((Measure.pi fun _ : Fin (n + 1) × κ => μ).map
          (fun g (j : Fin (n + 1)) (a : κ) => g (j, a))).map split_fn =
        (Measure.pi fun _ : Fin (n + 1) => Measure.pi fun _ : κ => μ).map split_fn by
      calc (Measure.pi fun _ : Fin (n + 1) × κ => μ).map (fun g j a => g (j, a))
          = (((Measure.pi fun _ : Fin (n + 1) × κ => μ).map
              (fun g j a => g (j, a))).map split_fn).map split_fn.symm := by
              rw [Measure.map_map split_fn.symm.measurable split_fn.measurable,
                split_fn.symm_comp_self, Measure.map_id]
        _ = ((Measure.pi fun _ : Fin (n + 1) => Measure.pi fun _ : κ => μ).map
              split_fn).map split_fn.symm := by rw [hsplit]
        _ = Measure.pi fun _ : Fin (n + 1) => Measure.pi fun _ : κ => μ := by
              rw [Measure.map_map split_fn.symm.measurable split_fn.measurable,
                split_fn.symm_comp_self, Measure.map_id]
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Measure.pi fun _ : κ => μ) 0).map_eq,
      Measure.map_map split_fn.measurable hcurry_succ_meas]
    have hcomp_eq : (split_fn ∘ fun (g : Fin (n + 1) × κ → α) (j : Fin (n + 1)) (a : κ) => g (j, a)) =
        (Prod.map id curry_n) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ (Fin n × κ) => α)) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : κ ⊕ (Fin n × κ) => α) e_idx) := by
      ext g : 1
      refine Prod.ext ?_ ?_
      · ext a
        simp [split_fn, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
          MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e_idx]
      · ext i a
        simp [split_fn, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, curry_n,
          MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e_idx]
        rfl
    rw [hcomp_eq,
      ← Measure.map_map (measurable_id.prodMap hcurry_n_meas)
        ((MeasurableEquiv.sumPiEquivProdPi _).measurable.comp (MeasurableEquiv.piCongrLeft _ e_idx).measurable),
      ← Measure.map_map (MeasurableEquiv.sumPiEquivProdPi _).measurable
        (MeasurableEquiv.piCongrLeft _ e_idx).measurable]
    have hm1 : (Measure.pi fun _ : Fin (n + 1) × κ => μ).map
        (MeasurableEquiv.piCongrLeft (fun _ : κ ⊕ (Fin n × κ) => α) e_idx) =
        Measure.pi fun _ : κ ⊕ (Fin n × κ) => μ := hmp1.map_eq
    have _ : SigmaFinite ((Measure.pi fun _ : κ => μ).map (id : (κ → α) → (κ → α))) := by
      rw [Measure.map_id]; infer_instance
    have _ : SigmaFinite ((Measure.pi fun _ : Fin n × κ => μ).map curry_n) := by
      rw [ih]; infer_instance
    rw [hm1, hmp2.map_eq, measure_prod_map_prod measurable_id hcurry_n_meas,
      Measure.map_id, ih]

private lemma stdGaussian_prod_map_curryLp (n m : ℕ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin m)) 1).map
      (fun x (i : Fin n) => WithLp.toLp 2 (fun a : Fin m => x.ofLp (i, a))) =
      Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  let curryLp : EuclideanSpace ℝ (Fin n × Fin m) → (Fin n → EuclideanSpace ℝ (Fin m)) :=
    fun x i => WithLp.toLp 2 (fun a => x.ofLp (i, a))
  have hcurryLp_meas : Measurable curryLp :=
    Measurable.of_eval fun i => (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun a => (EuclideanSpace.proj (i, a)).continuous.measurable)
  rw [multivariateGaussian_zero_one, ← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n × Fin m),
    Measure.map_map hcurryLp_meas (PiLp.continuous_toLp 2 _).measurable]
  have hcomp : (curryLp ∘ (WithLp.toLp 2 : (Fin n × Fin m → ℝ) → EuclideanSpace ℝ (Fin n × Fin m))) =
      (fun (f : Fin n → Fin m → ℝ) (i : Fin n) => (WithLp.toLp 2 (f i) : EuclideanSpace ℝ (Fin m))) ∘
        (fun (g : Fin n × Fin m → ℝ) (i : Fin n) (a : Fin m) => g (i, a)) := rfl
  have htoLp_pi_meas : Measurable (fun (f : Fin n → Fin m → ℝ) (i : Fin n) =>
      (WithLp.toLp 2 (f i) : EuclideanSpace ℝ (Fin m))) :=
    Measurable.of_eval fun i =>
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply i)
  have hcurry_meas : Measurable (fun (g : Fin n × Fin m → ℝ) (i : Fin n) (a : Fin m) => g (i, a)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun a => measurable_pi_apply (i, a)
  rw [hcomp, ← Measure.map_map htoLp_pi_meas hcurry_meas,
    measure_pi_map_curry_fin n (gaussianReal 0 1)]
  have h1 : ∀ _ : Fin n,
      SigmaFinite ((Measure.pi fun _ : Fin m => gaussianReal 0 1).map
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))) := fun _ => by
    rw [ProbabilityTheory.map_pi_eq_stdGaussian]
    infer_instance
  rw [Measure.pi_map_pi (fun _ => (PiLp.continuous_toLp 2 _).measurable.aemeasurable)]
  congr 1; funext _
  rw [ProbabilityTheory.map_pi_eq_stdGaussian, multivariateGaussian_zero_one]

private lemma pi_multivariateGaussian_map_orth {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * Qᵀ = 1)
    (SigmaMat : Matrix (Fin m) (Fin m) ℝ) :
    (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).map
      (fun z (i : Fin n) => ∑ j : Fin n, Q i j • z j) =
      Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
  let rotQ : (Fin n → EuclideanSpace ℝ (Fin m)) → (Fin n → EuclideanSpace ℝ (Fin m)) :=
    fun z i => ∑ j : Fin n, Q i j • z j
  have hrotQ_meas : Measurable rotQ :=
    Measurable.of_eval fun i =>
      Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).const_smul (Q i j)
  -- Step 1: Standard normal case `SigmaMat = 1`.
  have hstd : (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map rotQ =
      Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    let curryLp : EuclideanSpace ℝ (Fin n × Fin m) → (Fin n → EuclideanSpace ℝ (Fin m)) :=
      fun x i => WithLp.toLp 2 (fun a => x.ofLp (i, a))
    have hcurryLp_meas : Measurable curryLp :=
      Measurable.of_eval fun i => (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun a => (EuclideanSpace.proj (i, a)).continuous.measurable)
    let M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
    have hMMt : M * (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) * Mᵀ = 1 := by
      rw [Matrix.mul_one]
      dsimp [M]
      rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hQ,
        Matrix.transpose_one, Matrix.mul_one, Matrix.one_kronecker_one]
    have hM_law : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin m)) 1).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin m)) 1 := by
      have hm := map_toEuclideanCLM_multivariateGaussian_iota M 0 Matrix.PosSemidef.one
      rw [map_zero, hMMt] at hm
      exact hm
    have hcomm : rotQ ∘ curryLp = curryLp ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
      ext x i a
      simp only [Function.comp_apply, rotQ, curryLp, rrr_euclidean_sum_apply,
        PiLp.smul_apply, smul_eq_mul,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [← stdGaussian_prod_map_curryLp n m, Measure.map_map hrotQ_meas hcurryLp_meas, hcomm,
      ← Measure.map_map hcurryLp_meas (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable,
      hM_law]
  -- Step 2: General `SigmaMat` via coordinatewise `T = toEuclideanCLM (CFC.sqrt SigmaMat)`.
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SigmaMat)
  have hT_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map T =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
    rw [multivariateGaussian_zero_one, multivariateGaussian]
    congr 1; ext x; simp [T]
  have hT_sf : ∀ _ : Fin n,
      SigmaFinite ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map T) := fun _ => by
    rw [hT_map]; infer_instance
  let mapT : (Fin n → EuclideanSpace ℝ (Fin m)) → (Fin n → EuclideanSpace ℝ (Fin m)) :=
    fun z i => T (z i)
  have hmapT_meas : Measurable mapT :=
    Measurable.of_eval fun i => T.continuous.measurable.comp (measurable_pi_apply i)
  have hpi_T : (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map mapT =
      Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
    rw [Measure.pi_map_pi (fun _ => T.continuous.measurable.aemeasurable)]
    congr 1; funext _; exact hT_map
  have hcomm_T : rotQ ∘ mapT = mapT ∘ rotQ := by
    ext z i a
    simp only [Function.comp_apply, rotQ, mapT]
    rw [map_sum]
    simp only [map_smul]
  rw [← hpi_T, Measure.map_map hrotQ_meas hmapT_meas, hcomm_T,
    ← Measure.map_map hmapT_meas hrotQ_meas, hstd]

private lemma wishartMeasure_scale {d m : ℕ} {c : ℝ} (hc : 0 < c)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_psd : SigmaMat.PosSemidef) :
    (wishartMeasure d m SigmaMat).map (fun W => c • W) =
      wishartMeasure d m (c • SigmaMat) := by
  let a : ℝ := Real.sqrt c
  have ha2 : a * a = c := Real.mul_self_sqrt hc.le
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (a • (1 : Matrix (Fin m) (Fin m) ℝ))
  have hL_law : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).map L =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (c • SigmaMat) := by
    have hm := map_toEuclideanCLM_multivariateGaussian_iota
      (a • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 hSig_psd
    have hmat : (a • (1 : Matrix (Fin m) (Fin m) ℝ)) * SigmaMat *
        (a • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ = c • SigmaMat := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, ha2]
    dsimp [L]
    rw [map_zero, hmat] at hm
    exact hm
  have hL_sf : ∀ _ : Fin d,
      SigmaFinite ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).map L) := fun _ => by
    rw [hL_law]; infer_instance
  let scatter : (Fin d → EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ :=
    fun z => ∑ i : Fin d, Matrix.vecMulVec (z i).ofLp (z i).ofLp
  have hscatter_meas : Measurable scatter := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun s => ?_
    simp only [scatter, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (((EuclideanSpace.proj r).continuous.measurable.comp (measurable_pi_apply i))).mul
        (((EuclideanSpace.proj s).continuous.measurable.comp (measurable_pi_apply i)))
  have hsmul_meas : Measurable (fun W : Matrix (Fin m) (Fin m) ℝ => c • W) :=
    Measurable.of_eval fun r => Measurable.of_eval fun s =>
      (measurable_matrix_entry r s).const_mul c
  let mapL : (Fin d → EuclideanSpace ℝ (Fin m)) → (Fin d → EuclideanSpace ℝ (Fin m)) :=
    fun z i => L (z i)
  have hmapL_meas : Measurable mapL :=
    Measurable.of_eval fun i => L.continuous.measurable.comp (measurable_pi_apply i)
  have hpi_L : (Measure.pi fun _ : Fin d => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).map mapL =
      Measure.pi fun _ : Fin d => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (c • SigmaMat) := by
    rw [Measure.pi_map_pi (fun _ => L.continuous.measurable.aemeasurable)]
    congr 1; funext _; exact hL_law
  have hcomm : (fun W : Matrix (Fin m) (Fin m) ℝ => c • W) ∘ scatter = scatter ∘ mapL := by
    ext z r s
    simp only [Function.comp_apply, scatter, mapL, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum, L,
      Matrix.ofLp_toEuclideanCLM, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc c * ((z i).ofLp r * (z i).ofLp s)
        = (a * a) * ((z i).ofLp r * (z i).ofLp s) := by rw [ha2]
      _ = (a * (z i).ofLp r) * (a * (z i).ofLp s) := by ring
  unfold wishartMeasure
  rw [← hpi_L, Measure.map_map hscatter_meas hmapL_meas, ← hcomm,
    ← Measure.map_map hsmul_meas hscatter_meas]

/-- ECON Theorem 11.10.
Exact Wishart distribution of the bias-corrected sample covariance matrix and Basu/Helmert
independence of sample mean and sample covariance under i.i.d. `N(μ, SigmaMat)` sampling (`2 ≤ n`,
`SigmaMat.PosSemidef`):
1. `sampleMeanVec Y ~ N(μ, n⁻¹ • SigmaMat)`,
2. `(n - 1) • sampleCovMatrix Y ~ W_m(n - 1, SigmaMat)`,
3. `sampleCovMatrix Y ~ W_m(n - 1, (n - 1)⁻¹ • SigmaMat)`, and
4. `IndepFun (sampleMeanVec Y) (sampleCovMatrix Y) P`. -/
theorem theorem_11_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} (hn : 2 ≤ n)
    {μ : EuclideanSpace ℝ (Fin m)} {SigmaMat : Matrix (Fin m) (Fin m) ℝ}
    (hSig_psd : SigmaMat.PosSemidef)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    (hInd : iIndepFun Y P)
    (hLaw : ∀ i : Fin n, HasLaw (Y i) (multivariateGaussian μ SigmaMat) P) :
    HasLaw (fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y i ω))
        (multivariateGaussian μ ((n : ℝ)⁻¹ • SigmaMat)) P ∧
      HasLaw (fun ω => ((n : ℝ) - 1) • StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω))
        (wishartMeasure (n - 1) m SigmaMat) P ∧
      HasLaw (fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω))
        (wishartMeasure (n - 1) m (((n : ℝ) - 1)⁻¹ • SigmaMat)) P ∧
      IndepFun (fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y i ω))
        (fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω)) P := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  -- Step 1: Replace `Y` by measurable representatives `Y'` a.e. equal to `Y`.
  let Y' : Fin n → Ω → EuclideanSpace ℝ (Fin m) := fun i => (hLaw i).aemeasurable.mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) := fun i => (hLaw i).aemeasurable.measurable_mk
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i := fun i => (hLaw i).aemeasurable.ae_eq_mk
  have hY'_ind : iIndepFun Y' P := hInd.congr hY'_ae
  have hY'_map : ∀ i, P.map (Y' i) = multivariateGaussian μ SigmaMat := fun i => by
    rw [← Measure.map_congr (hY'_ae i), (hLaw i).map_eq]
  have hall_ae : ∀ᵐ ω ∂P, ∀ i : Fin n, Y i ω = Y' i ω := ae_all_iff.mpr hY'_ae
  have hmean_ae : (fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y i ω)) =ᵐ[P]
      fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω) := by
    filter_upwards [hall_ae] with ω hω
    simp [StatLean.HypothesisTesting.sampleMeanVec, hω]
  have hcov_ae : (fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω)) =ᵐ[P]
      fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω) := by
    filter_upwards [hall_ae] with ω hω
    ext a b
    simp [StatLean.HypothesisTesting.sampleCovMatrix, StatLean.HypothesisTesting.sampleMeanVec, hω]
  have hscov_ae : (fun ω => ((n : ℝ) - 1) • StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω)) =ᵐ[P]
      fun ω => ((n : ℝ) - 1) • StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω) := by
    filter_upwards [hcov_ae] with ω hω; rw [hω]
  -- Step 2: Center `U' i = Y' i - μ` and push forward by the Helmert orthogonal matrix `H`.
  let U' : Ω → Fin n → EuclideanSpace ℝ (Fin m) := fun ω i => Y' i ω - μ
  have hU'_meas : Measurable U' :=
    Measurable.of_eval fun i => (hY'_meas i).sub_const μ
  have hsub_law : (multivariateGaussian μ SigmaMat).map (fun y => y - μ) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
    have hcomp : (fun y : EuclideanSpace ℝ (Fin m) => y - μ) = fun y => -μ + y := by
      funext y; exact sub_eq_neg_add y μ
    rw [hcomp]
    unfold multivariateGaussian
    rw [Measure.map_map (measurable_const_add (-μ)) (by fun_prop)]
    congr 1; ext x a; simp
  have hsub_sf : ∀ _ : Fin n,
      SigmaFinite ((multivariateGaussian μ SigmaMat).map (fun y => y - μ)) := fun _ => by
    rw [hsub_law]; infer_instance
  have hU'_map : P.map U' =
      Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
    have hpiY : P.map (fun ω i => Y' i ω) =
        Measure.pi fun _ : Fin n => multivariateGaussian μ SigmaMat := by
      rw [hY'_ind.map_fun_eq_pi_map (fun i => (hY'_meas i).aemeasurable)]
      congr 1; funext i; exact hY'_map i
    have hU_eq : U' = (fun (y : Fin n → EuclideanSpace ℝ (Fin m)) i => y i - μ) ∘
        (fun ω i => Y' i ω) := rfl
    have hsub_pi_meas : Measurable (fun (y : Fin n → EuclideanSpace ℝ (Fin m)) i => y i - μ) :=
      Measurable.of_eval fun i =>
        (measurable_pi_apply (X := fun _ : Fin n => EuclideanSpace ℝ (Fin m)) i).sub_const μ
    rw [hU_eq, ← Measure.map_map hsub_pi_meas (Measurable.of_eval hY'_meas), hpiY,
      Measure.pi_map_pi (fun _ =>
        (show Measurable fun y : EuclideanSpace ℝ (Fin m) => y - μ from
          measurable_id.sub_const μ).aemeasurable)]
    congr 1; funext _; exact hsub_law
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := hsqn_pos.ne'
  have hsqn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (Real.sqrt (n : ℝ))⁻¹)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [u₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_inv_cancel₀ hn0]
    rw [← Real.sqrt_sq (norm_nonneg u₀), hsq, Real.sqrt_one]
  obtain ⟨H, hHHt, hHtH, hH0⟩ := exists_orthogonal_first_row hn1 hu₀_norm
  let Z : Ω → Fin n → EuclideanSpace ℝ (Fin m) := fun ω k => ∑ j : Fin n, H k j • U' ω j
  have hZ_meas : Measurable Z :=
    Measurable.of_eval fun k =>
      Finset.measurable_sum Finset.univ fun j _ =>
        ((measurable_pi_apply j).comp hU'_meas).const_smul (H k j)
  have hZ_map : P.map Z =
      Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
    have hZ_comp : Z = (fun (u : Fin n → EuclideanSpace ℝ (Fin m)) k => ∑ j : Fin n, H k j • u j) ∘ U' := rfl
    have hrot_meas : Measurable (fun (u : Fin n → EuclideanSpace ℝ (Fin m)) k => ∑ j : Fin n, H k j • u j) :=
      Measurable.of_eval fun k =>
        Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).const_smul (H k j)
    rw [hZ_comp, ← Measure.map_map hrot_meas hU'_meas, hU'_map,
      pi_multivariateGaussian_map_orth H hHHt SigmaMat]
  -- Step 3: Split `Z` into `Z₀ = Z ⟨0, hn1⟩` and `Z₂ = fun r : Fin (n - 1) => Z ⟨r + 1, _⟩`.
  let e_n : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn1)
  let Z₀ : Ω → EuclideanSpace ℝ (Fin m) := fun ω => Z ω (e_n 0)
  let Z₂ : Ω → Fin (n - 1) → EuclideanSpace ℝ (Fin m) :=
    fun ω r => Z ω (e_n ((0 : Fin ((n - 1) + 1)).succAbove r))
  have hZ₀_meas : Measurable Z₀ := (measurable_pi_apply (e_n 0)).comp hZ_meas
  have hZ₂_meas : Measurable Z₂ :=
    Measurable.of_eval fun r =>
      (measurable_pi_apply (e_n ((0 : Fin ((n - 1) + 1)).succAbove r))).comp hZ_meas
  have hpair_map : P.map (fun ω => (Z₀ ω, Z₂ ω)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).prod
        (Measure.pi fun _ : Fin (n - 1) =>
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat) := by
    let split_e :=
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => EuclideanSpace ℝ (Fin m)) e_n).symm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 1) + 1) => EuclideanSpace ℝ (Fin m)) 0)
    have hpair_eq : (fun ω => (Z₀ ω, Z₂ ω)) = ⇑split_e ∘ Z := by
      ext ω : 1
      refine Prod.ext ?_ ?_
      · simp [Z₀, split_e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      · ext r
        simp [Z₂, split_e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft'_apply]
    rw [hpair_eq, ← Measure.map_map split_e.measurable hZ_meas, hZ_map]
    have hmp_congr := (measurePreserving_piCongrLeft
      (fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat) e_n).symm
    have hmp_succ := measurePreserving_piFinSuccAbove
      (fun _ : Fin ((n - 1) + 1) => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat) 0
    exact (hmp_succ.comp hmp_congr).map_eq
  have hZ₀_map : P.map Z₀ = multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
    have hfst : Z₀ = Prod.fst ∘ (fun ω => (Z₀ ω, Z₂ ω)) := rfl
    rw [hfst, ← Measure.map_map measurable_fst (hZ₀_meas.prodMk hZ₂_meas), hpair_map]
    simp [Measure.map_fst_prod]
  have hZ₂_map : P.map Z₂ =
      Measure.pi fun _ : Fin (n - 1) => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
    have hsnd : Z₂ = Prod.snd ∘ (fun ω => (Z₀ ω, Z₂ ω)) := rfl
    rw [hsnd, ← Measure.map_map measurable_snd (hZ₀_meas.prodMk hZ₂_meas), hpair_map]
    simp [Measure.map_snd_prod]
  have hZ₀_Z₂_ind : IndepFun Z₀ Z₂ P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hZ₀_meas.aemeasurable hZ₂_meas.aemeasurable,
      hpair_map, hZ₀_map, hZ₂_map]
  -- Step 4: Express `sampleMeanVec Y'` and `sampleCovMatrix Y'` deterministically in `Z₀` and `Z₂`.
  have he0_eq : e_n 0 = ⟨0, hn1⟩ := rfl
  have hZ₀_formula : ∀ ω : Ω,
      Z₀ ω = Real.sqrt (n : ℝ) •
        (StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω) - μ) := by
    intro ω; ext a
    simp only [Z₀, Z, he0_eq, hH0, u₀, U', rrr_euclidean_sum_apply, PiLp.smul_apply,
      PiLp.sub_apply, StatLean.HypothesisTesting.sampleMeanVec, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hinv_n : (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ := by
      field_simp [hn0, hsqn_ne]; linarith [hsqn_sq]
    rw [hinv_n]
    field_simp [hn0]
  let meanFn : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z => μ + Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((Real.sqrt (n : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) z
  have hmeanFn_meas : Measurable meanFn := by
    dsimp only [meanFn]; fun_prop
  have hmean_eq_fn : (fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω)) =
      meanFn ∘ Z₀ := by
    ext ω a
    simp only [Function.comp_apply, meanFn, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      hZ₀_formula ω, PiLp.smul_apply, PiLp.sub_apply]
    have hc : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) = 1 := inv_mul_cancel₀ hsqn_ne
    calc (StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω)).ofLp a
        = μ.ofLp a + 1 * ((StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω)).ofLp a - μ.ofLp a) := by ring
      _ = μ.ofLp a + ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) *
            ((StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω)).ofLp a - μ.ofLp a) := by rw [hc]
      _ = μ.ofLp a + (Real.sqrt (n : ℝ))⁻¹ *
            (Real.sqrt (n : ℝ) *
              ((StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω)).ofLp a - μ.ofLp a)) := by ring
  let scatterFn : (Fin (n - 1) → EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ :=
    fun z => ∑ r : Fin (n - 1), Matrix.vecMulVec (z r).ofLp (z r).ofLp
  have hscatterFn_meas : Measurable scatterFn := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    simp only [scatterFn, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.measurable_sum Finset.univ fun r _ =>
      (((EuclideanSpace.proj a).continuous.measurable.comp (measurable_pi_apply r))).mul
        (((EuclideanSpace.proj b).continuous.measurable.comp (measurable_pi_apply r)))
  have hscatter_eq_fn :
      (fun ω => ((n : ℝ) - 1) • StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)) =
        scatterFn ∘ Z₂ := by
    ext ω a b
    simp only [Function.comp_apply, scatterFn, Matrix.smul_apply, smul_eq_mul,
      StatLean.HypothesisTesting.sampleCovMatrix, Matrix.of_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hcancel_n1 : ((n : ℝ) - 1) * (((n : ℝ) - 1)⁻¹ *
        ∑ i : Fin n, ((Y' i ω).ofLp a - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a) *
          ((Y' i ω).ofLp b - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b)) =
        ∑ i : Fin n, ((Y' i ω).ofLp a - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a) *
          ((Y' i ω).ofLp b - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn1_ne, one_mul]
    rw [hcancel_n1]
    -- Orthogonality `Hᵀ * H = 1` gives `∑ k : Fin n, Z_ka * Z_kb = ∑ i : Fin n, U_ia * U_ib`.
    have horth_sum : ∑ k : Fin n, (Z ω k).ofLp a * (Z ω k).ofLp b =
        ∑ i : Fin n, (U' ω i).ofLp a * (U' ω i).ofLp b := by
      have hZk : ∀ (k : Fin n) (c : Fin m),
          (Z ω k).ofLp c = ∑ i : Fin n, H k i * (U' ω i).ofLp c := fun k c => by
        simp [Z, rrr_euclidean_sum_apply, PiLp.smul_apply, smul_eq_mul]
      simp_rw [hZk]
      calc ∑ k : Fin n, (∑ i : Fin n, H k i * (U' ω i).ofLp a) *
              (∑ j : Fin n, H k j * (U' ω j).ofLp b)
          = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (H k i * H k j) * ((U' ω i).ofLp a * (U' ω j).ofLp b) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (∑ k : Fin n, Hᵀ i k * H k j) * ((U' ω i).ofLp a * (U' ω j).ofLp b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; rfl
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (Hᵀ * H) i j * ((U' ω i).ofLp a * (U' ω j).ofLp b) := by rfl
        _ = ∑ i : Fin n, (U' ω i).ofLp a * (U' ω i).ofLp b := by
            rw [hHtH]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
    -- Split `∑ k : Fin n` via `e_n` and `Fin.sum_univ_succ` into `Z₀` and `Z₂`.
    have hsplit_sum : ∑ k : Fin n, (Z ω k).ofLp a * (Z ω k).ofLp b =
        (Z₀ ω).ofLp a * (Z₀ ω).ofLp b +
          ∑ r : Fin (n - 1), (Z₂ ω r).ofLp a * (Z₂ ω r).ofLp b := by
      rw [← Equiv.sum_comp e_n (fun k => (Z ω k).ofLp a * (Z ω k).ofLp b), Fin.sum_univ_succ]
      rfl
    -- Centering identity via `Hansen_PSE.Ch06.sampleCovariance_eq_sub`.
    have hsub := Hansen_PSE.Ch06.sampleCovariance_eq_sub hn_pos
      (fun i => (Y' i ω).ofLp a) (fun i => (Y' i ω).ofLp b) (μ.ofLp a) (μ.ofLp b)
    have hmean_coord : ∀ c : Fin m,
        (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp c =
          (n : ℝ)⁻¹ * ∑ j : Fin n, (Y' j ω).ofLp c := fun c => by
      simp [StatLean.HypothesisTesting.sampleMeanVec, rrr_euclidean_sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hmean_coord a, ← hmean_coord b] at hsub
    have hZ₀_prod : (Z₀ ω).ofLp a * (Z₀ ω).ofLp b =
        (n : ℝ) * (((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a - μ.ofLp a) *
          ((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b - μ.ofLp b)) := by
      rw [hZ₀_formula ω]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      calc (Real.sqrt (n : ℝ) * ((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a - μ.ofLp a)) *
            (Real.sqrt (n : ℝ) * ((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b - μ.ofLp b))
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
              (((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a - μ.ofLp a) *
                ((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b - μ.ofLp b)) := by ring
        _ = _ := by rw [hsqn_sq]
    have hU_sum : ∑ i : Fin n, (U' ω i).ofLp a * (U' ω i).ofLp b =
        ∑ i : Fin n, ((Y' i ω).ofLp a - μ.ofLp a) * ((Y' i ω).ofLp b - μ.ofLp b) := rfl
    have hsub_n : ∑ i : Fin n,
        ((Y' i ω).ofLp a - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a) *
          ((Y' i ω).ofLp b - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b) =
        (∑ i : Fin n, ((Y' i ω).ofLp a - μ.ofLp a) * ((Y' i ω).ofLp b - μ.ofLp b)) -
          (n : ℝ) * (((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a - μ.ofLp a) *
            ((StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b - μ.ofLp b)) := by
      calc _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ((Y' i ω).ofLp a - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp a) *
              ((Y' i ω).ofLp b - (StatLean.HypothesisTesting.sampleMeanVec (fun j => Y' j ω)).ofLp b)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        _ = _ := by
            rw [hsub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    linarith [horth_sum, hsplit_sum, hZ₀_prod, hU_sum, hsub_n]
  let covFn : (Fin (n - 1) → EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ :=
    fun z => ((n : ℝ) - 1)⁻¹ • scatterFn z
  have hcovFn_meas : Measurable covFn :=
    Measurable.of_eval fun a => Measurable.of_eval fun b =>
      ((measurable_matrix_entry a b).comp hscatterFn_meas).const_mul _
  have hcov_eq_fn :
      (fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)) = covFn ∘ Z₂ := by
    ext ω a b
    have h1 := congr_fun (congr_fun (congr_fun hscatter_eq_fn ω) a) b
    simp only [Function.comp_apply, covFn, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
    calc (StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)) a b
        = ((n : ℝ) - 1)⁻¹ * (((n : ℝ) - 1) *
            (StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)) a b) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul]
      _ = ((n : ℝ) - 1)⁻¹ * scatterFn (Z₂ ω) a b := by rw [h1]
  -- Step 5: Assemble the 4 conclusions for `Y'` and transfer via `.congr` to `Y`.
  have hZ₀_law : HasLaw Z₀ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat) P :=
    ⟨hZ₀_meas.aemeasurable, hZ₀_map⟩
  have hmean'_law : HasLaw (fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω))
      (multivariateGaussian μ ((n : ℝ)⁻¹ • SigmaMat)) P := by
    rw [hmean_eq_fn]
    have haff : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).map meanFn =
        multivariateGaussian μ ((n : ℝ)⁻¹ • SigmaMat) := by
      have hcomp : meanFn = (fun y => μ + y) ∘
          Matrix.toEuclideanCLM (𝕜 := ℝ) ((Real.sqrt (n : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_const_add μ) (by fun_prop),
        map_toEuclideanCLM_multivariateGaussian_iota _ 0 hSig_psd]
      have hmat : ((Real.sqrt (n : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) * SigmaMat *
          ((Real.sqrt (n : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ = (n : ℝ)⁻¹ • SigmaMat := by
        rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_smul, ← mul_inv, hsqn_sq]
      rw [map_zero, hmat]
      unfold multivariateGaussian
      rw [Measure.map_map (measurable_const_add μ) (by fun_prop)]
      congr 1; ext x a; simp
    exact HasLaw.comp ⟨hmeanFn_meas.aemeasurable, haff⟩ hZ₀_law
  have hscov'_law : HasLaw
      (fun ω => ((n : ℝ) - 1) • StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω))
      (wishartMeasure (n - 1) m SigmaMat) P := by
    rw [hscatter_eq_fn]
    exact ⟨(hscatterFn_meas.comp hZ₂_meas).aemeasurable,
      by rw [← Measure.map_map hscatterFn_meas hZ₂_meas, hZ₂_map]; rfl⟩
  have hcov'_law : HasLaw
      (fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω))
      (wishartMeasure (n - 1) m (((n : ℝ) - 1)⁻¹ • SigmaMat)) P := by
    have hsmul_meas : Measurable (fun W : Matrix (Fin m) (Fin m) ℝ => ((n : ℝ) - 1)⁻¹ • W) :=
      Measurable.of_eval fun a => Measurable.of_eval fun b =>
        (measurable_matrix_entry a b).const_mul _
    have hsc := HasLaw.comp
      ⟨hsmul_meas.aemeasurable, wishartMeasure_scale (inv_pos.mpr hn1_pos) hSig_psd⟩ hscov'_law
    refine hsc.congr (ae_of_all _ fun ω => ?_)
    dsimp only [Function.comp_apply]
    rw [smul_smul, inv_mul_cancel₀ hn1_ne, one_smul]
  have hind' : IndepFun (fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω))
      (fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)) P := by
    rw [hmean_eq_fn, hcov_eq_fn]
    exact hZ₀_Z₂_ind.comp hmeanFn_meas hcovFn_meas
  exact ⟨hmean'_law.congr hmean_ae, hscov'_law.congr hscov_ae,
    hcov'_law.congr hcov_ae, hind'.congr hmean_ae.symm hcov_ae.symm⟩

/-! ### Theorem 11.11, Inverse Quadratic Forms in a Central Wishart Matrix -/

private lemma chiSquared_ae_pos {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x ∂(chiSquared k), 0 < x := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 from by ext x; simp]
  exact chiSqReal_Iic_zero hk_real

private lemma wishart_norm_sq_symm_idempotent_central
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n ν : ℕ} (hν : 0 < ν) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Qᵀ = Q) (hQ_idem : Q * Q = Q) (hQ_tr : Q.trace = (ν : ℝ))
    {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hz : HasLaw z (multivariateGaussian 0 1) P) :
    HasLaw (fun ω => ∑ i : Fin n, ((Q *ᵥ (z ω).ofLp) i) ^ 2) (chiSquared ν) P := by
  classical
  have hQ_herm : Q.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hidem_elem : IsIdempotentElem Q := hQ_idem
  have hspec : spectrum ℝ Q ⊆ ({0, 1} : Set ℝ) := IsIdempotentElem.spectrum_subset ℝ hidem_elem
  set ev := hQ_herm.eigenvalues
  have hev01 : ∀ i : Fin n, ev i = 0 ∨ ev i = 1 := fun i => by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hspec (hQ_herm.eigenvalues_mem_spectrum_real i)
  set S₁ := Finset.univ.filter (fun i : Fin n => ev i = 1)
  set S₀ := Finset.univ.filter (fun i : Fin n => ev i = 0)
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h0; linarith
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hev01 i).symm
  have hcard1 : Fintype.card {i : Fin n // ev i = 1} = ν := by
    have htr := hQ_herm.trace_eq_sum_eigenvalues
    change Q.trace = ∑ i : Fin n, ev i at htr
    rw [hQ_tr, ← hunion, Finset.sum_union hdisj] at htr
    have hsum1 : ∑ i ∈ S₁, ev i = (S₁.card : ℝ) := by
      calc ∑ i ∈ S₁, ev i = ∑ _i ∈ S₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (S₁.card : ℝ) := by simp
    have hsum0 : ∑ i ∈ S₀, ev i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    rw [hsum1, hsum0, add_zero] at htr
    exact (Fintype.card_subtype _).trans (Nat.cast_injective htr.symm)
  let e_sub : Fin ν ≃ {i : Fin n // ev i = 1} := (Fintype.equivFinOfCardEq hcard1).symm
  set U : Matrix (Fin n) (Fin n) ℝ := (hQ_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : star U * U = 1 := hQ_herm.eigenvectorUnitary.prop.1
  have hUt_eq : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  let B : Matrix (Fin ν) (Fin n) ℝ := Matrix.of fun r c => Uᵀ (e_sub r).1 c
  have hBBt : B * Bᵀ = 1 := by
    ext r₁ r₂
    have h1 : (B * Bᵀ) r₁ r₂ = (Uᵀ * U) (e_sub r₁).1 (e_sub r₂).1 := by
      simp [B, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, ← hUt_eq, hUtU, Matrix.one_apply, Matrix.one_apply]
    by_cases h : r₁ = r₂
    · subst h; simp
    · have hne : (e_sub r₁).1 ≠ (e_sub r₂).1 := fun hc => h (e_sub.injective (Subtype.ext hc))
      simp [hne, h]
  have hnorm_eq : ∀ v : Fin n → ℝ,
      (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 := by
    intro v
    have hspec_eq : Q = U * Matrix.diagonal ev * Uᵀ := by
      have hs := hQ_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, ev, hUt_eq] using hs
    have hQv : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = v ⬝ᵥ (Q *ᵥ v) := by
      have hsq_dot : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
        simp [dotProduct, sq]
      rw [hsq_dot]
      calc (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)
          = ((Q *ᵥ v) ᵥ* Qᵀ) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, hQ_symm]
        _ = (Q *ᵥ (Q *ᵥ v)) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
        _ = (Q *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hQ_idem]
        _ = v ⬝ᵥ (Q *ᵥ v) := dotProduct_comm _ _
    rw [hQv, hspec_eq]
    have hdiag : v ⬝ᵥ ((U * Matrix.diagonal ev * Uᵀ) *ᵥ v) =
        ∑ i : Fin n, ev i * ((Uᵀ *ᵥ v) i) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec v U (Matrix.diagonal ev * Uᵀ),
        ← Matrix.mulVec_mulVec v (Matrix.diagonal ev) Uᵀ]
      have hswap : v ⬝ᵥ (U *ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v))) =
          (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec]
        congr 1
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hswap]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag, ← hunion, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ S₀, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, zero_mul]
    have h1 : ∑ i ∈ S₁, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = ∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    rw [h0, add_zero, h1, EuclideanSpace.real_norm_sq_eq]
    have hsub_sum : (∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2) =
        ∑ s : {i : Fin n // ev i = 1}, ((Uᵀ *ᵥ v) s.1) ^ 2 :=
      Finset.sum_subtype S₁ (fun i => by simp [S₁]) (fun i => ((Uᵀ *ᵥ v) i) ^ 2)
    rw [hsub_sum, ← Equiv.sum_comp e_sub (fun s => ((Uᵀ *ᵥ v) s.1) ^ 2)]
    refine Finset.sum_congr rfl fun r _ => by simp [B, Matrix.mulVec, dotProduct]
  have hBz : HasLaw (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect B (z ω))
      (multivariateGaussian 0 1) P := by
    have h := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 B Matrix.PosSemidef.one hz
    simpa [map_zero, zero_add, Matrix.mul_one, hBBt] using h
  exact (Hansen_PSE.Ch05.theorem_5_18_multivariate hν hBz).congr (ae_of_all _ fun ω => by
    dsimp only
    rw [hnorm_eq (z ω).ofLp]; rfl)

private def wishartColMat {n q : ℕ} (c : Fin q → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin q) ℝ :=
  Matrix.of fun i r => (c r).ofLp i

private lemma wishart_schur_block_inv {n p : ℕ}
    (c : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (hG₂ : IsUnit ((wishartColMat (fun r : Fin p => c r.succ))ᵀ *
      wishartColMat (fun r : Fin p => c r.succ)).det)
    {s : ℝ} (hs_ne : s ≠ 0)
    (hs_eq : s = (c 0).ofLp ⬝ᵥ
      (((1 : Matrix (Fin n) (Fin n) ℝ) -
        wishartColMat (fun r : Fin p => c r.succ) *
          ((wishartColMat (fun r : Fin p => c r.succ))ᵀ *
            wishartColMat (fun r : Fin p => c r.succ))⁻¹ *
          (wishartColMat (fun r : Fin p => c r.succ))ᵀ) *ᵥ (c 0).ofLp)) :
    IsUnit ((wishartColMat c)ᵀ * wishartColMat c).det ∧
      (((wishartColMat c)ᵀ * wishartColMat c)⁻¹ 0 0)⁻¹ = s := by
  let V := wishartColMat c
  let V₂ := wishartColMat (fun r : Fin p => c r.succ)
  let G := Vᵀ * V
  let G₂ := V₂ᵀ * V₂
  let u₀ := (c 0).ofLp
  let b := V₂ᵀ *ᵥ u₀
  let γ := G₂⁻¹ *ᵥ b
  have hG₂_sym : G₂ᵀ = G₂ := by simp [G₂, Matrix.transpose_mul]
  have hG₂inv_sym : (G₂⁻¹)ᵀ = G₂⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG₂_sym]
  have hG₂_mul_inv : G₂ * G₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG₂
  have hG₂_inv_mul : G₂⁻¹ * G₂ = 1 := Matrix.nonsing_inv_mul _ hG₂
  have hs_dot : s = u₀ ⬝ᵥ u₀ - b ⬝ᵥ γ := by
    rw [hs_eq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec u₀ V₂ (G₂⁻¹ * V₂ᵀ),
      ← Matrix.mulVec_mulVec u₀ G₂⁻¹ V₂ᵀ, dotProduct_comm u₀ (V₂ *ᵥ γ),
      mulVec_dotProduct_eq_transpose V₂ γ u₀, dotProduct_comm γ b]
  have hG00 : G 0 0 = u₀ ⬝ᵥ u₀ := by
    simp [G, V, u₀, wishartColMat, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  have hG0s : ∀ r : Fin p, G 0 r.succ = b r := fun r => by
    simp only [G, V, V₂, b, u₀, wishartColMat, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hGs0 : ∀ r : Fin p, G r.succ 0 = b r := fun r => by
    simp [G, V, V₂, b, u₀, wishartColMat, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
  have hGss : ∀ r k : Fin p, G r.succ k.succ = G₂ r k := fun r k => by
    simp [G, G₂, V, V₂, wishartColMat, Matrix.mul_apply, Matrix.transpose_apply]
  let B_inv : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.of fun i j =>
      Fin.cases
        (Fin.cases s⁻¹ (fun k => -s⁻¹ * γ k) j)
        (fun r => Fin.cases (-s⁻¹ * γ r) (fun k => G₂⁻¹ r k + s⁻¹ * γ r * γ k) j) i
  have hGB : G * B_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun r => ?_) i
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [B_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hG00, hG0s,
          Matrix.one_apply_eq]
        have hsum : ∑ l : Fin p, b l * (-s⁻¹ * γ l) = -s⁻¹ * (b ⬝ᵥ γ) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [hsum]
        have h1 : u₀ ⬝ᵥ u₀ * s⁻¹ + -s⁻¹ * (b ⬝ᵥ γ) = s⁻¹ * (u₀ ⬝ᵥ u₀ - b ⬝ᵥ γ) := by ring
        rw [h1, ← hs_dot, inv_mul_cancel₀ hs_ne]
      · simp only [B_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hG00, hG0s,
          Matrix.one_apply_ne (Fin.succ_ne_zero k).symm]
        have hsum1 : ∑ l : Fin p, b l * (G₂⁻¹ l k + s⁻¹ * γ l * γ k) =
            (∑ l : Fin p, G₂⁻¹ k l * b l) + s⁻¹ * γ k * (b ⬝ᵥ γ) := by
          simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hsym : G₂⁻¹ l k = G₂⁻¹ k l := by
            have := congr_fun (congr_fun hG₂inv_sym k) l
            simpa [Matrix.transpose_apply] using this
          rw [hsym]; ring
        have hγk : (∑ l : Fin p, G₂⁻¹ k l * b l) = γ k := rfl
        rw [hsum1, hγk]
        have h1 : u₀ ⬝ᵥ u₀ * (-s⁻¹ * γ k) + (γ k + s⁻¹ * γ k * (b ⬝ᵥ γ)) =
            γ k - (s⁻¹ * (u₀ ⬝ᵥ u₀ - b ⬝ᵥ γ)) * γ k := by ring
        rw [h1, ← hs_dot, inv_mul_cancel₀ hs_ne, one_mul, sub_self]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [B_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hGs0, hGss,
          Matrix.one_apply_ne (Fin.succ_ne_zero r)]
        have hsum : ∑ l : Fin p, G₂ r l * (-s⁻¹ * γ l) = -s⁻¹ * (G₂ *ᵥ γ) r := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        have hG₂γ : G₂ *ᵥ γ = b := by
          dsimp [γ]; rw [Matrix.mulVec_mulVec, hG₂_mul_inv, Matrix.one_mulVec]
        rw [hsum, hG₂γ]; ring
      · simp only [B_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hGs0, hGss]
        have hone : (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) r.succ k.succ =
            (1 : Matrix (Fin p) (Fin p) ℝ) r k := by
          simp [Matrix.one_apply, Fin.succ_inj]
        rw [hone]
        have hsum : ∑ l : Fin p, G₂ r l * (G₂⁻¹ l k + s⁻¹ * γ l * γ k) =
            (G₂ * G₂⁻¹) r k + s⁻¹ * (G₂ *ᵥ γ) r * γ k := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        have hG₂γ : G₂ *ᵥ γ = b := by
          dsimp [γ]; rw [Matrix.mulVec_mulVec, hG₂_mul_inv, Matrix.one_mulVec]
        rw [hsum, hG₂_mul_inv, hG₂γ]; ring
  have hG_unit : IsUnit G.det := Matrix.isUnit_det_of_right_inverse hGB
  have hGinv_eq : G⁻¹ = B_inv := by
    calc G⁻¹ = G⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = G⁻¹ * (G * B_inv) := by rw [hGB]
      _ = (G⁻¹ * G) * B_inv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * B_inv := by rw [Matrix.nonsing_inv_mul _ hG_unit]
      _ = B_inv := Matrix.one_mul _
  refine ⟨hG_unit, ?_⟩
  rw [hGinv_eq]
  simp [B_inv]

private lemma wishart_col_proj_chiSquared {n p : ℕ} (hpn : p + 1 ≤ n)
    {c' : Fin p → EuclideanSpace ℝ (Fin n)}
    (hG₂ : IsUnit ((wishartColMat c')ᵀ * wishartColMat c').det) :
    let V₂ := wishartColMat c'
    let Q₂ := (1 : Matrix (Fin n) (Fin n) ℝ) - V₂ * (V₂ᵀ * V₂)⁻¹ * V₂ᵀ
    HasLaw (fun u : EuclideanSpace ℝ (Fin n) => u.ofLp ⬝ᵥ (Q₂ *ᵥ u.ofLp))
      (chiSquared (n - p)) (multivariateGaussian 0 1) := by
  intro V₂ Q₂
  let G₂ := V₂ᵀ * V₂
  have hG₂_sym : G₂ᵀ = G₂ := by simp [G₂, Matrix.transpose_mul]
  have hG₂inv_sym : (G₂⁻¹)ᵀ = G₂⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG₂_sym]
  have hP₂_idem : (V₂ * G₂⁻¹ * V₂ᵀ) * (V₂ * G₂⁻¹ * V₂ᵀ) = V₂ * G₂⁻¹ * V₂ᵀ := by
    calc (V₂ * G₂⁻¹ * V₂ᵀ) * (V₂ * G₂⁻¹ * V₂ᵀ)
        = V₂ * (G₂⁻¹ * (V₂ᵀ * V₂)) * G₂⁻¹ * V₂ᵀ := by simp only [Matrix.mul_assoc]
      _ = V₂ * (G₂⁻¹ * G₂) * G₂⁻¹ * V₂ᵀ := rfl
      _ = V₂ * G₂⁻¹ * V₂ᵀ := by rw [Matrix.nonsing_inv_mul _ hG₂, Matrix.mul_one]
  have hQ₂_sym : Q₂ᵀ = Q₂ := by
    dsimp [Q₂, G₂]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hG₂inv_sym, Matrix.mul_assoc]
  have hQ₂_idem : Q₂ * Q₂ = Q₂ := by
    let P₂ := V₂ * G₂⁻¹ * V₂ᵀ
    change (1 - P₂) * (1 - P₂) = 1 - P₂
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP₂_idem]
    abel
  have hQ₂_tr : Q₂.trace = ((n - p : ℕ) : ℝ) := by
    have hP₂_tr : (V₂ * G₂⁻¹ * V₂ᵀ).trace = (p : ℝ) := by
      calc (V₂ * G₂⁻¹ * V₂ᵀ).trace
          = (V₂ᵀ * (V₂ * G₂⁻¹)).trace := Matrix.trace_mul_comm _ _
        _ = (G₂ * G₂⁻¹).trace := by rw [← Matrix.mul_assoc]
        _ = (1 : Matrix (Fin p) (Fin p) ℝ).trace := by rw [Matrix.mul_nonsing_inv _ hG₂]
        _ = (p : ℝ) := by simp
    dsimp [Q₂]
    change (1 - V₂ * G₂⁻¹ * V₂ᵀ).trace = ((n - p : ℕ) : ℝ)
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hP₂_tr, Nat.cast_sub (by omega)]
  have hν_pos : 0 < n - p := by omega
  have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (multivariateGaussian 0 1) (multivariateGaussian 0 1) := ⟨aemeasurable_id, Measure.map_id⟩
  have hnorm_law := wishart_norm_sq_symm_idempotent_central hν_pos hQ₂_sym hQ₂_idem hQ₂_tr hid
  refine hnorm_law.congr (ae_of_all _ fun u => ?_)
  dsimp only [id_eq]
  have hsq : (∑ i : Fin n, ((Q₂ *ᵥ u.ofLp) i) ^ 2) = (Q₂ *ᵥ u.ofLp) ⬝ᵥ (Q₂ *ᵥ u.ofLp) := by
    simp [dotProduct, sq]
  rw [hsq, mulVec_dotProduct_eq_transpose, hQ₂_sym, Matrix.mulVec_mulVec, hQ₂_idem]

private lemma measurable_wishartColMat (n q : ℕ) :
    Measurable (wishartColMat (n := n) (q := q)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun r =>
    ((EuclideanSpace.proj i).continuous.measurable).comp (measurable_pi_apply r)

private lemma wishart_std_col_ae_isUnit (n : ℕ) :
    ∀ q : ℕ, q ≤ n →
      ∀ᵐ c ∂(Measure.pi fun _ : Fin q => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1),
        IsUnit ((wishartColMat c)ᵀ * wishartColMat c).det := by
  intro q
  induction q with
  | zero =>
    intro _
    exact ae_of_all _ fun c => by simp
  | succ p ih =>
    intro hpn
    have hp_le : p ≤ n := by omega
    have h_ih := ih hp_le
    let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
    let μₚ := Measure.pi fun _ : Fin p => μ₁
    let split_e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => EuclideanSpace ℝ (Fin n)) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => μ₁) 0
    have hGram_meas : ∀ r : ℕ, Measurable
        (fun d : Fin r → EuclideanSpace ℝ (Fin n) => ((wishartColMat d)ᵀ * wishartColMat d).det) := by
      intro r
      refine measurable_matrix_det.comp ?_
      refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, wishartColMat, Matrix.of_apply]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply a))).mul
          (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply b)))
    let bad : Set (Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :=
      {c | ((wishartColMat c)ᵀ * wishartColMat c).det = 0}
    have hbad_meas : MeasurableSet bad := (hGram_meas (p + 1)) (measurableSet_singleton 0)
    have hae_iff : (∀ᵐ c ∂(Measure.pi fun _ : Fin (p + 1) => μ₁),
        IsUnit ((wishartColMat c)ᵀ * wishartColMat c).det) ↔
        (Measure.pi fun _ : Fin (p + 1) => μ₁) bad = 0 := by
      have hset : {c : Fin (p + 1) → EuclideanSpace ℝ (Fin n) |
          ¬ IsUnit ((wishartColMat c)ᵀ * wishartColMat c).det} = bad := by
        ext c; simp [bad, isUnit_iff_ne_zero]
      rw [ae_iff, hset]
    rw [hae_iff]
    let bad_prod : Set (EuclideanSpace ℝ (Fin n) × (Fin p → EuclideanSpace ℝ (Fin n))) :=
      split_e.symm ⁻¹' bad
    have hbad_prod_meas : MeasurableSet bad_prod := split_e.symm.measurable hbad_meas
    have hpre : bad = split_e ⁻¹' bad_prod := by
      ext c; simp [bad_prod]
    rw [hpre, ← Measure.map_apply split_e.measurable hbad_prod_meas, hmp.map_eq,
      ← measure_prod_swap μₚ μ₁]
    have hswap_meas : MeasurableSet (Prod.swap ⁻¹' bad_prod) := measurable_swap hbad_prod_meas
    rw [Measure.map_apply measurable_swap hbad_prod_meas, Measure.prod_apply hswap_meas]
    have hslice_zero : ∀ᵐ c' ∂μₚ, μ₁ (Prod.mk c' ⁻¹' (Prod.swap ⁻¹' bad_prod)) = 0 := by
      filter_upwards [h_ih] with c' hG₂
      have hchi := wishart_col_proj_chiSquared hpn hG₂
      have hs_pos : ∀ᵐ u₀ ∂μ₁,
          0 < u₀.ofLp ⬝ᵥ
            (((1 : Matrix (Fin n) (Fin n) ℝ) -
              wishartColMat c' * ((wishartColMat c')ᵀ * wishartColMat c')⁻¹ *
                (wishartColMat c')ᵀ) *ᵥ u₀.ofLp) := by
        have hpos := chiSquared_ae_pos (by omega : 0 < n - p)
        rw [ae_iff] at hpos ⊢
        let s_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun u₀ =>
          u₀.ofLp ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) -
            wishartColMat c' * ((wishartColMat c')ᵀ * wishartColMat c')⁻¹ *
              (wishartColMat c')ᵀ) *ᵥ u₀.ofLp)
        have hs_meas : Measurable s_fn := by
          simp only [s_fn, dotProduct, Matrix.mulVec]
          refine Finset.measurable_sum Finset.univ fun i _ =>
            ((EuclideanSpace.proj i).continuous.measurable).mul ?_
          exact Finset.measurable_sum Finset.univ fun j _ =>
            measurable_const.mul ((EuclideanSpace.proj j).continuous.measurable)
        have hIic : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
        have hpre_s : {u₀ : EuclideanSpace ℝ (Fin n) | ¬ 0 < s_fn u₀} =
            s_fn ⁻¹' {x : ℝ | ¬ 0 < x} := rfl
        rw [hpre_s, hIic, ← Measure.map_apply hs_meas measurableSet_Iic, hchi.map_eq, ← hIic]
        exact hpos
      refine measure_mono_null (fun u₀ hu₀ => ?_) (ae_iff.mp hs_pos)
      change (split_e.symm (u₀, c') ∈ bad) at hu₀
      intro hpos_u
      let c_full := split_e.symm (u₀, c')
      have hc0 : c_full 0 = u₀ := by
        simp [c_full, split_e, Fin.insertNthEquiv]
      have hcs : (fun r : Fin p => c_full r.succ) = c' := by
        ext r
        simp [c_full, split_e, Fin.insertNthEquiv]
      rw [← hc0, ← hcs] at hpos_u
      rw [← hcs] at hG₂
      have hunit := (wishart_schur_block_inv c_full hG₂ hpos_u.ne' rfl).1
      exact hunit.ne_zero hu₀
    rw [lintegral_congr_ae hslice_zero, lintegral_zero]

private lemma wishart_std_col_inv_00_hasLaw {n p : ℕ} (hpn : p + 1 ≤ n) :
    let μ_all := Measure.pi fun _ : Fin (p + 1) =>
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
    HasLaw (fun c : Fin (p + 1) → EuclideanSpace ℝ (Fin n) =>
        (((wishartColMat c)ᵀ * wishartColMat c)⁻¹ 0 0)⁻¹)
      (chiSquared (n - p)) μ_all := by
  intro μ_all
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
  let μₚ := Measure.pi fun _ : Fin p => μ₁
  let split_e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => EuclideanSpace ℝ (Fin n)) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => μ₁) 0
  have hGram_meas : ∀ r : ℕ, Measurable
      (fun d : Fin r → EuclideanSpace ℝ (Fin n) => (wishartColMat d)ᵀ * wishartColMat d) := by
    intro r
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, wishartColMat, Matrix.of_apply]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply a))).mul
        (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply b)))
  let s_pair : (Fin p → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q => q.2.ofLp ⬝ᵥ
      (((1 : Matrix (Fin n) (Fin n) ℝ) -
        wishartColMat q.1 * ((wishartColMat q.1)ᵀ * wishartColMat q.1)⁻¹ *
          (wishartColMat q.1)ᵀ) *ᵥ q.2.ofLp)
  have hs_pair_meas : Measurable s_pair := by
    simp only [s_pair, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, wishartColMat, Matrix.of_apply]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    refine (((EuclideanSpace.proj i).continuous.measurable).comp measurable_snd).mul ?_
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    refine (measurable_const.sub ?_).mul
      (((EuclideanSpace.proj j).continuous.measurable).comp measurable_snd)
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    refine (Finset.measurable_sum Finset.univ fun l _ => ?_).mul
      ((((EuclideanSpace.proj j).continuous.measurable).comp
        (measurable_pi_apply (X := fun _ : Fin p => EuclideanSpace ℝ (Fin n)) k)).comp measurable_fst)
    exact ((((EuclideanSpace.proj i).continuous.measurable).comp
      (measurable_pi_apply (X := fun _ : Fin p => EuclideanSpace ℝ (Fin n)) l)).comp measurable_fst).mul
      (((measurable_matrix_inv_entry l k).comp (hGram_meas p)).comp measurable_fst)
  let s_full : (Fin (p + 1) → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun c => s_pair (fun r => c r.succ, c 0)
  have hs_full_meas : Measurable s_full :=
    hs_pair_meas.comp ((Measurable.of_eval fun r => measurable_pi_apply r.succ).prodMk
      (measurable_pi_apply 0))
  have hs_law : HasLaw s_full (chiSquared (n - p)) μ_all := by
    refine ⟨hs_full_meas.aemeasurable, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply hs_full_meas hB]
    let E : Set ((Fin p → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) := s_pair ⁻¹' B
    have hE_meas : MeasurableSet E := hs_pair_meas hB
    have hmap_pair : μ_all.map (fun c => (fun r : Fin p => c r.succ, c 0)) = μₚ.prod μ₁ := by
      have heq_swap : (fun c : Fin (p + 1) → EuclideanSpace ℝ (Fin n) =>
          (fun r : Fin p => c r.succ, c 0)) = Prod.swap ∘ ⇑split_e := by
        ext c : 1
        refine Prod.ext ?_ ?_
        · ext r; simp [split_e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]; rfl
        · simp [split_e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rw [heq_swap, ← Measure.map_map measurable_swap split_e.measurable, hmp.map_eq,
        measure_prod_swap μ₁ μₚ]
    have hpre_E : s_full ⁻¹' B = (fun c => (fun r : Fin p => c r.succ, c 0)) ⁻¹' E := rfl
    rw [hpre_E, ← Measure.map_apply
      ((Measurable.of_eval fun r => measurable_pi_apply r.succ).prodMk (measurable_pi_apply 0))
      hE_meas, hmap_pair, Measure.prod_apply hE_meas]
    have h_ih := wishart_std_col_ae_isUnit n p (by omega)
    have hslice : ∀ᵐ c' ∂μₚ, μ₁ (Prod.mk c' ⁻¹' E) = (chiSquared (n - p)) B := by
      filter_upwards [h_ih] with c' hG₂
      have hchi := wishart_col_proj_chiSquared hpn hG₂
      have hc'_meas : Measurable (fun u₀ : EuclideanSpace ℝ (Fin n) => s_pair (c', u₀)) :=
        hs_pair_meas.comp (measurable_const.prodMk measurable_id)
      have hpre_slice : Prod.mk c' ⁻¹' E = (fun u₀ => s_pair (c', u₀)) ⁻¹' B := rfl
      rw [hpre_slice, ← Measure.map_apply hc'_meas hB, hchi.map_eq]
    rw [lintegral_congr_ae hslice, lintegral_const, measure_univ, mul_one]
  -- On the probability-1 event `IsUnit G₂.det ∧ 0 < s_full c`, `((G⁻¹ 0 0)⁻¹) = s_full c`.
  have hs_pos_ae : ∀ᵐ c ∂μ_all, 0 < s_full c := by
    have hpos := chiSquared_ae_pos (by omega : 0 < n - p)
    rw [ae_iff] at hpos ⊢
    have hIic : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
    have hpre : {c : Fin (p + 1) → EuclideanSpace ℝ (Fin n) | ¬ 0 < s_full c} =
        s_full ⁻¹' {x : ℝ | ¬ 0 < x} := rfl
    rw [hpre, hIic, ← Measure.map_apply hs_full_meas measurableSet_Iic, hs_law.map_eq, ← hIic]
    exact hpos
  have hG₂_ae : ∀ᵐ c ∂μ_all,
      IsUnit ((wishartColMat (fun r : Fin p => c r.succ))ᵀ *
        wishartColMat (fun r : Fin p => c r.succ)).det := by
    have htail_law : μ_all.map (fun c (r : Fin p) => c r.succ) = μₚ := by
      have htail_eq : (fun (c : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (r : Fin p) => c r.succ) =
          Prod.snd ∘ ⇑split_e := by
        ext c r; simp [split_e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]; rfl
      rw [htail_eq, ← Measure.map_map measurable_snd split_e.measurable, hmp.map_eq]
      simp [Measure.map_snd_prod]
      rfl
    have h_ih := wishart_std_col_ae_isUnit n p (by omega)
    have hbad_p_meas : MeasurableSet
        {c' : Fin p → EuclideanSpace ℝ (Fin n) |
          ¬ IsUnit ((wishartColMat c')ᵀ * wishartColMat c').det} := by
      have heq_set : {c' : Fin p → EuclideanSpace ℝ (Fin n) |
          ¬ IsUnit ((wishartColMat c')ᵀ * wishartColMat c').det} =
          (fun c' => ((wishartColMat c')ᵀ * wishartColMat c').det) ⁻¹' {0} := by
        ext c'; simp [isUnit_iff_ne_zero]
      rw [heq_set]
      exact (measurable_matrix_det.comp (hGram_meas p)) (measurableSet_singleton 0)
    rw [ae_iff] at h_ih ⊢
    have hpre_tail : {c : Fin (p + 1) → EuclideanSpace ℝ (Fin n) |
        ¬ IsUnit ((wishartColMat (fun r : Fin p => c r.succ))ᵀ *
          wishartColMat (fun r : Fin p => c r.succ)).det} =
        (fun c (r : Fin p) => c r.succ) ⁻¹'
          {c' | ¬ IsUnit ((wishartColMat c')ᵀ * wishartColMat c').det} := rfl
    rw [hpre_tail, ← Measure.map_apply
      (Measurable.of_eval fun r => measurable_pi_apply r.succ) hbad_p_meas, htail_law]
    exact h_ih
  refine hs_law.congr ?_
  filter_upwards [hG₂_ae, hs_pos_ae] with c hG₂ hs_pos
  exact (wishart_schur_block_inv c hG₂ hs_pos.ne' rfl).2

private lemma wishartMeasure_std_eq_col_map (n m : ℕ) :
    wishartMeasure n m (1 : Matrix (Fin m) (Fin m) ℝ) =
      (Measure.pi fun _ : Fin m => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map
        (fun c => (wishartColMat c)ᵀ * wishartColMat c) := by
  -- Express both via `Measure.pi (fun _ : Fin n × Fin m => gaussianReal 0 1)`.
  let μ_nm := Measure.pi fun _ : Fin n × Fin m => gaussianReal 0 1
  let μ_mn := Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1
  let rowScatter : (Fin n → EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ :=
    fun z => ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp
  have hrowScatter_meas : Measurable rowScatter := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    simp only [rowScatter, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (((EuclideanSpace.proj a).continuous.measurable.comp (measurable_pi_apply i))).mul
        (((EuclideanSpace.proj b).continuous.measurable.comp (measurable_pi_apply i)))
  let colScatter : (Fin m → EuclideanSpace ℝ (Fin n)) → Matrix (Fin m) (Fin m) ℝ :=
    fun c => (wishartColMat c)ᵀ * wishartColMat c
  have hcolScatter_meas : Measurable colScatter := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    simp only [colScatter, Matrix.mul_apply, Matrix.transpose_apply, wishartColMat, Matrix.of_apply]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply a))).mul
        (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply b)))
  let toRowLp : (Fin n × Fin m → ℝ) → (Fin n → EuclideanSpace ℝ (Fin m)) :=
    fun g i => WithLp.toLp 2 (fun a => g (i, a))
  have htoRowLp_meas : Measurable toRowLp :=
    Measurable.of_eval fun i => (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun a => measurable_pi_apply (i, a))
  let toColLp : (Fin n × Fin m → ℝ) → (Fin m → EuclideanSpace ℝ (Fin n)) :=
    fun g a => WithLp.toLp 2 (fun i => g (i, a))
  have htoColLp_meas : Measurable toColLp :=
    Measurable.of_eval fun a => (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i => measurable_pi_apply (i, a))
  have hrow_map : μ_nm.map toRowLp =
      Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    have hcomp : toRowLp =
        (fun x (i : Fin n) => WithLp.toLp 2 (fun a : Fin m => x.ofLp (i, a))) ∘
          (WithLp.toLp 2 : (Fin n × Fin m → ℝ) → EuclideanSpace ℝ (Fin n × Fin m)) := rfl
    have hc_meas : Measurable (fun (x : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) =>
        WithLp.toLp 2 (fun a : Fin m => x.ofLp (i, a))) :=
      Measurable.of_eval fun i => (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun a => (EuclideanSpace.proj (i, a)).continuous.measurable)
    rw [hcomp, ← Measure.map_map hc_meas (PiLp.continuous_toLp 2 _).measurable,
      ProbabilityTheory.map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one,
      stdGaussian_prod_map_curryLp]
  have hcol_map : μ_nm.map toColLp =
      Measure.pi fun _ : Fin m => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    let swap_idx := MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin m))
    have hmp_swap := measurePreserving_piCongrLeft
      (fun _ : Fin m × Fin n => gaussianReal 0 1) (Equiv.prodComm (Fin n) (Fin m))
    let toColFromSwap : (Fin m × Fin n → ℝ) → (Fin m → EuclideanSpace ℝ (Fin n)) :=
      fun h a => WithLp.toLp 2 (fun i => h (a, i))
    have htoColFromSwap_meas : Measurable toColFromSwap :=
      Measurable.of_eval fun a => (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun i => measurable_pi_apply (a, i))
    have hcomp1 : toColLp = toColFromSwap ∘ ⇑swap_idx := by
      ext g a i
      simp [toColLp, toColFromSwap, swap_idx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hcomp2 : toColFromSwap =
        (fun x (a : Fin m) => WithLp.toLp 2 (fun i : Fin n => x.ofLp (a, i))) ∘
          (WithLp.toLp 2 : (Fin m × Fin n → ℝ) → EuclideanSpace ℝ (Fin m × Fin n)) := rfl
    have hc_meas : Measurable (fun (x : EuclideanSpace ℝ (Fin m × Fin n)) (a : Fin m) =>
        WithLp.toLp 2 (fun i : Fin n => x.ofLp (a, i))) :=
      Measurable.of_eval fun a => (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun i => (EuclideanSpace.proj (a, i)).continuous.measurable)
    rw [hcomp1, ← Measure.map_map htoColFromSwap_meas swap_idx.measurable, hmp_swap.map_eq,
      hcomp2, ← Measure.map_map hc_meas (PiLp.continuous_toLp 2 _).measurable,
      ProbabilityTheory.map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one,
      stdGaussian_prod_map_curryLp]
  have hscatter_eq : rowScatter ∘ toRowLp = colScatter ∘ toColLp := by
    ext g a b
    simp [rowScatter, colScatter, toRowLp, toColLp, wishartColMat,
      Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
  unfold wishartMeasure
  change (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map rowScatter =
    (Measure.pi fun _ : Fin m => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map colScatter
  rw [← hrow_map, ← hcol_map, Measure.map_map hrowScatter_meas htoRowLp_meas, hscatter_eq,
    Measure.map_map hcolScatter_meas htoColLp_meas]

/-- ECON Theorem 11.11.
Exact scaled chi-square distribution of an inverse quadratic form in a central Wishart matrix
(`1 ≤ m ≤ n`, `SigmaMat.PosDef`, `α ≠ 0`, `W ~ W_m(n, SigmaMat)`):
1. `W` is almost surely nonsingular (`∀ᵐ ω ∂P, IsUnit (W ω).det`),
2. `(α' W⁻¹ α)⁻¹ * (α' SigmaMat⁻¹ α) ~ χ²_{n - m + 1}` (`chiSquared (n - m + 1)`), and
3. `(α' W⁻¹ α)⁻¹ ~ χ²_{n - m + 1} / (α' SigmaMat⁻¹ α)` (`(chiSquared (n - m + 1)).map (· / (α' SigmaMat⁻¹ α))`). -/
theorem theorem_11_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaMat.PosDef)
    {α : Fin m → ℝ} (hα : α ≠ 0)
    {W : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hW : HasLaw W (wishartMeasure n m SigmaMat) P) :
    (∀ᵐ ω ∂P, IsUnit (W ω).det) ∧
      HasLaw (fun ω => (α ⬝ᵥ ((W ω)⁻¹ *ᵥ α))⁻¹ * (α ⬝ᵥ (SigmaMat⁻¹ *ᵥ α)))
        (chiSquared (n - m + 1)) P ∧
      HasLaw (fun ω => (α ⬝ᵥ ((W ω)⁻¹ *ᵥ α))⁻¹)
        ((chiSquared (n - m + 1)).map (fun x => x / (α ⬝ᵥ (SigmaMat⁻¹ *ᵥ α)))) P := by
  classical
  -- Step 1: Whitening root `R = CFC.sqrt SigmaMat` and orthogonal matrix `H` aligning `R⁻¹ α` to `e₀`.
  set R : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt SigmaMat
  have hR_pd : R.PosDef :=
    ((CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
      hSig_pd.isStrictlyPositive).1).posDef
  have hRR : R * R = SigmaMat := CFC.sqrt_mul_sqrt_self _ hSig_pd.posSemidef.nonneg
  have hR_sym : Rᵀ = R := hR_pd.isHermitian.isSymm.eq
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_pd.det_pos.ne'
  have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hR_sym]
  have hRinv_sq : R⁻¹ * R⁻¹ = SigmaMat⁻¹ := by rw [← Matrix.mul_inv_rev, hRR]
  set κ_α : ℝ := α ⬝ᵥ (SigmaMat⁻¹ *ᵥ α)
  have hκ_pos : 0 < κ_α := by
    simpa [κ_α, star_trivial] using hSig_pd.inv.dotProduct_mulVec_pos hα
  let v_α : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (R⁻¹ *ᵥ α)
  have hv_norm_sq : ‖v_α‖ ^ 2 = κ_α := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : (∑ a : Fin m, ((R⁻¹ *ᵥ α) a) ^ 2) = (R⁻¹ *ᵥ α) ⬝ᵥ (R⁻¹ *ᵥ α) := by
      simp [dotProduct, sq]
    simp only [v_α]
    rw [hdot, mulVec_dotProduct_eq_transpose, hRinv_sym, Matrix.mulVec_mulVec, hRinv_sq]
  have hv_norm : ‖v_α‖ = Real.sqrt κ_α := by
    have hsq := Real.sqrt_sq (norm_nonneg v_α)
    rw [hv_norm_sq] at hsq; exact hsq.symm
  have hv_pos : 0 < ‖v_α‖ := by rw [hv_norm]; exact Real.sqrt_pos.mpr hκ_pos
  let u_α : EuclideanSpace ℝ (Fin m) := (‖v_α‖)⁻¹ • v_α
  have hu_norm : ‖u_α‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨H, hHHt, hHtH, hH0⟩ := exists_orthogonal_first_row hm hu_norm
  have hH_unit : IsUnit H.det := Matrix.isUnit_det_of_right_inverse hHHt
  have hHt_unit : IsUnit Hᵀ.det := by rwa [Matrix.det_transpose]
  -- Step 2: Express `wishartMeasure n m SigmaMat` as pushforward of `wishartMeasure n m 1`
  -- under congruence `G ↦ R * Hᵀ * G * H * R`.
  let A_whiten : Matrix (Fin m) (Fin m) ℝ := R * Hᵀ
  let congMap : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun G => R * Hᵀ * G * H * R
  have hcong_meas : Measurable congMap := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    have hexp : ∀ G : Matrix (Fin m) (Fin m) ℝ,
        congMap G a b = ∑ r : Fin m, ∑ s : Fin m, (R * Hᵀ) a r * G r s * (H * R) s b := by
      intro G
      calc (R * Hᵀ * G * H * R) a b
          = ((R * Hᵀ) * G * (H * R)) a b := by simp only [Matrix.mul_assoc]
        _ = ∑ s : Fin m, ∑ r : Fin m, (R * Hᵀ) a r * G r s * (H * R) s b := by
            simp only [Matrix.mul_apply, Finset.sum_mul]
        _ = ∑ r : Fin m, ∑ s : Fin m, (R * Hᵀ) a r * G r s * (H * R) s b := Finset.sum_comm
    simp_rw [hexp]
    exact Finset.measurable_sum Finset.univ fun r _ =>
      Finset.measurable_sum Finset.univ fun s _ =>
        ((measurable_const.mul (measurable_matrix_entry r s))).mul measurable_const
  have hwish_cong : wishartMeasure n m SigmaMat =
      (wishartMeasure n m (1 : Matrix (Fin m) (Fin m) ℝ)).map congMap := by
    let LA : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) A_whiten
    have hLA_law : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map LA =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
      have hm_law := map_toEuclideanCLM_multivariateGaussian_iota A_whiten 0 Matrix.PosSemidef.one
      have hcov : A_whiten * 1 * A_whitenᵀ = SigmaMat := by
        dsimp [A_whiten]
        rw [Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ H Rᵀ, hHtH, Matrix.one_mul, hR_sym, hRR]
      dsimp [LA]
      rw [map_zero, hcov] at hm_law
      exact hm_law
    have hLA_sf : ∀ _ : Fin n,
        SigmaFinite ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map LA) := fun _ => by
      rw [hLA_law]; infer_instance
    let mapLA : (Fin n → EuclideanSpace ℝ (Fin m)) → (Fin n → EuclideanSpace ℝ (Fin m)) :=
      fun z i => LA (z i)
    have hmapLA_meas : Measurable mapLA :=
      Measurable.of_eval fun i => LA.continuous.measurable.comp (measurable_pi_apply i)
    have hpi_LA : (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map mapLA =
        Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
      rw [Measure.pi_map_pi (fun _ => LA.continuous.measurable.aemeasurable)]
      congr 1; funext _; exact hLA_law
    let scatter : (Fin n → EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ :=
      fun z => ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp
    have hscatter_meas : Measurable scatter := by
      refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      simp only [scatter, Matrix.sum_apply, Matrix.vecMulVec_apply]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (((EuclideanSpace.proj a).continuous.measurable.comp (measurable_pi_apply i))).mul
          (((EuclideanSpace.proj b).continuous.measurable.comp (measurable_pi_apply i)))
    have hcomm : scatter ∘ mapLA = congMap ∘ scatter := by
      ext z a b
      simp only [Function.comp_apply, scatter, mapLA, LA, Matrix.ofLp_toEuclideanCLM,
        Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, congMap, A_whiten]
      calc ∑ i : Fin n, (∑ r : Fin m, (R * Hᵀ) a r * (z i).ofLp r) *
              (∑ s : Fin m, (R * Hᵀ) b s * (z i).ofLp s)
          = ∑ i : Fin n, ∑ r : Fin m, ∑ s : Fin m,
              (R * Hᵀ) a r * ((z i).ofLp r * (z i).ofLp s) * (H * R) s b := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hHR : (R * Hᵀ) b s = (H * R) s b := by
              have ht : (R * Hᵀ)ᵀ s b = (H * R) s b := by
                rw [Matrix.transpose_mul, Matrix.transpose_transpose, hR_sym]
              simpa [Matrix.transpose_apply] using ht
            rw [hHR]; ring
        _ = ∑ r : Fin m, ∑ s : Fin m,
              (R * Hᵀ) a r * (∑ i : Fin n, (z i).ofLp r * (z i).ofLp s) * (H * R) s b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ((R * Hᵀ) * (∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp) * (H * R)) a b := by
            simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
            exact Finset.sum_comm
        _ = (R * Hᵀ * (∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp) * H * R) a b := by
            simp only [Matrix.mul_assoc]
    unfold wishartMeasure
    change (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat).map scatter =
      ((Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map scatter).map congMap
    rw [← hpi_LA, Measure.map_map hscatter_meas hmapLA_meas, hcomm,
      Measure.map_map hcong_meas hscatter_meas]
  -- Step 3: Reindex `Fin m ≃ Fin ((m - 1) + 1)` to transfer `wishart_std_col_ae_isUnit` and
  -- `wishart_std_col_inv_00_hasLaw` to `wishartMeasure n m 1`.
  let p : ℕ := m - 1
  have hpm : p + 1 = m := Nat.sub_add_cancel hm
  have hpn : p + 1 ≤ n := by omega
  have hnm_eq : n - p = n - m + 1 := by omega
  let e_m : Fin (p + 1) ≃ Fin m := finCongr hpm
  have he_m0 : e_m 0 = ⟨0, hm⟩ := rfl
  let μ_col_m := Measure.pi fun _ : Fin m => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
  let μ_col_p := Measure.pi fun _ : Fin (p + 1) => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
  have hmp_m := measurePreserving_piCongrLeft
    (fun _ : Fin m => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) e_m
  let colScatter_m : (Fin m → EuclideanSpace ℝ (Fin n)) → Matrix (Fin m) (Fin m) ℝ :=
    fun c => (wishartColMat c)ᵀ * wishartColMat c
  have hcolScatter_m_meas : Measurable colScatter_m := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    simp only [colScatter_m, Matrix.mul_apply, Matrix.transpose_apply, wishartColMat, Matrix.of_apply]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply a))).mul
        (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply b)))
  have hreindex_Gram : ∀ d : Fin (p + 1) → EuclideanSpace ℝ (Fin n),
      colScatter_m (MeasurableEquiv.piCongrLeft (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) e_m d) =
        Matrix.reindex e_m e_m ((wishartColMat d)ᵀ * wishartColMat d) := by
    intro d; ext a b
    simp [colScatter_m, wishartColMat, Matrix.mul_apply, Matrix.transpose_apply,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  -- Almost-sure invertibility under `wishartMeasure n m 1`:
  have hstd_ae_unit : ∀ᵐ G ∂(wishartMeasure n m (1 : Matrix (Fin m) (Fin m) ℝ)), IsUnit G.det := by
    have hbad_meas : MeasurableSet {G : Matrix (Fin m) (Fin m) ℝ | ¬ IsUnit G.det} := by
      have heq : {G : Matrix (Fin m) (Fin m) ℝ | ¬ IsUnit G.det} =
          (fun G : Matrix (Fin m) (Fin m) ℝ => G.det) ⁻¹' {0} := by
        ext G; simp [isUnit_iff_ne_zero]
      rw [heq]; exact measurable_matrix_det (measurableSet_singleton 0)
    rw [ae_iff, wishartMeasure_std_eq_col_map n m, ← hmp_m.map_eq,
      Measure.map_apply hcolScatter_m_meas hbad_meas,
      Measure.map_apply (MeasurableEquiv.piCongrLeft _ e_m).measurable
        (hcolScatter_m_meas hbad_meas)]
    have h_col_unit := wishart_std_col_ae_isUnit n (p + 1) hpn
    refine measure_mono_null (fun d hd => ?_) (ae_iff.mp h_col_unit)
    change ¬ IsUnit (colScatter_m (MeasurableEquiv.piCongrLeft _ e_m d)).det at hd
    rw [hreindex_Gram d, Matrix.det_reindex_self] at hd
    exact hd
  -- Law of `(G⁻¹ ⟨0, hm⟩ ⟨0, hm⟩)⁻¹` under `wishartMeasure n m 1`:
  have hstd_00_law : HasLaw
      (fun G : Matrix (Fin m) (Fin m) ℝ => (G⁻¹ ⟨0, hm⟩ ⟨0, hm⟩)⁻¹)
      (chiSquared (n - m + 1))
      (wishartMeasure n m (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    have hf00_meas : Measurable (fun G : Matrix (Fin m) (Fin m) ℝ => (G⁻¹ ⟨0, hm⟩ ⟨0, hm⟩)⁻¹) :=
      (measurable_matrix_inv_entry ⟨0, hm⟩ ⟨0, hm⟩).inv
    have hp_law := wishart_std_col_inv_00_hasLaw hpn
    rw [hnm_eq] at hp_law
    refine ⟨hf00_meas.aemeasurable, ?_⟩
    rw [wishartMeasure_std_eq_col_map n m, ← hmp_m.map_eq,
      Measure.map_map hf00_meas hcolScatter_m_meas,
      Measure.map_map (hf00_meas.comp hcolScatter_m_meas)
        (MeasurableEquiv.piCongrLeft _ e_m).measurable]
    have hcomp_eq : (((fun G : Matrix (Fin m) (Fin m) ℝ => (G⁻¹ ⟨0, hm⟩ ⟨0, hm⟩)⁻¹) ∘
        colScatter_m) ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) e_m)) =
        fun d : Fin (p + 1) → EuclideanSpace ℝ (Fin n) =>
          (((wishartColMat d)ᵀ * wishartColMat d)⁻¹ 0 0)⁻¹ := by
      ext d
      simp only [Function.comp_apply, hreindex_Gram d]
      let M := (wishartColMat d)ᵀ * wishartColMat d
      have hinv_re : (Matrix.reindex e_m e_m M)⁻¹ = Matrix.reindex e_m e_m M⁻¹ := by
        by_cases hM : IsUnit M.det
        · apply Matrix.inv_eq_right_inv
          ext a b
          simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Matrix.one_apply]
          refine (Equiv.sum_comp e_m.symm
            (fun k => M (e_m.symm a) k * M⁻¹ k (e_m.symm b))).trans ?_
          have hm1 : (M * M⁻¹) (e_m.symm a) (e_m.symm b) =
              if e_m.symm a = e_m.symm b then 1 else 0 := by
            rw [Matrix.mul_nonsing_inv M hM, Matrix.one_apply]
          simp only [Matrix.mul_apply] at hm1
          simpa [e_m.symm.injective.eq_iff] using hm1
        · have hM' : ¬ IsUnit (Matrix.reindex e_m e_m M).det := by
            rwa [Matrix.det_reindex_self]
          rw [Matrix.nonsing_inv_apply_not_isUnit _ hM',
            Matrix.nonsing_inv_apply_not_isUnit _ hM]
          ext a b; simp
      rw [hinv_re]
      have hsym0 : e_m.symm ⟨0, hm⟩ = 0 := e_m.symm_apply_apply 0
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hsym0]
      rfl
    rw [hcomp_eq, hp_law.map_eq]
  -- Step 4: Deterministic identity under `congMap`: for `IsUnit G.det`,
  -- `IsUnit (congMap G).det` and `α ⬝ᵥ ((congMap G)⁻¹ *ᵥ α) = κ_α * (G⁻¹ ⟨0, hm⟩ ⟨0, hm⟩)`.
  have hHRinv_α : (H * R⁻¹) *ᵥ α = ‖v_α‖ • Pi.single ⟨0, hm⟩ (1 : ℝ) := by
    ext a
    rw [← Matrix.mulVec_mulVec α H R⁻¹]
    have hv_eq : R⁻¹ *ᵥ α = ‖v_α‖ • u_α.ofLp := by
      ext b
      change (R⁻¹ *ᵥ α) b = ‖v_α‖ * (‖v_α‖⁻¹ * (R⁻¹ *ᵥ α) b)
      rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
    rw [hv_eq, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have hHa : (H *ᵥ u_α.ofLp) a = (H * Hᵀ) a ⟨0, hm⟩ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hH0]
    rw [hHa, hHHt, Matrix.one_apply, Pi.single_apply]
  have hcong_quad : ∀ {G : Matrix (Fin m) (Fin m) ℝ}, IsUnit G.det →
      IsUnit (congMap G).det ∧
        α ⬝ᵥ ((congMap G)⁻¹ *ᵥ α) = κ_α * (G⁻¹ ⟨0, hm⟩ ⟨0, hm⟩) := by
    intro G hG_u
    have hdet : (congMap G).det = R.det * Hᵀ.det * G.det * H.det * R.det := by
      simp [congMap, Matrix.det_mul]
    have hcong_u : IsUnit (congMap G).det := by
      rw [hdet]
      exact (((hR_unit.mul hHt_unit).mul hG_u).mul hH_unit).mul hR_unit
    let C_inv : Matrix (Fin m) (Fin m) ℝ := R⁻¹ * Hᵀ * G⁻¹ * H * R⁻¹
    have hmul_id : congMap G * C_inv = 1 := by
      dsimp [congMap, C_inv]
      calc (R * Hᵀ * G * H * R) * (R⁻¹ * Hᵀ * G⁻¹ * H * R⁻¹)
          = R * Hᵀ * G * H * (R * R⁻¹) * Hᵀ * G⁻¹ * H * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = R * Hᵀ * G * (H * Hᵀ) * G⁻¹ * H * R⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hR_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = R * Hᵀ * (G * G⁻¹) * H * R⁻¹ := by
            rw [hHHt, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = R * (Hᵀ * H) * R⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hG_u, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = R * R⁻¹ := by rw [hHtH, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv _ hR_unit
    have hinv_eq : (congMap G)⁻¹ = C_inv := by
      calc (congMap G)⁻¹ = (congMap G)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (congMap G)⁻¹ * (congMap G * C_inv) := by rw [hmul_id]
        _ = ((congMap G)⁻¹ * congMap G) * C_inv := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * C_inv := by rw [Matrix.nonsing_inv_mul _ hcong_u]
        _ = C_inv := Matrix.one_mul _
    refine ⟨hcong_u, ?_⟩
    rw [hinv_eq]
    have hC_quad : α ⬝ᵥ (C_inv *ᵥ α) =
        ((H * R⁻¹) *ᵥ α) ⬝ᵥ (G⁻¹ *ᵥ ((H * R⁻¹) *ᵥ α)) := by
      have hC_split : C_inv = (H * R⁻¹)ᵀ * (G⁻¹ * (H * R⁻¹)) := by
        dsimp [C_inv]
        rw [Matrix.transpose_mul, hRinv_sym]
        simp only [Matrix.mul_assoc]
      rw [hC_split, ← Matrix.mulVec_mulVec α (H * R⁻¹)ᵀ (G⁻¹ * (H * R⁻¹)),
        ← mulVec_dotProduct_eq_transpose, ← Matrix.mulVec_mulVec α G⁻¹ (H * R⁻¹)]
    rw [hC_quad, hHRinv_α, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hv_norm_sq]
    congr 1
    exact quad_single_one G⁻¹ ⟨0, hm⟩
  -- Step 5: Push forward a.s. invertibility and quadratic-form law to `wishartMeasure n m SigmaMat`,
  -- then compose with `hW : HasLaw W (wishartMeasure n m SigmaMat) P`.
  have hbad_meas : MeasurableSet {M : Matrix (Fin m) (Fin m) ℝ | ¬ IsUnit M.det} := by
    have heq : {M : Matrix (Fin m) (Fin m) ℝ | ¬ IsUnit M.det} =
        (fun M : Matrix (Fin m) (Fin m) ℝ => M.det) ⁻¹' {0} := by
      ext M; simp [isUnit_iff_ne_zero]
    rw [heq]; exact measurable_matrix_det (measurableSet_singleton 0)
  have hwish_ae_unit : ∀ᵐ M ∂(wishartMeasure n m SigmaMat), IsUnit M.det := by
    rw [ae_iff, hwish_cong, Measure.map_apply hcong_meas hbad_meas]
    exact measure_mono_null (fun G hG hu => hG (hcong_quad hu).1) (ae_iff.mp hstd_ae_unit)
  have hW_ae_unit : ∀ᵐ ω ∂P, IsUnit (W ω).det := by
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ IsUnit (W ω).det} = W ⁻¹' {M | ¬ IsUnit M.det} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hW.aemeasurable hbad_meas, hW.map_eq]
    exact ae_iff.mp hwish_ae_unit
  let q_scaled : Matrix (Fin m) (Fin m) ℝ → ℝ :=
    fun M => (α ⬝ᵥ (M⁻¹ *ᵥ α))⁻¹ * κ_α
  have hq_meas : Measurable (fun M : Matrix (Fin m) (Fin m) ℝ => (α ⬝ᵥ (M⁻¹ *ᵥ α))⁻¹) := by
    refine (Finset.measurable_sum Finset.univ fun a _ => ?_).inv
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ =>
      (measurable_matrix_inv_entry a b).mul measurable_const)
  have hq_scaled_meas : Measurable q_scaled := hq_meas.mul_const κ_α
  have hwish_q_law : HasLaw q_scaled (chiSquared (n - m + 1)) (wishartMeasure n m SigmaMat) := by
    refine ⟨hq_scaled_meas.aemeasurable, ?_⟩
    rw [hwish_cong, Measure.map_map hq_scaled_meas hcong_meas]
    have hcongr_ae : (q_scaled ∘ congMap) =ᵐ[wishartMeasure n m (1 : Matrix (Fin m) (Fin m) ℝ)]
        fun G => (G⁻¹ ⟨0, hm⟩ ⟨0, hm⟩)⁻¹ := by
      filter_upwards [hstd_ae_unit] with G hG_u
      dsimp only [Function.comp_apply, q_scaled]
      rw [(hcong_quad hG_u).2, mul_inv, mul_comm κ_α⁻¹, mul_assoc, inv_mul_cancel₀ hκ_pos.ne',
        mul_one]
    rw [Measure.map_congr hcongr_ae, hstd_00_law.map_eq]
  have hW_scaled_law : HasLaw (fun ω => (α ⬝ᵥ ((W ω)⁻¹ *ᵥ α))⁻¹ * κ_α)
      (chiSquared (n - m + 1)) P :=
    HasLaw.comp hwish_q_law hW
  have hW_unscaled_law : HasLaw (fun ω => (α ⬝ᵥ ((W ω)⁻¹ *ᵥ α))⁻¹)
      ((chiSquared (n - m + 1)).map (fun x => x / κ_α)) P := by
    have hdiv : HasLaw (fun x : ℝ => x / κ_α)
        ((chiSquared (n - m + 1)).map (fun x => x / κ_α)) (chiSquared (n - m + 1)) :=
      ⟨(measurable_id.div_const κ_α).aemeasurable, rfl⟩
    refine (HasLaw.comp hdiv hW_scaled_law).congr (ae_of_all _ fun ω => ?_)
    dsimp only [Function.comp_apply]
    exact (mul_div_cancel_right₀ _ hκ_pos.ne').symm
  exact ⟨hW_ae_unit, hW_scaled_law, hW_unscaled_law⟩

/-! ### Theorem 11.12, Exact Scaled Fisher `F(m, n - m)` Law of Hotelling's `T²` -/

/-- ECON Theorem 11.12.
Exact finite-sample scaled Fisher `F(m, n - m)` distribution of Hotelling's `T²` statistic
`T² = n (Ȳ - μ)' Σ̂⁻¹ (Ȳ - μ)` (`StatLean.HypothesisTesting.hotellingTSq (fun i => Y i ω - μ)`)
under i.i.d. `N(μ, SigmaMat)` sampling (`1 ≤ m < n`, `SigmaMat.PosDef`), with the corrected
scaling factor `(n - m) / (m * (n - 1))`:
1. `sampleCovMatrix Y` is almost surely nonsingular (`∀ᵐ ω ∂P, IsUnit (sampleCovMatrix Y).det`),
2. `hotellingTSq (Y - μ) = n * ((Ȳ - μ)' Σ̂⁻¹ (Ȳ - μ))` identically, and
3. `((n - m) / (m * (n - 1))) * hotellingTSq (Y - μ) ~ F(m, n - m)` (`fisherF m (n - m)`). -/
theorem theorem_11_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {μ : EuclideanSpace ℝ (Fin m)} {SigmaMat : Matrix (Fin m) (Fin m) ℝ}
    (hSig_pd : SigmaMat.PosDef)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    (hInd : iIndepFun Y P)
    (hLaw : ∀ i : Fin n, HasLaw (Y i) (multivariateGaussian μ SigmaMat) P) :
    (∀ᵐ ω ∂P, IsUnit (StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω)).det) ∧
      (∀ ω : Ω, StatLean.HypothesisTesting.hotellingTSq (fun i => Y i ω - μ) =
        (n : ℝ) * ((StatLean.HypothesisTesting.sampleMeanVec (fun i => Y i ω) - μ).ofLp ⬝ᵥ
          ((StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω))⁻¹ *ᵥ
            (StatLean.HypothesisTesting.sampleMeanVec (fun i => Y i ω) - μ).ofLp))) ∧
      HasLaw (fun ω => (((n : ℝ) - (m : ℝ)) / ((m : ℝ) * ((n : ℝ) - 1))) *
          StatLean.HypothesisTesting.hotellingTSq (fun i => Y i ω - μ))
        (fisherF (m : ℝ) ((n : ℝ) - (m : ℝ))) P := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm_pos : 0 < n - m := Nat.sub_pos_of_lt hmn
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
  have hnm0 : (n : ℝ) - (m : ℝ) ≠ 0 := by rw [← hnm_cast]; exact Nat.cast_ne_zero.mpr hnm_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  -- Algebraic identity (2) holds pointwise for all `ω : Ω`.
  have hTSq_id : ∀ (x : Fin n → EuclideanSpace ℝ (Fin m)),
      StatLean.HypothesisTesting.hotellingTSq (fun i => x i - μ) =
        (n : ℝ) * ((StatLean.HypothesisTesting.sampleMeanVec x - μ).ofLp ⬝ᵥ
          ((StatLean.HypothesisTesting.sampleCovMatrix x)⁻¹ *ᵥ
            (StatLean.HypothesisTesting.sampleMeanVec x - μ).ofLp)) := by
    intro x
    have hmean_shift : StatLean.HypothesisTesting.sampleMeanVec (fun i => x i - μ) =
        StatLean.HypothesisTesting.sampleMeanVec x - μ := by
      ext a
      simp only [StatLean.HypothesisTesting.sampleMeanVec, rrr_euclidean_sum_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn0]
    have hcov_shift : StatLean.HypothesisTesting.sampleCovMatrix (fun i => x i - μ) =
        StatLean.HypothesisTesting.sampleCovMatrix x := by
      ext a b
      simp only [StatLean.HypothesisTesting.sampleCovMatrix, hmean_shift, Matrix.of_apply,
        PiLp.sub_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
    simp only [StatLean.HypothesisTesting.hotellingTSq, hmean_shift, hcov_shift]
  -- Replace `Y` by measurable representatives `Y'` a.e. equal to `Y`.
  let Y' : Fin n → Ω → EuclideanSpace ℝ (Fin m) := fun i => (hLaw i).aemeasurable.mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) := fun i => (hLaw i).aemeasurable.measurable_mk
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i := fun i => (hLaw i).aemeasurable.ae_eq_mk
  have hY'_ind : iIndepFun Y' P := hInd.congr hY'_ae
  have hY'_law : ∀ i, HasLaw (Y' i) (multivariateGaussian μ SigmaMat) P :=
    fun i => (hLaw i).congr (hY'_ae i).symm
  have hall_ae : ∀ᵐ ω ∂P, ∀ i : Fin n, Y i ω = Y' i ω := ae_all_iff.mpr hY'_ae
  obtain ⟨hmean'_law, hW'_law, _, hind'⟩ := theorem_11_10 hn2 hSig_pd.posSemidef hY'_ind hY'_law
  let D : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω) - μ
  let W : Ω → Matrix (Fin m) (Fin m) ℝ :=
    fun ω => ((n : ℝ) - 1) • StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)
  have hmean_meas : Measurable (fun ω => StatLean.HypothesisTesting.sampleMeanVec (fun i => Y' i ω)) :=
    (Finset.measurable_sum Finset.univ fun i _ => hY'_meas i).const_smul (n : ℝ)⁻¹
  have hD_meas : Measurable D := hmean_meas.sub_const μ
  have hcov_meas : Measurable (fun ω => StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    simp only [StatLean.HypothesisTesting.sampleCovMatrix, Matrix.of_apply]
    refine (Finset.measurable_sum Finset.univ fun i _ => ?_).const_mul _
    exact ((((EuclideanSpace.proj a).continuous.measurable.comp (hY'_meas i)).sub
      ((EuclideanSpace.proj a).continuous.measurable.comp hmean_meas))).mul
      ((((EuclideanSpace.proj b).continuous.measurable.comp (hY'_meas i)).sub
        ((EuclideanSpace.proj b).continuous.measurable.comp hmean_meas)))
  have hsmul_mat_meas : Measurable (fun S : Matrix (Fin m) (Fin m) ℝ => ((n : ℝ) - 1) • S) :=
    Measurable.of_eval fun a => Measurable.of_eval fun b =>
      (measurable_matrix_entry a b).const_mul _
  have hW_meas : Measurable W := hsmul_mat_meas.comp hcov_meas
  have hDW_ind : IndepFun D W P := hind'.comp (measurable_id.sub_const μ) hsmul_mat_meas
  -- Almost-sure invertibility of `W` and `sampleCovMatrix`.
  have hmn1 : m ≤ n - 1 := by omega
  have hα0_ne : (Pi.single ⟨0, hm⟩ (1 : ℝ) : Fin m → ℝ) ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 ⟨0, hm⟩
    simp at h1
  have hW_ae_unit : ∀ᵐ ω ∂P, IsUnit (W ω).det :=
    (theorem_11_11 hm hmn1 hSig_pd hα0_ne hW'_law).1
  have hcov'_ae_unit : ∀ᵐ ω ∂P,
      IsUnit (StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)).det := by
    filter_upwards [hW_ae_unit] with ω hWu
    dsimp only [W] at hWu
    rw [Matrix.det_smul, Fintype.card_fin] at hWu
    exact isUnit_iff_ne_zero.mpr fun h0 => hWu.ne_zero (by rw [h0, mul_zero])
  have hcov_ae_unit : ∀ᵐ ω ∂P,
      IsUnit (StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω)).det := by
    filter_upwards [hall_ae, hcov'_ae_unit] with ω hω hu
    have heq : StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y i ω) =
        StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω) := by
      ext a b
      simp [StatLean.HypothesisTesting.sampleCovMatrix, StatLean.HypothesisTesting.sampleMeanVec, hω]
    rwa [heq]
  -- Numerator chi-square: `U = n * (D ⬝ᵥ SigmaMat⁻¹ *ᵥ D) ~ chiSquared m`.
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hsqn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hD_scaled_law : HasLaw (fun ω => Real.sqrt (n : ℝ) • D ω)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat) P := by
    have hD_law : HasLaw D
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) ((n : ℝ)⁻¹ • SigmaMat)) P := by
      have hsub : (multivariateGaussian μ ((n : ℝ)⁻¹ • SigmaMat)).map (fun y => y - μ) =
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) ((n : ℝ)⁻¹ • SigmaMat) := by
        have hcomp : (fun y : EuclideanSpace ℝ (Fin m) => y - μ) = fun y => -μ + y := by
          funext y; exact sub_eq_neg_add y μ
        rw [hcomp]
        unfold multivariateGaussian
        rw [Measure.map_map (measurable_const_add (-μ)) (by fun_prop)]
        congr 1; ext x a; simp
      have hsub_hl : HasLaw (fun y : EuclideanSpace ℝ (Fin m) => y - μ)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) ((n : ℝ)⁻¹ • SigmaMat))
          (multivariateGaussian μ ((n : ℝ)⁻¹ • SigmaMat)) :=
        { aemeasurable := (show Measurable fun y : EuclideanSpace ℝ (Fin m) => y - μ from
            measurable_id.sub_const μ).aemeasurable
          map_eq := hsub }
      exact (hsub_hl.comp hmean'_law).congr (ae_of_all _ fun _ => rfl)
    have hscale : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) ((n : ℝ)⁻¹ • SigmaMat)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Real.sqrt (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat := by
      have hn_inv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)
      have hm_s := map_toEuclideanCLM_multivariateGaussian_iota
        (Real.sqrt (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0
        (hSig_pd.posSemidef.smul hn_inv_nn)
      have hcov_s : (Real.sqrt (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) * ((n : ℝ)⁻¹ • SigmaMat) *
          (Real.sqrt (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ = SigmaMat := by
        rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul, hsqn_sq,
          mul_inv_cancel₀ hn0, one_smul]
      rw [map_zero, hcov_s] at hm_s
      exact hm_s
    have hscale_hl : HasLaw
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Real.sqrt (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) SigmaMat)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) ((n : ℝ)⁻¹ • SigmaMat)) :=
      { aemeasurable := (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Real.sqrt (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))).continuous.measurable.aemeasurable
        map_eq := hscale }
    refine (HasLaw.comp hscale_hl hD_law).congr (ae_of_all _ fun ω => ?_)
    ext a
    simp
  let U_fn : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun d => (n : ℝ) * (d.ofLp ⬝ᵥ (SigmaMat⁻¹ *ᵥ d.ofLp))
  have hU_fn_meas : Measurable U_fn := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ => ?_)
    exact ((EuclideanSpace.proj a).continuous.measurable).mul
      (Finset.measurable_sum Finset.univ fun b _ =>
        measurable_const.mul ((EuclideanSpace.proj b).continuous.measurable))
  let U : Ω → ℝ := fun ω => U_fn (D ω)
  have hU_meas : Measurable U := hU_fn_meas.comp hD_meas
  have hU_law : HasLaw U (chiSquared m) P := by
    have hq := Hansen_PSE.Ch05.theorem_5_19_hasLaw hm hSig_pd hD_scaled_law
    refine hq.congr (ae_of_all _ fun ω => ?_)
    dsimp only [U, U_fn]
    symm
    rw [Matrix.inner_toEuclideanCLM,
      show (Real.sqrt (n : ℝ) • D ω).ofLp = Real.sqrt (n : ℝ) • (D ω).ofLp from rfl,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsqn_sq]
  have hU_pos_ae : ∀ᵐ ω ∂P, 0 < U ω := by
    have hpos := chiSquared_ae_pos hm
    rw [ae_iff] at hpos ⊢
    have hIic : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
    have hpre : {ω : Ω | ¬ 0 < U ω} = U ⁻¹' {x : ℝ | ¬ 0 < x} := rfl
    rw [hpre, hIic, ← Measure.map_apply hU_meas measurableSet_Iic, hU_law.map_eq, ← hIic]
    exact hpos
  have hD_ne_ae : ∀ᵐ d ∂(P.map D), d ≠ 0 := by
    have hD0_meas : MeasurableSet ({0} : Set (EuclideanSpace ℝ (Fin m))) :=
      measurableSet_singleton 0
    rw [ae_iff]
    have hset : {d : EuclideanSpace ℝ (Fin m) | ¬ d ≠ 0} = {0} := by ext d; simp
    rw [hset, Measure.map_apply hD_meas hD0_meas]
    have hsub_null : D ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin m))) ⊆ {ω : Ω | ¬ 0 < U ω} := by
      intro ω hω hUpos
      have hD0 : D ω = 0 := hω
      have hU0 : U ω = 0 := by simp [U, U_fn, hD0]
      linarith
    exact measure_mono_null hsub_null (ae_iff.mp hU_pos_ae)
  -- Denominator chi-square `V` and independence `IndepFun U V P` by conditioning on `D`.
  let V_fn : EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ → ℝ :=
    fun p => (p.1.ofLp ⬝ᵥ (p.2⁻¹ *ᵥ p.1.ofLp))⁻¹ * (p.1.ofLp ⬝ᵥ (SigmaMat⁻¹ *ᵥ p.1.ofLp))
  have hV_fn_meas : Measurable V_fn := by
    refine (Finset.measurable_sum Finset.univ fun a _ => ?_).inv.mul
      (Finset.measurable_sum Finset.univ fun a _ => ?_)
    · refine (((EuclideanSpace.proj a).continuous.measurable).comp measurable_fst).mul ?_
      exact Finset.measurable_sum Finset.univ fun b _ =>
        ((measurable_matrix_inv_entry a b).comp measurable_snd).mul
          (((EuclideanSpace.proj b).continuous.measurable).comp measurable_fst)
    · refine (((EuclideanSpace.proj a).continuous.measurable).comp measurable_fst).mul ?_
      exact Finset.measurable_sum Finset.univ fun b _ =>
        measurable_const.mul (((EuclideanSpace.proj b).continuous.measurable).comp measurable_fst)
  let V : Ω → ℝ := fun ω => V_fn (D ω, W ω)
  have hV_meas : Measurable V := hV_fn_meas.comp (hD_meas.prodMk hW_meas)
  have hprod_DW : P.map (fun ω => (D ω, W ω)) =
      (P.map D).prod (wishartMeasure (n - 1) m SigmaMat) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hD_meas.aemeasurable hW_meas.aemeasurable).mp
      hDW_ind, hW'_law.map_eq]
  have hUV_joint : ∀ {B₁ B₂ : Set ℝ}, MeasurableSet B₁ → MeasurableSet B₂ →
      P (U ⁻¹' B₁ ∩ V ⁻¹' B₂) = P (U ⁻¹' B₁) * (chiSquared (n - m)) B₂ := by
    intro B₁ B₂ hB₁ hB₂
    let E : Set (EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ) :=
      ((U_fn ∘ Prod.fst) ⁻¹' B₁) ∩ (V_fn ⁻¹' B₂)
    have hE_meas : MeasurableSet E := ((hU_fn_meas.comp measurable_fst) hB₁).inter (hV_fn_meas hB₂)
    have hlhs : P (U ⁻¹' B₁ ∩ V ⁻¹' B₂) =
        ∫⁻ d, (wishartMeasure (n - 1) m SigmaMat) (Prod.mk d ⁻¹' E) ∂(P.map D) := by
      change P ((fun ω => (D ω, W ω)) ⁻¹' E) = _
      rw [← Measure.map_apply (hD_meas.prodMk hW_meas) hE_meas, hprod_DW,
        Measure.prod_apply hE_meas]
    rw [hlhs]
    have hslice : ∀ᵐ d ∂(P.map D),
        (wishartMeasure (n - 1) m SigmaMat) (Prod.mk d ⁻¹' E) =
          Set.indicator (U_fn ⁻¹' B₁) (fun _ => (chiSquared (n - m)) B₂) d := by
      filter_upwards [hD_ne_ae] with d hd_ne
      have hd_ofLp_ne : d.ofLp ≠ 0 := fun h0 => hd_ne (by ext a; exact congr_fun h0 a)
      by_cases hdB : d ∈ U_fn ⁻¹' B₁
      · rw [Set.indicator_of_mem hdB]
        have hpre_d : Prod.mk d ⁻¹' E = (fun M => V_fn (d, M)) ⁻¹' B₂ := by
          ext M; simp [E, Set.mem_preimage.mp hdB]
        have hd_meas : Measurable (fun M : Matrix (Fin m) (Fin m) ℝ => V_fn (d, M)) :=
          hV_fn_meas.comp (measurable_const.prodMk measurable_id)
        have hid_W : HasLaw (id : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ)
            (wishartMeasure (n - 1) m SigmaMat) (wishartMeasure (n - 1) m SigmaMat) :=
          ⟨aemeasurable_id, Measure.map_id⟩
        have h11 := (theorem_11_11 hm hmn1 hSig_pd hd_ofLp_ne hid_W).2.1
        have hn_dof : (n - 1) - m + 1 = n - m := by omega
        rw [hn_dof] at h11
        rw [hpre_d, ← Measure.map_apply hd_meas hB₂]
        exact congrArg (fun ν => ν B₂) h11.map_eq
      · rw [Set.indicator_of_notMem hdB]
        have hpre_empty : Prod.mk d ⁻¹' E = ∅ := by
          ext M; simp [E, show U_fn d ∉ B₁ from hdB]
        rw [hpre_empty, measure_empty]
    rw [lintegral_congr_ae hslice, lintegral_indicator (hU_fn_meas hB₁), setLIntegral_const,
      Measure.map_apply hD_meas (hU_fn_meas hB₁), mul_comm]
    rfl
  have hV_law : HasLaw V (chiSquared (n - m)) P := by
    refine ⟨hV_meas.aemeasurable, Measure.ext fun B₂ hB₂ => ?_⟩
    rw [Measure.map_apply hV_meas hB₂]
    have h := hUV_joint MeasurableSet.univ hB₂
    simpa [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] using h
  have hUV_ind : IndepFun U V P := by
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun B₁ B₂ hB₁ hB₂ => ?_
    rw [hUV_joint hB₁ hB₂, ← hV_law.map_eq, Measure.map_apply hV_meas hB₂]
  have hV_pos_ae : ∀ᵐ ω ∂P, 0 < V ω := by
    have hpos := chiSquared_ae_pos hnm_pos
    rw [ae_iff] at hpos ⊢
    have hIic : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
    have hpre : {ω : Ω | ¬ 0 < V ω} = V ⁻¹' {x : ℝ | ¬ 0 < x} := rfl
    rw [hpre, hIic, ← Measure.map_apply hV_meas measurableSet_Iic, hV_law.map_eq, ← hIic]
    exact hpos
  -- Combine `U ~ χ²_m` and `V ~ χ²_{n-m}` (`U ⟂ V`) via PSE Theorem 5.21 (`theorem_5_21_nat`).
  have hF_law := Hansen_PSE.Ch05.theorem_5_21_nat hm hnm_pos hUV_ind hU_law hV_law
  rw [hnm_cast] at hF_law
  refine ⟨hcov_ae_unit, fun ω => hTSq_id (fun i => Y i ω), ?_⟩
  refine hF_law.congr ?_
  filter_upwards [hall_ae, hW_ae_unit, hU_pos_ae, hV_pos_ae] with ω hω hWu hUpos hVpos
  have hTSq_eq_Y' : StatLean.HypothesisTesting.hotellingTSq (fun i => Y i ω - μ) =
      StatLean.HypothesisTesting.hotellingTSq (fun i => Y' i ω - μ) := by
    simp [hω]
  rw [hTSq_eq_Y', hTSq_id (fun i => Y' i ω)]
  -- Express `sampleCovMatrix⁻¹` as `(n - 1) • (W ω)⁻¹`.
  have hcov_inv : (StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω))⁻¹ =
      ((n : ℝ) - 1) • (W ω)⁻¹ := by
    let S := StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω)
    have hS_eq : S = ((n : ℝ) - 1)⁻¹ • W ω := by
      dsimp [W, S]; rw [smul_smul, inv_mul_cancel₀ hn1_ne, one_smul]
    have hmul : S * (((n : ℝ) - 1) • (W ω)⁻¹) = 1 := by
      rw [hS_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn1_ne,
        one_smul, Matrix.mul_nonsing_inv _ hWu]
    have hS_unit : IsUnit S.det := Matrix.isUnit_det_of_right_inverse hmul
    calc S⁻¹ = S⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = S⁻¹ * (S * (((n : ℝ) - 1) • (W ω)⁻¹)) := by rw [hmul]
      _ = (S⁻¹ * S) * (((n : ℝ) - 1) • (W ω)⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (((n : ℝ) - 1) • (W ω)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hS_unit]
      _ = ((n : ℝ) - 1) • (W ω)⁻¹ := Matrix.one_mul _
  set q_S : ℝ := (D ω).ofLp ⬝ᵥ (SigmaMat⁻¹ *ᵥ (D ω).ofLp)
  set q_W : ℝ := (D ω).ofLp ⬝ᵥ ((W ω)⁻¹ *ᵥ (D ω).ofLp)
  have hU_val : U ω = (n : ℝ) * q_S := rfl
  have hV_val : V ω = q_W⁻¹ * q_S := rfl
  have hqS_ne : q_S ≠ 0 := by intro h0; rw [hU_val, h0, mul_zero] at hUpos; exact lt_irrefl 0 hUpos
  have hqW_ne : q_W ≠ 0 := by
    intro h0; rw [hV_val, h0, _root_.inv_zero, zero_mul] at hVpos; exact lt_irrefl 0 hVpos
  have hquad_cov : (D ω).ofLp ⬝ᵥ ((StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω))⁻¹ *ᵥ
      (D ω).ofLp) = ((n : ℝ) - 1) * q_W := by
    rw [hcov_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  symm
  change (U ω / (m : ℝ)) / (V ω / ((n : ℝ) - (m : ℝ))) =
    (((n : ℝ) - (m : ℝ)) / ((m : ℝ) * ((n : ℝ) - 1))) *
      ((n : ℝ) * ((D ω).ofLp ⬝ᵥ ((StatLean.HypothesisTesting.sampleCovMatrix (fun i => Y' i ω))⁻¹ *ᵥ
        (D ω).ofLp)))
  rw [hU_val, hV_val, hquad_cov]
  field_simp [hm0, hnm0, hn1_ne, hqS_ne, hqW_ne]

end Hansen_METRICS.Ch11
