import Hansen_PSE.Common.StudentT
import Hansen_PSE.Common.FisherF
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Ch05.MultivariateNormal
import Hansen_PSE.Ch05.QuadraticFormsAndRatios
import StatLean.MultipleTesting.ForMathlib.ChiSquared
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Variance
import Hansen_METRICS.Ch05.NormalDistributionsAndMLE

/-!
ECON Chapter 5, Part 2: Exact Finite-Sample Inference, Likelihood Ratio, and Cramér-Rao Bound.

Formalizes Sections 5.7-5.14 of Bruce E. Hansen (2022), *Econometrics*, Chapter 5:
- `theorem_5_6` (`Theorem 5.6`: normal OLS residual vector and conditional independence `β̂ ⟂ ê`),
- `theorem_5_7` (`Theorem 5.7`: `(n - k) s² / σ² ~ χ²_{n - k}` and `s² ⟂ β̂`),
- `theorem_5_8` (`Theorem 5.8`: exact Student `t_{n - k}` law of classical `t`-ratios),
- `theorem_5_9` (`Theorem 5.9`: exact `1 - α` Student `t` confidence interval coverage),
- `theorem_5_10` (`Theorem 5.10`: `≥ 0.95` coverage of `[β̂_j ± 2 s(β̂_j)]` for `61 ≤ n - k`),
- `theorem_5_11` (`Theorem 5.11`: exact `1 - α` chi-square confidence interval for `σ²`),
- `theorem_5_12` (`Theorem 5.12`: exact level `α` two-sided `t`-test),
- `result_5_13_normal_regression_log_likelihood` (`Result 5.13`: normal regression `LR = n log(σ̃² / σ̂²)`),
- `result_5_13_equivalent_f_statistic` (`Result 5.13`: monotone equivalence between `LR` and `F`),
- `theorem_5_13` (`Theorem 5.13`: exact null `F_{q, n - k}` distribution and level `α` `F`-test),
- `result_5_14_normal_regression_information_matrix` (`Result 5.14`: Fisher information `diag(σ⁻² Xᵀ X, n / (2 σ⁴))`),
- `result_5_14_cram_r_rao_lower` (`Result 5.14`: multivariate Cramér-Rao bound and OLS `β̂` attainment),
- `result_5_14_inefficiency_unbiased_variance_estimator` (`Result 5.14`: `Var[s²] = 2 σ⁴ / (n - k) > 2 σ⁴ / n`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology RealInnerProductSpace Nat

namespace Hansen_METRICS.Ch05

private lemma ols_add_err {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hdet : IsUnit (Aᵀ * A).det) (b : Fin m → ℝ) (u : Fin n → ℝ) :
    (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ b + u)) = b + (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ u) := by
  have hcanc : (Aᵀ * A)⁻¹ * (Aᵀ * A) = 1 := Matrix.nonsing_inv_mul _ hdet
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (Aᵀ * A)⁻¹ Aᵀ A, hcanc, Matrix.one_mulVec]

private lemma ols_res_err {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hdet : IsUnit (Aᵀ * A).det) (b : Fin m → ℝ) (u : Fin n → ℝ) :
    (A *ᵥ b + u) - A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ b + u))) =
      (1 - A * (Aᵀ * A)⁻¹ * Aᵀ) *ᵥ u := by
  rw [ols_add_err hdet b u, Matrix.mulVec_add, add_sub_add_left_eq_sub,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma rank_eq_iff_posDef_and_isUnit {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    X.rank = k ↔ (Xᵀ * X).PosDef ∧ IsUnit (Xᵀ * X).det := by
  constructor
  · intro hrank
    have hker0 : LinearMap.ker X.mulVecLin = ⊥ := by
      have hrr := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      change X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) =
        Module.finrank ℝ (Fin k → ℝ) at hrr
      rw [hrank, Module.finrank_fin_fun] at hrr
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hpd : (Xᵀ * X).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · simp only [star_trivial]
        have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin n, ((X *ᵥ v) i) ^ 2 := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp [dotProduct, sq]
        rw [hdot]
        have hXv_ne : X *ᵥ v ≠ 0 := by
          intro h0
          have hmem : v ∈ LinearMap.ker X.mulVecLin := h0
          rw [hker0, Submodule.mem_bot] at hmem
          exact hv hmem
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXv_ne
        exact Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    exact ⟨hpd, isUnit_iff_ne_zero.mpr hpd.det_pos.ne'⟩
  · rintro ⟨_hpd, hdet⟩
    have hunit_mat : IsUnit (Xᵀ * X) := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mpr hdet
    have hrank_gram : (Xᵀ * X).rank = k := by
      simpa using Matrix.rank_of_isUnit (Xᵀ * X) hunit_mat
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.rank_conjTranspose_mul_self] at hrank_gram
    exact hrank_gram

private lemma measurable_nonsing_inv {p : ℕ} :
    Measurable (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹) := by
  have hentryB : ∀ (i j : Fin p), Measurable (fun B : Matrix (Fin p) (Fin p) ℝ => B i j) :=
    fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hfn : (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹ r c) =
      fun B => (B.det)⁻¹ * (B.updateRow c (Pi.single r (1 : ℝ))).det := by
    ext B
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [hfn]
  have hdet : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B.det) := by fun_prop
  have hupd : Measurable (fun B : Matrix (Fin p) (Fin p) ℝ =>
      B.updateRow c (Pi.single r (1 : ℝ))) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases h : i = c
    · subst h; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne h]; exact hentryB i j
  exact hdet.measurable.inv.mul (hdet.measurable.comp hupd)

private lemma measurable_gram {n m : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => Aᵀ * A) := by
  have hentry : ∀ (i : Fin n) (q : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun i _ => (hentry i r).mul (hentry i c)

private lemma measurable_proj {n m : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A * (Aᵀ * A)⁻¹ * Aᵀ) := by
  have hinv : Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A)⁻¹) :=
    measurable_nonsing_inv.comp measurable_gram
  have hentryA : ∀ (i : Fin n) (q : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  have hentryInv : ∀ (q₁ q₂ : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A)⁻¹ q₁ q₂) :=
    fun q₁ q₂ => (measurable_pi_apply q₂).comp ((measurable_pi_apply q₁).comp hinv)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hexp : (fun A : Matrix (Fin n) (Fin m) ℝ => (A * (Aᵀ * A)⁻¹ * Aᵀ) r c) =
      fun A => ∑ q₁ : Fin m, (∑ q₂ : Fin m, A r q₂ * (Aᵀ * A)⁻¹ q₂ q₁) * A c q₁ := by
    ext A; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hexp]
  refine Finset.measurable_sum Finset.univ fun q₁ _ => ?_
  exact (Finset.measurable_sum Finset.univ fun q₂ _ =>
    (hentryA r q₂).mul (hentryInv q₂ q₁)).mul (hentryA c q₁)

private lemma measurable_annih {n m : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => 1 - A * (Aᵀ * A)⁻¹ * Aᵀ) := by
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hexp : (fun A : Matrix (Fin n) (Fin m) ℝ =>
      ((1 : Matrix (Fin n) (Fin n) ℝ) - A * (Aᵀ * A)⁻¹ * Aᵀ) r c) =
      fun A => (1 : Matrix (Fin n) (Fin n) ℝ) r c - (A * (Aᵀ * A)⁻¹ * Aᵀ) r c :=
    funext fun _ => rfl
  rw [hexp]
  exact measurable_const.sub ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_proj))

private lemma measurableSet_full_rank {n k : ℕ} :
    MeasurableSet {M : Matrix (Fin n) (Fin k) ℝ | M.rank = k} := by
  have heq : {M : Matrix (Fin n) (Fin k) ℝ | M.rank = k} = {M | (Mᵀ * M).det ≠ 0} := by
    ext M
    change M.rank = k ↔ (Mᵀ * M).det ≠ 0
    refine ⟨fun hrk => isUnit_iff_ne_zero.mp ((rank_eq_iff_posDef_and_isUnit M).mp hrk).2,
      fun hne => ?_⟩
    have hunit : IsUnit (Mᵀ * M) :=
      (Matrix.isUnit_iff_isUnit_det (Mᵀ * M)).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrg : (Mᵀ * M).rank = k := by
      simpa using Matrix.rank_of_isUnit (Mᵀ * M) hunit
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.rank_conjTranspose_mul_self] at hrg
  rw [heq]
  exact ((by fun_prop : Continuous fun M : Matrix (Fin n) (Fin k) ℝ =>
    (Mᵀ * M).det).isOpen_preimage {x : ℝ | x ≠ 0} isOpen_ne).measurableSet

private lemma hasLaw_norm_sq_symm_idempotent_central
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
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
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
    refine Finset.sum_congr rfl fun r _ => by simp [B, mulVec, dotProduct]
  have hBz : HasLaw (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect B (z ω))
      (multivariateGaussian 0 1) P := by
    have h := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 B Matrix.PosSemidef.one hz
    simpa [map_zero, zero_add, Matrix.mul_one, hBBt] using h
  exact (Hansen_PSE.Ch05.theorem_5_18_multivariate hν hBz).congr (ae_of_all _ fun ω => by
    dsimp only
    rw [hnorm_eq (z ω).ofLp]; rfl)

private lemma hasLaw_stdNormal_of_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) :
    HasLaw (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect
      (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) (e ω))
      (multivariateGaussian 0 1) P := by
  have hm := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.PosSemidef.one.smul (sq_nonneg σ)) he
  have hcov : (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (σ ^ 2 • 1) *
      (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext i₁ i₂
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h12 : i₁ = i₂
    · subst h12; simp only [ite_true]; field_simp [hσ.ne']
    · simp [h12]
  rw [map_zero, add_zero, hcov] at hm
  exact hm.congr (ae_of_all _ fun ω => (zero_add _).symm)

private lemma hasLaw_and_indepFun_of_indepFun_cond
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {n k : ℕ}
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    {S_good : Set (Matrix (Fin n) (Fin k) ℝ)} (hS_meas : MeasurableSet S_good)
    (hX_good : ∀ᵐ ω ∂P, X ω ∈ S_good)
    {μ_e : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ_e]
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P) (he_law : HasLaw e μ_e P)
    {g₁ : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hg₁_meas : Measurable g₁)
    {g₂ : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → β} (hg₂_meas : Measurable g₂)
    {ν₁ : Measure ℝ} [IsProbabilityMeasure ν₁]
    (h_cond_law : ∀ M ∈ S_good, HasLaw (fun u => g₁ (M, u)) ν₁ μ_e)
    (h_cond_ind : ∀ M ∈ S_good, IndepFun (fun u => g₁ (M, u)) (fun u => g₂ (M, u)) μ_e) :
    HasLaw (fun ω => g₁ (X ω, e ω)) ν₁ P ∧
      IndepFun (fun ω => g₁ (X ω, e ω)) (fun ω => (g₂ (X ω, e ω), X ω)) P := by
  have : IsProbabilityMeasure (P.map e) := by rw [he_law.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map he_law.aemeasurable
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_aemeasurable hX_meas.aemeasurable
  have hprod : P.map (fun ω => (X ω, e ω)) = (P.map X).prod μ_e := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable he_meas.aemeasurable).mp
      he_ind.symm, he_law.map_eq]
  have hae_M : ∀ᵐ M ∂(P.map X), M ∈ S_good := by
    have hc : {M : Matrix (Fin n) (Fin k) ℝ | M ∉ S_good} = S_goodᶜ := rfl
    rw [ae_iff, hc, Measure.map_apply hX_meas hS_meas.compl]
    exact mem_ae_iff.mp hX_good
  have hjoint : ∀ {B₁ : Set ℝ} {B₂ : Set (β × Matrix (Fin n) (Fin k) ℝ)},
      MeasurableSet B₁ → MeasurableSet B₂ →
      P ((fun ω => g₁ (X ω, e ω)) ⁻¹' B₁ ∩ (fun ω => (g₂ (X ω, e ω), X ω)) ⁻¹' B₂) =
        ν₁ B₁ * P ((fun ω => (g₂ (X ω, e ω), X ω)) ⁻¹' B₂) := by
    intro B₁ B₂ hB₁ hB₂
    let E₂ : Set (Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n)) :=
      (fun p => (g₂ p, p.1)) ⁻¹' B₂
    let E₁₂ : Set (Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n)) :=
      (g₁ ⁻¹' B₁) ∩ E₂
    have hE₂_m : MeasurableSet E₂ := (hg₂_meas.prodMk measurable_fst) hB₂
    have hE₁₂_m : MeasurableSet E₁₂ := (hg₁_meas hB₁).inter hE₂_m
    have hlhs : P ((fun ω => g₁ (X ω, e ω)) ⁻¹' B₁ ∩ (fun ω => (g₂ (X ω, e ω), X ω)) ⁻¹' B₂) =
        ∫⁻ M, μ_e (Prod.mk M ⁻¹' E₁₂) ∂(P.map X) := by
      change P ((fun ω => (X ω, e ω)) ⁻¹' E₁₂) = _
      rw [← Measure.map_apply (hX_meas.prodMk he_meas) hE₁₂_m, hprod, Measure.prod_apply hE₁₂_m]
    have hrhs : P ((fun ω => (g₂ (X ω, e ω), X ω)) ⁻¹' B₂) =
        ∫⁻ M, μ_e (Prod.mk M ⁻¹' E₂) ∂(P.map X) := by
      change P ((fun ω => (X ω, e ω)) ⁻¹' E₂) = _
      rw [← Measure.map_apply (hX_meas.prodMk he_meas) hE₂_m, hprod, Measure.prod_apply hE₂_m]
    have hslice_ae : (fun M => μ_e (Prod.mk M ⁻¹' E₁₂)) =ᵐ[P.map X]
        fun M => ν₁ B₁ * μ_e (Prod.mk M ⁻¹' E₂) := by
      filter_upwards [hae_M] with M hM
      let B₂_M : Set β := (fun b => (b, M)) ⁻¹' B₂
      have hB₂_M : MeasurableSet B₂_M := (measurable_id.prodMk measurable_const) hB₂
      have hpre12 : Prod.mk M ⁻¹' E₁₂ =
          ((fun u => g₁ (M, u)) ⁻¹' B₁) ∩ ((fun u => g₂ (M, u)) ⁻¹' B₂_M) := rfl
      have hpre2 : Prod.mk M ⁻¹' E₂ = (fun u => g₂ (M, u)) ⁻¹' B₂_M := rfl
      rw [hpre12, hpre2,
        indepFun_iff_measure_inter_preimage_eq_mul.mp (h_cond_ind M hM) B₁ B₂_M hB₁ hB₂_M]
      have hg₁M_m : Measurable (fun u => g₁ (M, u)) :=
        hg₁_meas.comp (measurable_const.prodMk measurable_id)
      rw [← Measure.map_apply hg₁M_m hB₁, (h_cond_law M hM).map_eq]
    rw [hlhs, hrhs, lintegral_congr_ae hslice_ae,
      lintegral_const_mul _ (measurable_measure_prodMk_left hE₂_m)]
  have hg₁X_m : Measurable (fun ω => g₁ (X ω, e ω)) := hg₁_meas.comp (hX_meas.prodMk he_meas)
  have hlaw1 : HasLaw (fun ω => g₁ (X ω, e ω)) ν₁ P := by
    refine ⟨hg₁X_m.aemeasurable, Measure.ext fun B₁ hB₁ => ?_⟩
    rw [Measure.map_apply hg₁X_m hB₁]
    have h := hjoint hB₁ MeasurableSet.univ
    simpa [preimage_univ, inter_univ, measure_univ] using h
  refine ⟨hlaw1, indepFun_iff_measure_inter_preimage_eq_mul.mpr fun B₁ B₂ hB₁ hB₂ => ?_⟩
  rw [hjoint hB₁ hB₂, ← hlaw1.map_eq, Measure.map_apply hg₁X_m hB₁]

/-- ECON Theorem 5.6.
Exact conditional normal distribution of the OLS residual vector `ê = Y - X β̂` and conditional
independence `β̂ ⟂ ê` in the normal regression model (`X.rank = k`). -/
theorem theorem_5_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β : Fin k → ℝ) (σ : ℝ)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → EuclideanSpace ℝ (Fin k) :=
      fun ω => WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y ω))
    let M : Matrix (Fin n) (Fin n) ℝ := 1 - X * (Xᵀ * X)⁻¹ * Xᵀ
    let e_hat : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω => WithLp.toLp 2 (Y ω - X *ᵥ (β_hat ω).ofLp)
    HasLaw e_hat (multivariateGaussian 0 (σ ^ 2 • M)) P ∧
      IndepFun β_hat e_hat P := by
  intro β_hat M e_hat
  have : IsProbabilityMeasure (P.map e) := by rw [he.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map he.aemeasurable
  obtain ⟨hpd, hdet⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  have hXXinv_T : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd.inv.isHermitian
  set A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hAX : A * X = 1 := by
    dsimp [A]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hM_symm : Mᵀ = M := by
    dsimp [M]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hXXinv_T, Matrix.mul_assoc]
  have hM_idem : M * M = M := by
    have hP_idem : (X * (Xᵀ * X)⁻¹ * Xᵀ) * (X * (Xᵀ * X)⁻¹ * Xᵀ) = X * (Xᵀ * X)⁻¹ * Xᵀ := by
      calc (X * (Xᵀ * X)⁻¹ * Xᵀ) * (X * (Xᵀ * X)⁻¹ * Xᵀ)
          = ((X * (Xᵀ * X)⁻¹) * (Xᵀ * X)) * ((Xᵀ * X)⁻¹ * Xᵀ) := by simp only [Matrix.mul_assoc]
        _ = (X * ((Xᵀ * X)⁻¹ * (Xᵀ * X))) * ((Xᵀ * X)⁻¹ * Xᵀ) := by rw [Matrix.mul_assoc X]
        _ = X * (Xᵀ * X)⁻¹ * Xᵀ := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc]
    dsimp [M]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, sub_zero]
  have hAMt : A * Mᵀ = 0 := by
    rw [hM_symm]; dsimp [A, M]
    rw [Matrix.mul_sub, Matrix.mul_one]
    have hcanc : (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹ * Xᵀ) = (Xᵀ * X)⁻¹ * Xᵀ := by
      calc (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹ * Xᵀ)
          = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * ((Xᵀ * X)⁻¹ * Xᵀ) := by simp only [Matrix.mul_assoc]
        _ = (Xᵀ * X)⁻¹ * Xᵀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [hcanc, sub_self]
  have hβ_pt : ∀ ω, β_hat ω =
      WithLp.toLp 2 β + ProbabilityTheory.matrixToEuclideanCLMRect A (e ω) := by
    intro ω; ext j
    simp only [β_hat, hY ω, WithLp.ofLp_add,
      ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Pi.add_apply]
    have hexp : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + (e ω).ofLp)) = β + A *ᵥ (e ω).ofLp := by
      rw [ols_add_err hdet β (e ω).ofLp, Matrix.mulVec_mulVec]
    exact congrFun hexp j
  have he_hat_pt : ∀ ω, e_hat ω = ProbabilityTheory.matrixToEuclideanCLMRect M (e ω) := by
    intro ω; ext i
    simp only [e_hat, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    exact congrFun (by dsimp [β_hat, M]; rw [hY ω]; exact ols_res_err hdet β (e ω).ofLp) i
  -- Part 1: Law of e_hat
  have he_hat_law : HasLaw e_hat (multivariateGaussian 0 (σ ^ 2 • M)) P := by
    have hm := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 M
      (Matrix.PosSemidef.one.smul (sq_nonneg σ)) he
    have hcov : M * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Mᵀ = σ ^ 2 • M := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hM_symm, hM_idem]
    rw [map_zero, add_zero, hcov] at hm
    exact hm.congr (ae_of_all _ fun ω => by dsimp only; rw [he_hat_pt ω, zero_add])
  -- Part 2: Independence of β_hat and e_hat
  let L₁ := ProbabilityTheory.matrixToEuclideanCLMRect A
  let L₂ := ProbabilityTheory.matrixToEuclideanCLMRect M
  have he_gauss : HasGaussianLaw e P := he.hasGaussianLaw
  have hpair_gauss : HasGaussianLaw (fun ω => (L₁ (e ω), L₂ (e ω))) P :=
    he_gauss.map_fun (ContinuousLinearMap.prod L₁ L₂)
  have hcov0 : ∀ (j : Fin k) (i : Fin n),
      cov[fun ω => (L₁ (e ω)) j, fun ω => (L₂ (e ω)) i; P] = 0 := by
    intro j i
    let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun u => (L₁ u) j
    let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun u => (L₂ u) i
    have hf₁ : Measurable f₁ := ((PiLp.continuous_apply 2 _ j).comp L₁.continuous).measurable
    have hf₂ : Measurable f₂ := ((PiLp.continuous_apply 2 _ i).comp L₂.continuous).measurable
    have hc := covariance_map hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable he.aemeasurable
    rw [he.map_eq] at hc
    change cov[f₁ ∘ e, f₂ ∘ e; P] = 0
    rw [← hc]
    set μ_e := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
    have hu_L2 : ∀ r : Fin n, MemLp (fun u : EuclideanSpace ℝ (Fin n) => u r) 2 μ_e :=
      fun r => (IsGaussian.memLp_two_id (μ := μ_e)).eval_piLp r
    have hf₁_sum : f₁ = fun u => ∑ r : Fin n, A j r * u r := by
      ext u; simp [f₁, L₁, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mulVec, dotProduct]
    have hf₂_sum : f₂ = fun u => ∑ c : Fin n, M i c * u c := by
      ext u; simp [f₂, L₂, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mulVec, dotProduct]
    rw [hf₁_sum, hf₂_sum,
      covariance_fun_sum_fun_sum (fun r => (hu_L2 r).const_mul (A j r))
        (fun c => (hu_L2 c).const_mul (M i c))]
    have hinner : ∀ r : Fin n,
        (∑ c : Fin n, cov[fun u : EuclideanSpace ℝ (Fin n) => A j r * u r,
          fun u => M i c * u c; μ_e]) = σ ^ 2 * (A j r * M i r) := by
      intro r
      have hterm : ∀ c : Fin n,
          cov[fun u : EuclideanSpace ℝ (Fin n) => A j r * u r, fun u => M i c * u c; μ_e] =
            if r = c then A j r * (M i c * σ ^ 2) else 0 := by
        intro c
        rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_eval_multivariateGaussian (Matrix.PosSemidef.one.smul (sq_nonneg σ)) r c]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [Finset.sum_eq_single r
        (fun c _ hne => by rw [hterm c, ite_eq_right hne.symm])
        (fun hr => False.elim (hr (Finset.mem_univ r))),
        hterm r, ite_eq_left rfl]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum0 : ∑ r : Fin n, A j r * M i r = (A * Mᵀ) j i := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum0, hAMt, Matrix.zero_apply, mul_zero]
  have hind_L := Hansen_PSE.Ch05.theorem_5_13_euclidean hpair_gauss hcov0
  have hind_shift : IndepFun (fun ω => WithLp.toLp 2 β + L₁ (e ω)) (fun ω => L₂ (e ω)) P :=
    hind_L.comp (measurable_const_add _) measurable_id
  exact ⟨he_hat_law, hind_shift.congr
    (ae_of_all _ fun ω => (hβ_pt ω).symm) (ae_of_all _ fun ω => (he_hat_pt ω).symm)⟩

/-- ECON Theorem 5.6.
Random-design (conditional on `X`) form of the residual law: if the design `X` is independent of
`e ~ N(0, σ² I_n)` and `Y = X β + e`, then the OLS residual vector `ê = Y - X β̂` has a
conditional law given `X` whose value at every full-rank design `x` is
`N(0, σ² (I_n - x (xᵀ x)⁻¹ xᵀ))`. -/
theorem theorem_5_6_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX : Measurable X)
    (β : Fin k → ℝ) (σ : ℝ)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) (hind : IndepFun X e P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    ∃ κ : Kernel (Matrix (Fin n) (Fin k) ℝ) (EuclideanSpace ℝ (Fin n)),
      HasCondDistrib
        (fun ω => WithLp.toLp 2 (Y ω - X ω *ᵥ (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)))) X κ P ∧
      ∀ x : Matrix (Fin n) (Fin k) ℝ, x.rank = k →
        κ x = multivariateGaussian 0 (σ ^ 2 • (1 - x * (xᵀ * x)⁻¹ * xᵀ)) := by
  let f : Matrix (Fin n) (Fin k) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x u => WithLp.toLp 2 ((x *ᵥ β + u.ofLp) -
      x *ᵥ ((xᵀ * x)⁻¹ *ᵥ (xᵀ *ᵥ (x *ᵥ β + u.ofLp))))
  have hmv1 : ∀ {v : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → Fin k → ℝ},
      Measurable v → Measurable (fun z => z.1 *ᵥ v z) := by
    intro v hv
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply j).comp hv)
  have hYm : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      z.1 *ᵥ β + (z.2).ofLp) :=
    (hmv1 (v := fun _ => β) measurable_const).add (by fun_prop)
  have hf : Measurable (Function.uncurry f) :=
    (WithLp.measurable_toLp 2 _).comp (hYm.sub (hmv1 (theorem_5_4_measurable_olsMap (n := n) β)))
  obtain ⟨hcd, happ⟩ := theorem_5_4_condDistrib_lift hX.aemeasurable he.aemeasurable hind hf
  refine ⟨(Kernel.id ×ₖ Kernel.const _ (P.map e)).map (Function.uncurry f), ?_, ?_⟩
  · have hfun : (fun ω => WithLp.toLp 2
          (Y ω - X ω *ᵥ (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)))) =
        fun ω => f (X ω) (e ω) := by
      funext ω; simp only [f, hY ω]
    rw [hfun]; exact hcd
  · intro x hx
    rw [happ x, he.map_eq]
    exact (theorem_5_6 (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1))
      hx β σ (e := id) HasLaw.id (Y := fun u => x *ᵥ β + u.ofLp) (fun _ => rfl)).1.map_eq

/-- ECON Theorem 5.7.
Exact chi-square distribution `(n - k) s² / σ² ~ χ²_{n - k}` and statistical independence
`s² ⟂ β̂` (both conditionally on `X` via `X = const` and unconditionally for random `X` with
`e ⟂ X` and `X.rank = k` a.s.) when `k < n` and `0 < σ`. -/
theorem theorem_5_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k < n) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → EuclideanSpace ℝ (Fin k) :=
      fun ω => WithLp.toLp 2 (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω))
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ (β_hat ω).ofLp) i) ^ 2
    HasLaw (fun ω => ((n - k : ℕ) : ℝ) * sSq ω / σ ^ 2) (chiSquared (n - k)) P ∧
      IndepFun sSq β_hat P := by
  intro β_hat sSq
  set ν : ℕ := n - k
  have hν_pos : 0 < ν := Nat.sub_pos_of_lt hkn
  have : NeZero ν := ⟨hν_pos.ne'⟩
  set μ_e := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
  let g₁ : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => (∑ i : Fin n, (((1 - p.1 * (p.1ᵀ * p.1)⁻¹ * p.1ᵀ) *ᵥ p.2.ofLp) i) ^ 2) / σ ^ 2
  let g₂ : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) :=
    fun p => WithLp.toLp 2 (β + (p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2.ofLp))
  have hg₁_meas : Measurable g₁ := by
    refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const (σ ^ 2)
    refine (Measurable.pow_const ?_ 2)
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun c _ =>
      (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
        (measurable_annih.comp measurable_fst)))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp measurable_snd)
  have hg₂_meas : Measurable g₂ := by
    have hXiq : ∀ (i : Fin n) (q : Fin k),
        Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) => p.1 i q) :=
      fun i q => (measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_fst)
    have hinv_jq : ∀ (j q : Fin k),
        Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
          (p.1ᵀ * p.1)⁻¹ j q) :=
      fun j q => (measurable_pi_apply q).comp ((measurable_pi_apply j).comp
        (measurable_nonsing_inv.comp (measurable_gram.comp measurable_fst)))
    have hui : ∀ i : Fin n,
        Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) => p.2.ofLp i) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
    have hexp : (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        (β + (p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2.ofLp)) j) =
        fun p => β j + ∑ q : Fin k, (p.1ᵀ * p.1)⁻¹ j q * ∑ i : Fin n, p.1 i q * p.2.ofLp i := by
      ext p; simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply]
    rw [hexp]
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun q _ => ?_)
    exact (hinv_jq j q).mul (Finset.measurable_sum Finset.univ fun i _ => (hXiq i q).mul (hui i))
  have hcond : ∀ M ∈ {M : Matrix (Fin n) (Fin k) ℝ | M.rank = k},
      HasLaw (fun u => g₁ (M, u)) (chiSquared ν) μ_e ∧
        IndepFun (fun u => g₁ (M, u)) (fun u => g₂ (M, u)) μ_e := by
    intro M hMrank
    obtain ⟨hpd_M, hdet_M⟩ := (rank_eq_iff_posDef_and_isUnit M).mp hMrank
    let M_ann : Matrix (Fin n) (Fin n) ℝ := 1 - M * (Mᵀ * M)⁻¹ * Mᵀ
    have hM_symm : M_annᵀ = M_ann := by
      dsimp [M_ann]
      have hinv_s : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_M.inv.isHermitian
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hinv_s, Matrix.mul_assoc]
    have hM_idem : M_ann * M_ann = M_ann := by
      have hP_idem : (M * (Mᵀ * M)⁻¹ * Mᵀ) * (M * (Mᵀ * M)⁻¹ * Mᵀ) = M * (Mᵀ * M)⁻¹ * Mᵀ := by
        calc (M * (Mᵀ * M)⁻¹ * Mᵀ) * (M * (Mᵀ * M)⁻¹ * Mᵀ)
            = ((M * (Mᵀ * M)⁻¹) * (Mᵀ * M)) * ((Mᵀ * M)⁻¹ * Mᵀ) := by simp only [Matrix.mul_assoc]
          _ = (M * ((Mᵀ * M)⁻¹ * (Mᵀ * M))) * ((Mᵀ * M)⁻¹ * Mᵀ) := by rw [Matrix.mul_assoc M]
          _ = M * (Mᵀ * M)⁻¹ * Mᵀ := by
                rw [Matrix.nonsing_inv_mul _ hdet_M, Matrix.mul_one, Matrix.mul_assoc]
      dsimp [M_ann]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, sub_zero]
    have hM_tr : M_ann.trace = (ν : ℝ) := by
      have htr_P : (M * (Mᵀ * M)⁻¹ * Mᵀ).trace = (k : ℝ) := by
        rw [Matrix.trace_mul_comm (M * (Mᵀ * M)⁻¹) Mᵀ, ← Matrix.mul_assoc Mᵀ M (Mᵀ * M)⁻¹,
          Matrix.mul_nonsing_inv _ hdet_M, Matrix.trace_one, Fintype.card_fin]
      dsimp [M_ann, ν]
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_P, Nat.cast_sub hkn.le]
    have hid_e : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_e μ_e :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hz_std := hasLaw_stdNormal_of_scale hσ hid_e
    have hQ_law := hasLaw_norm_sq_symm_idempotent_central hν_pos hM_symm hM_idem hM_tr hz_std
    have hg₁_eq : (fun u => g₁ (M, u)) =
        fun u => ∑ i : Fin n, ((M_ann *ᵥ (ProbabilityTheory.matrixToEuclideanCLMRect
          (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u).ofLp) i) ^ 2 := by
      ext u
      dsimp only [g₁]
      have hsc : (ProbabilityTheory.matrixToEuclideanCLMRect
          (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u).ofLp = σ⁻¹ • u.ofLp := by
        ext i; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ((M_ann *ᵥ (ProbabilityTheory.matrixToEuclideanCLMRect
          (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u).ofLp) i) =
          σ⁻¹ * ((1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ u.ofLp) i := by
        rw [hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hi]
      field_simp [hσ.ne']
    have hlaw_M : HasLaw (fun u => g₁ (M, u)) (chiSquared ν) μ_e := by
      rwa [hg₁_eq]
    -- Conditional independence from Theorem 5.6
    obtain ⟨_, hind_56⟩ := theorem_5_6 hMrank β σ hid_e (Y := fun u => M *ᵥ β + u.ofLp)
      (fun _ => rfl)
    have hβM_eq : (fun u : EuclideanSpace ℝ (Fin n) =>
        WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ β + u.ofLp)))) = fun u => g₂ (M, u) := by
      ext u j
      exact congrFun (ols_add_err hdet_M β u.ofLp) j
    have hehat_norm : (fun u : EuclideanSpace ℝ (Fin n) => g₁ (M, u)) =
        (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2 / σ ^ 2) ∘
          (fun u : EuclideanSpace ℝ (Fin n) =>
            WithLp.toLp 2 ((M *ᵥ β + u.ofLp) - M *ᵥ
              ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ β + u.ofLp))))) := by
      ext u
      simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
      have hexp_u := ols_res_err hdet_M β u.ofLp
      dsimp [g₁]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (· ^ 2) (congrFun hexp_u i).symm
    have hind_M : IndepFun (fun u => g₁ (M, u)) (fun u => g₂ (M, u)) μ_e := by
      rw [hehat_norm, ← hβM_eq]
      exact hind_56.symm.comp ((continuous_norm.pow 2).measurable.div_const (σ ^ 2)) measurable_id
    exact ⟨hlaw_M, hind_M⟩
  obtain ⟨hlaw_g1, hind_g12⟩ := hasLaw_and_indepFun_of_indepFun_cond hX_meas
    measurableSet_full_rank hX_rank he_meas he_ind he_law hg₁_meas hg₂_meas
    (fun M hM => (hcond M hM).1) (fun M hM => (hcond M hM).2)
  have hν_ne : ((ν : ℝ)) ≠ 0 := (Nat.cast_pos.mpr hν_pos).ne'
  have hQ_ae : (fun ω => g₁ (X ω, e ω)) =ᵐ[P] fun ω => (ν : ℝ) * sSq ω / σ ^ 2 := by
    filter_upwards [hX_rank] with ω hrk
    obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
    have hres_eq : Y ω - X ω *ᵥ (β_hat ω).ofLp =
        (1 - X ω * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ) *ᵥ (e ω).ofLp := by
      dsimp [β_hat]; rw [hY ω]; exact ols_res_err hdet_X β (e ω).ofLp
    dsimp [sSq, g₁]
    simp_rw [← Pi.sub_apply, hres_eq]
    rw [mul_inv_cancel_left₀ hν_ne]
  have hβ_ae : (fun ω => g₂ (X ω, e ω)) =ᵐ[P] β_hat := by
    filter_upwards [hX_rank] with ω hrk
    obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
    ext j
    exact (congrFun (by dsimp [β_hat]; rw [hY ω]; exact ols_add_err hdet_X β (e ω).ofLp) j).symm
  have hQ_law_final : HasLaw (fun ω => (ν : ℝ) * sSq ω / σ ^ 2) (chiSquared ν) P :=
    hlaw_g1.congr hQ_ae.symm
  have hind_Q_β : IndepFun (fun ω => (ν : ℝ) * sSq ω / σ ^ 2) β_hat P :=
    (hind_g12.comp measurable_id measurable_fst).congr hQ_ae hβ_ae
  have hsSq_eq : sSq = (fun q : ℝ => (σ ^ 2 / (ν : ℝ)) * q) ∘
      (fun ω => (ν : ℝ) * sSq ω / σ ^ 2) := by
    ext ω; dsimp only [Function.comp_apply]; field_simp [hν_ne, hσ.ne']
  refine ⟨hQ_law_final, ?_⟩
  rw [hsSq_eq]
  exact hind_Q_β.comp (measurable_const_mul _) measurable_id

/-- ECON Theorem 5.8.
Exact Student `t_{n - k}` distribution of the classical `t`-ratio
`T = (β̂_j - β_j) / √(s² [(Xᵀ X)⁻¹]_{jj})` (both conditionally on `X` and unconditionally for
random `X` with `e ⟂ X` and `X.rank = k` a.s.) when `k < n` and `0 < σ`. -/
theorem theorem_5_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k < n) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin k)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    let se_j : Ω → ℝ := fun ω => Real.sqrt (sSq ω * ((X ω)ᵀ * X ω)⁻¹ j j)
    HasLaw (fun ω => (β_hat ω j - β j) / se_j ω) (studentT ((n - k : ℕ) : ℝ)) P := by
  intro β_hat sSq se_j
  set ν : ℕ := n - k
  have hν_pos : 0 < ν := Nat.sub_pos_of_lt hkn
  have hν_real : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
  have : IsProbabilityMeasure (studentT (ν : ℝ)) := isProbabilityMeasure_studentT hν_real
  set μ_e := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
  let tFn : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p =>
      (((p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2.ofLp)) j) /
        Real.sqrt ((((ν : ℝ)⁻¹ * ∑ i : Fin n,
          (((1 - p.1 * (p.1ᵀ * p.1)⁻¹ * p.1ᵀ) *ᵥ p.2.ofLp) i) ^ 2)) *
            (p.1ᵀ * p.1)⁻¹ j j)
  have htFn_meas : Measurable tFn := by
    have hinv_m : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        (p.1ᵀ * p.1)⁻¹) :=
      measurable_nonsing_inv.comp (measurable_gram.comp measurable_fst)
    have hnum_m : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        (((p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2.ofLp)) j)) := by
      have hXiq : ∀ (i : Fin n) (q : Fin k),
          Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) => p.1 i q) :=
        fun i q => (measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_fst)
      have hinv_jq : ∀ q : Fin k,
          Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
            (p.1ᵀ * p.1)⁻¹ j q) :=
        fun q => (measurable_pi_apply q).comp ((measurable_pi_apply j).comp hinv_m)
      have hui : ∀ i : Fin n,
          Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) => p.2.ofLp i) :=
        fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd
      have hexp : (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
          (((p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2.ofLp)) j)) =
          fun p => ∑ q : Fin k, (p.1ᵀ * p.1)⁻¹ j q * ∑ i : Fin n, p.1 i q * p.2.ofLp i := by
        ext p; simp only [mulVec, dotProduct, transpose_apply]
      rw [hexp]
      exact Finset.measurable_sum Finset.univ fun q _ =>
        (hinv_jq q).mul (Finset.measurable_sum Finset.univ fun i _ => (hXiq i q).mul (hui i))
    have hssr_m : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        ∑ i : Fin n, (((1 - p.1 * (p.1ᵀ * p.1)⁻¹ * p.1ᵀ) *ᵥ p.2.ofLp) i) ^ 2) := by
      refine Finset.measurable_sum Finset.univ fun i _ => Measurable.pow_const ?_ 2
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun c _ =>
        (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
          (measurable_annih.comp measurable_fst)))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp measurable_snd)
    exact hnum_m.div (((hssr_m.const_mul (ν : ℝ)⁻¹).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply j).comp hinv_m))).sqrt)
  have hcond_T : ∀ M ∈ {M : Matrix (Fin n) (Fin k) ℝ | M.rank = k},
      HasLaw (fun u => tFn (M, u)) (studentT (ν : ℝ)) μ_e := by
    intro M hMrank
    obtain ⟨hpd_M, hdet_M⟩ := (rank_eq_iff_posDef_and_isUnit M).mp hMrank
    have hid_e : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_e μ_e :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hv_j_pos : 0 < (Mᵀ * M)⁻¹ j j := by
      have hne : (Pi.single j (1 : ℝ) : Fin k → ℝ) ≠ 0 :=
        fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 j)
      have hp := hpd_M.inv.dotProduct_mulVec_pos hne
      simpa [dotProduct, mulVec, Pi.single_apply] using hp
    set s_j : ℝ := σ * Real.sqrt ((Mᵀ * M)⁻¹ j j)
    have hs_j_pos : 0 < s_j := mul_pos hσ (Real.sqrt_pos.mpr hv_j_pos)
    obtain ⟨hQM_law, hind_sSq_β⟩ := theorem_5_7 hkn 0 hσ
      (X := fun _ : EuclideanSpace ℝ (Fin n) => M) measurable_const (ae_of_all _ fun _ => hMrank)
      measurable_id (indepFun_const_right _ M) hid_e (Y := fun u => M *ᵥ 0 + u.ofLp) (fun _ => rfl)
    -- Standard normal numerator Z_M
    let Z_M : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ u.ofLp)) j) / s_j
    let Q_M : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (ν : ℝ) * ((ν : ℝ)⁻¹ * ∑ i : Fin n,
        ((u.ofLp i - (M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ u.ofLp))) i) ^ 2)) / σ ^ 2
    have hZM_law : HasLaw Z_M (gaussianReal 0 1) μ_e := by
      set A_M : Matrix (Fin k) (Fin n) ℝ := (Mᵀ * M)⁻¹ * Mᵀ with hAM_def
      let w_row : Matrix (Fin 1) (Fin n) ℝ :=
        Matrix.of fun _ i => A_M j i / s_j
      have hw_unit : w_row * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * w_rowᵀ = 1 := by
        have hinv_T : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_M.inv.isHermitian
        have hAAt : (A_M * A_Mᵀ) j j = (Mᵀ * M)⁻¹ j j := by
          rw [hAM_def, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_T,
            Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M (Mᵀ * M)⁻¹,
            Matrix.mul_nonsing_inv _ hdet_M, Matrix.mul_one]
        ext a b
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        simp only [w_row, of_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        have h1 : (∑ x : Fin n, A_M j x / s_j * σ ^ 2 * (A_M j x / s_j)) =
            (σ ^ 2 / s_j ^ 2) * ∑ x : Fin n, A_M j x * A_M j x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by field_simp [hs_j_pos.ne']
        have h2 : (∑ x : Fin n, A_M j x * A_M j x) = (A_M * A_Mᵀ) j j := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
        have hsj_sq : s_j ^ 2 = σ ^ 2 * (Mᵀ * M)⁻¹ j j := by
          dsimp [s_j]; rw [mul_pow, Real.sq_sqrt hv_j_pos.le]
        rw [h1, h2, hAAt, hsj_sq]
        field_simp [hσ.ne', hv_j_pos.ne']
      have hvec := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 w_row
        (Matrix.PosSemidef.one.smul (sq_nonneg σ)) hid_e
      rw [map_zero, zero_add, hw_unit] at hvec
      have hmp0 := measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosSemidef.one (i := 0)
      have heval : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map
          (EuclideanSpace.proj (𝕜 := ℝ) 0) = gaussianReal 0 1 := by
        simpa [Matrix.one_apply, Real.toNNReal_one] using hmp0.map_eq
      have hZ_comp := HasLaw.comp
        ⟨(EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.aemeasurable, heval⟩ hvec
      refine hZ_comp.congr (ae_of_all _ fun u => ?_)
      dsimp only [id_eq]
      have hproj_eq : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ∘
          fun x => (0 : EuclideanSpace ℝ (Fin 1)) +
            ProbabilityTheory.matrixToEuclideanCLMRect w_row x) u =
          (w_row *ᵥ u.ofLp) 0 := by
        change ((0 : EuclideanSpace ℝ (Fin 1)) +
          ProbabilityTheory.matrixToEuclideanCLMRect w_row u).ofLp 0 = _
        simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      rw [hproj_eq]
      dsimp [Z_M, w_row]
      rw [Matrix.mulVec_mulVec, ← hAM_def]
      simp only [mulVec, dotProduct, of_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hQM_eq : Q_M = fun u => (ν : ℝ) *
        (((n - k : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((M *ᵥ 0 + u.ofLp) i -
          (M *ᵥ (WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ 0 + u.ofLp)))).ofLp) i) ^ 2) / σ ^ 2 := by
      ext u; simp [Q_M, ν]
    have hQ_law' : HasLaw Q_M (chiSquared ν) μ_e := by
      rwa [hQM_eq]
    have hind_ZQ : IndepFun Z_M Q_M μ_e := by
      have hZ_fn : Z_M = (fun v : EuclideanSpace ℝ (Fin k) => v.ofLp j / s_j) ∘
          (fun u : EuclideanSpace ℝ (Fin n) =>
            WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ 0 + u.ofLp)))) := by
        ext u; simp [Z_M]
      have hQ_fn : Q_M = (fun s : ℝ => (ν : ℝ) * s / σ ^ 2) ∘
          (fun u : EuclideanSpace ℝ (Fin n) =>
            ((n - k : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((M *ᵥ 0 + u.ofLp) i -
              (M *ᵥ (WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ 0 + u.ofLp)))).ofLp) i) ^ 2) := by
        ext u; simp [Q_M, ν]
      rw [hZ_fn, hQ_fn]
      exact hind_sSq_β.symm.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) j).measurable).div_const s_j)
        ((measurable_id.const_mul (ν : ℝ)).div_const (σ ^ 2))
    have hT_ratio := Hansen_PSE.Ch05.theorem_5_20_nat hν_pos hind_ZQ hZM_law hQ_law'
    refine hT_ratio.congr (ae_of_all _ fun u => ?_)
    dsimp [Z_M, Q_M, tFn]
    have hres_M : ∀ i : Fin n,
        u.ofLp i - (M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ u.ofLp))) i =
          (((1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ u.ofLp) i) := fun i => by
      have h1 : u.ofLp - M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ u.ofLp)) =
          (1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ u.ofLp := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrFun h1 i
    simp_rw [hres_M]
    set S_val : ℝ := ∑ i : Fin n, (((1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ u.ofLp) i) ^ 2
    have hS_nn : 0 ≤ S_val := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hνS_nn : 0 ≤ (ν : ℝ)⁻¹ * S_val := mul_nonneg (inv_nonneg.mpr hν_real.le) hS_nn
    have hden_eq : s_j * Real.sqrt (((ν : ℝ) * ((ν : ℝ)⁻¹ * S_val) / σ ^ 2) / (ν : ℝ)) =
        Real.sqrt (((ν : ℝ)⁻¹ * S_val) * (Mᵀ * M)⁻¹ j j) := by
      have h1 : ((ν : ℝ) * ((ν : ℝ)⁻¹ * S_val) / σ ^ 2) / (ν : ℝ) =
          ((ν : ℝ)⁻¹ * S_val) / σ ^ 2 := by field_simp [hν_real.ne']
      rw [h1, Real.sqrt_div hνS_nn, Real.sqrt_sq hσ.le]
      dsimp [s_j]
      calc
        σ * Real.sqrt ((Mᵀ * M)⁻¹ j j) * (Real.sqrt ((ν : ℝ)⁻¹ * S_val) / σ)
          = Real.sqrt ((ν : ℝ)⁻¹ * S_val) * Real.sqrt ((Mᵀ * M)⁻¹ j j) := by
              field_simp [hσ.ne']
        _ = Real.sqrt (((ν : ℝ)⁻¹ * S_val) * (Mᵀ * M)⁻¹ j j) :=
              (Real.sqrt_mul hνS_nn ((Mᵀ * M)⁻¹ j j)).symm
    rw [div_div, hden_eq]
  obtain ⟨hlaw_tFn, _⟩ := hasLaw_and_indepFun_of_indepFun_cond hX_meas
    measurableSet_full_rank hX_rank he_meas he_ind he_law htFn_meas
    (g₂ := fun _ => ()) measurable_const hcond_T (fun _ _ => indepFun_const_right _ ())
  refine hlaw_tFn.congr ?_
  filter_upwards [hX_rank] with ω hrk
  obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
  have hβ_eq : β_hat ω = β + ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (e ω).ofLp) := by
    dsimp [β_hat]; rw [hY ω]; exact ols_add_err hdet_X β (e ω).ofLp
  have hnum_eq : β_hat ω j - β j = (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (e ω).ofLp)) j := by
    rw [hβ_eq, Pi.add_apply, add_sub_cancel_left]
  have hres_eq : Y ω - X ω *ᵥ β_hat ω =
      (1 - X ω * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ) *ᵥ (e ω).ofLp := by
    dsimp [β_hat]; rw [hY ω]; exact ols_res_err hdet_X β (e ω).ofLp
  have hsSq_eq : sSq ω = ((ν : ℝ)⁻¹ * ∑ i : Fin n,
      (((1 - X ω * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ) *ᵥ (e ω).ofLp) i) ^ 2) := by
    dsimp [sSq, ν]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· ^ 2) (congrFun hres_eq i)
  change (β_hat ω j - β j) / Real.sqrt (sSq ω * ((X ω)ᵀ * X ω)⁻¹ j j) = tFn (X ω, e ω)
  rw [hnum_eq, hsSq_eq]

/-- ECON Theorem 5.8.
Random-design (conditional on `X`) form: if the design `X` is independent of `e ~ N(0, σ² I_n)`,
`Y = X β + e`, `k < n` and `0 < σ`, then the classical `t`-ratio
`T = (β̂_j - β_j) / √(s² [(Xᵀ X)⁻¹]_{jj})` has a conditional law given `X` whose value at every
full-rank design `x` is `studentT (n - k)`. -/
theorem theorem_5_8_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hkn : k < n) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin k) {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX : Measurable X)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) (hind : IndepFun X e P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    ∃ κ : Kernel (Matrix (Fin n) (Fin k) ℝ) ℝ,
      HasCondDistrib (fun ω =>
        ((((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)) j - β j) /
          Real.sqrt (((((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n,
            (Y ω i - (X ω *ᵥ (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω))) i) ^ 2) *
              ((X ω)ᵀ * X ω)⁻¹ j j)) X κ P ∧
      ∀ x : Matrix (Fin n) (Fin k) ℝ, x.rank = k → κ x = studentT ((n - k : ℕ) : ℝ) := by
  let f : Matrix (Fin n) (Fin k) ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun x u =>
    (((xᵀ * x)⁻¹ *ᵥ (xᵀ *ᵥ (x *ᵥ β + u.ofLp))) j - β j) /
      Real.sqrt (((((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n,
        ((x *ᵥ β + u.ofLp) i - (x *ᵥ ((xᵀ * x)⁻¹ *ᵥ (xᵀ *ᵥ (x *ᵥ β + u.ofLp)))) i) ^ 2) *
          (xᵀ * x)⁻¹ j j)
  have hinv : Measurable (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹) := by
    have hentryB : ∀ (i j : Fin k), Measurable (fun B : Matrix (Fin k) (Fin k) ℝ => B i j) :=
      fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
    have hfn : (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹ r c) =
        fun B => (B.det)⁻¹ * (B.updateRow c (Pi.single r (1 : ℝ))).det := by
      ext B
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply,
        smul_eq_mul]
    rw [hfn]
    have hdet : Continuous (fun B : Matrix (Fin k) (Fin k) ℝ => B.det) := by fun_prop
    have hupd : Measurable (fun B : Matrix (Fin k) (Fin k) ℝ =>
        B.updateRow c (Pi.single r (1 : ℝ))) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = c
      · subst h; simp only [Matrix.updateRow_self]; exact measurable_const
      · simp only [Matrix.updateRow_ne h]; exact hentryB i j
    exact hdet.measurable.inv.mul (hdet.measurable.comp hupd)
  have hmv1 : ∀ {v : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → Fin k → ℝ},
      Measurable v → Measurable (fun z => z.1 *ᵥ v z) := by
    intro v hv
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply j).comp hv)
  have hYm : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      z.1 *ᵥ β + (z.2).ofLp) :=
    (hmv1 (v := fun _ => β) measurable_const).add (by fun_prop)
  have hols := theorem_5_4_measurable_olsMap (n := n) β
  have hG : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      ((z.1)ᵀ * z.1)⁻¹) :=
    hinv.comp ((continuous_id.matrix_transpose.matrix_mul continuous_id).measurable.comp
      measurable_fst)
  have hGjj : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      ((z.1)ᵀ * z.1)⁻¹ j j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply j).comp hG)
  have hnum : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      (((z.1)ᵀ * z.1)⁻¹ *ᵥ ((z.1)ᵀ *ᵥ (z.1 *ᵥ β + (z.2).ofLp))) j - β j) :=
    ((measurable_pi_apply j).comp hols).sub_const _
  have hfit := hmv1 hols
  have hssr : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n,
        ((z.1 *ᵥ β + (z.2).ofLp) i -
          (z.1 *ᵥ (((z.1)ᵀ * z.1)⁻¹ *ᵥ ((z.1)ᵀ *ᵥ (z.1 *ᵥ β + (z.2).ofLp)))) i) ^ 2) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (((measurable_pi_apply i).comp hYm).sub ((measurable_pi_apply i).comp hfit)).pow_const 2)
  have hf : Measurable (Function.uncurry f) := hnum.div ((hssr.mul hGjj).sqrt)
  obtain ⟨hcd, happ⟩ := theorem_5_4_condDistrib_lift hX.aemeasurable he.aemeasurable hind hf
  refine ⟨(Kernel.id ×ₖ Kernel.const _ (P.map e)).map (Function.uncurry f), ?_, ?_⟩
  · have hfun : (fun ω =>
        ((((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)) j - β j) /
          Real.sqrt (((((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n,
            (Y ω i - (X ω *ᵥ (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω))) i) ^ 2) *
              ((X ω)ᵀ * X ω)⁻¹ j j)) = fun ω => f (X ω) (e ω) := by
      funext ω; simp only [f, hY ω]
    rw [hfun]; exact hcd
  · intro x hx
    rw [happ x, he.map_eq]
    exact (theorem_5_8 (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1))
      hkn β hσ j (X := fun _ => x) measurable_const (ae_of_all _ fun _ => hx) measurable_id
      (indepFun_const_right _ _) HasLaw.id (Y := fun u => x *ᵥ β + u.ofLp) (fun _ => rfl)).map_eq

private lemma ae_se_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k < n) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin k)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    ∀ᵐ ω ∂P, 0 < Real.sqrt (sSq ω * ((X ω)ᵀ * X ω)⁻¹ j j) := by
  intro β_hat sSq
  obtain ⟨hQ_law, _⟩ := theorem_5_7 hkn β hσ hX_meas hX_rank he_meas he_ind he_law hY
  have hν_real : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hQ_pos_ae : ∀ᵐ ω ∂P, 0 < ((n - k : ℕ) : ℝ) * sSq ω / σ ^ 2 := by
    rw [ae_iff]
    have hset : {ω | ¬ 0 < ((n - k : ℕ) : ℝ) * sSq ω / σ ^ 2} =
        (fun ω => ((n - k : ℕ) : ℝ) * sSq ω / σ ^ 2) ⁻¹' Iic 0 := by ext ω; simp
    rw [hset, ← Measure.map_apply_of_aemeasurable hQ_law.aemeasurable measurableSet_Iic,
      hQ_law.map_eq]
    exact chiSqReal_Iic_zero hν_real
  filter_upwards [hX_rank, hQ_pos_ae] with ω hrk hQ_pos
  obtain ⟨hpd_X, _⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
  have hv_pos : 0 < ((X ω)ᵀ * X ω)⁻¹ j j := by
    have hne : (Pi.single j (1 : ℝ) : Fin k → ℝ) ≠ 0 :=
      fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 j)
    simpa [dotProduct, mulVec, Pi.single_apply] using hpd_X.inv.dotProduct_mulVec_pos hne
  have hsSq_pos : 0 < sSq ω := by
    have h1 : 0 < ((n - k : ℕ) : ℝ) * sSq ω :=
      (div_pos_iff_of_pos_right (sq_pos_of_pos hσ)).mp hQ_pos
    exact (mul_pos_iff_of_pos_left hν_real).mp h1
  exact Real.sqrt_pos.mpr (mul_pos hsSq_pos hv_pos)

/-- ECON Theorem 5.9.
Exact `1 - α` coverage probability of the symmetric two-sided Student `t` confidence interval
`[β̂_j - c s(β̂_j), β̂_j + c s(β̂_j)]` with `c = F_{t_{n - k}}^{-1}(1 - α / 2)` for `α ∈ (0, 1)`. -/
theorem theorem_5_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k < n) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    let se_j : Ω → ℝ := fun ω => Real.sqrt (sSq ω * ((X ω)ᵀ * X ω)⁻¹ j j)
    let r : ℝ := ((n - k : ℕ) : ℝ)
    let c : ℝ := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (studentT r))) (1 - α / 2)
    P.real {ω | β j ∈ Icc (β_hat ω j - c * se_j ω) (β_hat ω j + c * se_j ω)} = 1 - α := by
  intro β_hat sSq se_j r c
  have : IsProbabilityMeasure (P.map e) := by rw [he_law.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map he_law.aemeasurable
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have : IsProbabilityMeasure (studentT r) := isProbabilityMeasure_studentT hr
  have hT_law := theorem_5_8 hkn β hσ j hX_meas hX_rank he_meas he_ind he_law hY
  have hse_ae := ae_se_pos hkn β hσ j hX_meas hX_rank he_meas he_ind he_law hY
  let T : Ω → ℝ := fun ω => (β_hat ω j - β j) / se_j ω
  have hset_ae : ({ω | β j ∈ Icc (β_hat ω j - c * se_j ω) (β_hat ω j + c * se_j ω)} : Set Ω) =ᵐ[P]
      T ⁻¹' Icc (-c) c := by
    filter_upwards [hse_ae] with ω hse
    simp only [eq_iff_iff, mem_Icc, mem_preimage, T]
    change (β_hat ω j - c * se_j ω ≤ β j ∧ β j ≤ β_hat ω j + c * se_j ω) ↔
      (-c ≤ (β_hat ω j - β j) / se_j ω ∧ (β_hat ω j - β j) / se_j ω ≤ c)
    rw [le_div_iff₀ hse, div_le_iff₀ hse, neg_mul]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmeas_cov : P.real {ω | β j ∈ Icc (β_hat ω j - c * se_j ω) (β_hat ω j + c * se_j ω)} =
      (studentT r).real (Icc (-c) c) := by
    rw [measureReal_congr hset_ae, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hT_law.aemeasurable measurableSet_Icc,
      hT_law.map_eq, ← measureReal_def]
  rw [hmeas_cov]
  have hFc : ProbabilityTheory.cdf (studentT r) c = 1 - α / 2 :=
    cdf_quantile_studentT hr (by linarith) (by linarith)
  have hF0 : ProbabilityTheory.cdf (studentT r) 0 = 1 / 2 := by
    have hs := cdf_studentT_neg hr 0
    rw [neg_zero] at hs; linarith
  have hc_pos : 0 < c := by
    by_contra hle
    have hm := (ProbabilityTheory.monotone_cdf (studentT r)) (not_lt.mp hle)
    linarith
  have hIcc : studentT r (Icc (-c) c) = studentT r (Ioc (-c) c) := by
    have hsub : Icc (-c) c = {-c} ∪ Ioc (-c) c := by
      ext u; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => eq_or_lt_of_le h1 |>.imp Eq.symm (fun h => ⟨h, h2⟩),
        fun h => h.elim (fun he => ⟨he.symm.le, by linarith⟩) fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
    rw [hsub, measure_union (by simp) measurableSet_Ioc, measure_singleton, zero_add]
  have hdisj : studentT r (Iic c) = studentT r (Iic (-c)) + studentT r (Ioc (-c) c) := by
    rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic (by linarith)]
  have hreal_split : (studentT r).real (Iic c) =
      (studentT r).real (Iic (-c)) + (studentT r).real (Ioc (-c) c) := by
    rw [measureReal_def, hdisj, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [measureReal_def, hIcc, ← measureReal_def]
  have h1 : (studentT r).real (Iic c) = ProbabilityTheory.cdf (studentT r) c :=
    (ProbabilityTheory.cdf_eq_real (studentT r) c).symm
  have h2 : (studentT r).real (Iic (-c)) = 1 - ProbabilityTheory.cdf (studentT r) c := by
    rw [← ProbabilityTheory.cdf_eq_real, cdf_studentT_neg hr c]
  linarith

private def p3Coeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 3 / 8
  | 3 => 5 / 16
  | _ => 0

private def p3Poly (t : ℝ) : ℝ :=
  1 + t / 2 + 3 * t ^ 2 / 8 + 5 * t ^ 3 / 16

private lemma p3Poly_eq_sum (t : ℝ) :
    p3Poly t = ∑ i ∈ Finset.range 4, p3Coeff i * t ^ i := by
  simp [Finset.sum_range_succ, p3Poly, p3Coeff]
  ring

private lemma p3Poly_le_inv_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    p3Poly t ≤ 1 / Real.sqrt (1 - t) := by
  have h1mt : 0 < 1 - t := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt
  rw [le_div_iff₀ hsqrt_pos]
  have hp_nn : 0 ≤ p3Poly t := by unfold p3Poly; positivity
  suffices hsq : (p3Poly t * Real.sqrt (1 - t)) ^ 2 ≤ 1 ^ 2 by
    nlinarith [mul_nonneg hp_nn hsqrt_pos.le]
  rw [mul_pow, Real.sq_sqrt h1mt.le, one_pow]
  have hident : 1 - p3Poly t ^ 2 * (1 - t) =
      (35 / 64 : ℝ) * t ^ 4 + (7 / 32 : ℝ) * t ^ 5 +
        (35 / 256 : ℝ) * t ^ 6 + (25 / 256 : ℝ) * t ^ 7 := by
    unfold p3Poly; ring
  have hrem_nn : 0 ≤ 1 - p3Poly t ^ 2 * (1 - t) := by
    rw [hident]; positivity
  linarith

private def t61Antideriv (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 31,
    p3Coeff i * ((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)) *
      (u ^ (2 * (i + j) + 1) / (2 * (i + j) + 1 : ℝ))

private lemma hasDerivAt_t61Antideriv (u : ℝ) :
    HasDerivAt t61Antideriv ((1 - u ^ 2) ^ 30 * p3Poly (u ^ 2)) u := by
  unfold t61Antideriv
  have hsum : HasDerivAt
      (fun v : ℝ => ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 31,
        p3Coeff i * ((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)) *
          (v ^ (2 * (i + j) + 1) / (2 * (i + j) + 1 : ℝ)))
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 31,
        p3Coeff i * ((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)) *
          u ^ (2 * (i + j))) u := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    set m : ℕ := 2 * (i + j)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hd_pow : HasDerivAt (fun v : ℝ => v ^ (m + 1) / ((m : ℝ) + 1)) (u ^ m) u := by
      convert (hasDerivAt_pow (m + 1) u).div_const ((m : ℝ) + 1) using 1
      push_cast; field_simp [hm1]
    have hd := hd_pow.const_mul (p3Coeff i * ((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)))
    simpa [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd
  refine hsum.congr_deriv ?_
  have hbinom : (1 - u ^ 2) ^ 30 =
      ∑ j ∈ Finset.range 31, ((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)) * (u ^ 2) ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, show (-u ^ 2) ^ j = (-1 : ℝ) ^ j * (u ^ 2) ^ j by
      rw [← mul_pow]; congr 1; ring]
    ring
  rw [hbinom, mul_comm, p3Poly_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : (u ^ 2) ^ i * (u ^ 2) ^ j = u ^ (2 * (i + j)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_add]
  calc
    p3Coeff i * ((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)) * u ^ (2 * (i + j))
      = p3Coeff i * (u ^ 2) ^ i * (((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)) * (u ^ 2) ^ j) := by
          rw [← hpow]; ring

private lemma studentT_61_Icc_two_gt :
    (19 / 20 : ℝ) < (studentT 61).real (Icc (-2) 2) := by
  have hr61 : (0 : ℝ) < 61 := by norm_num
  have : IsProbabilityMeasure (studentT 61) := isProbabilityMeasure_studentT hr61
  have hmeas_eq : (studentT 61).real (Icc (-2) 2) = ∫ x in Icc (-2 : ℝ) 2, studentTPDFReal 61 x := by
    rw [measureReal_def, studentT, withDensity_apply _ measurableSet_Icc]
    simp only [studentTPDF]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_studentTPDFReal hr61).integrableOn
        (ae_of_all _ (studentTPDFReal_nonneg hr61)),
      ENNReal.toReal_ofReal (integral_nonneg (studentTPDFReal_nonneg hr61))]
  have hIcc_eq_Ioc : (∫ x in Icc (-2 : ℝ) 2, studentTPDFReal 61 x) =
      ∫ x in (-2 : ℝ)..2, studentTPDFReal 61 x := by
    rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have heven : (∫ x in (-2 : ℝ)..2, studentTPDFReal 61 x) =
      2 * ∫ x in (0 : ℝ)..2, studentTPDFReal 61 x := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((integrable_studentTPDFReal hr61).intervalIntegrable (a := -2) (b := 0))
      ((integrable_studentTPDFReal hr61).intervalIntegrable (a := 0) (b := 2))).symm
    have hneg := intervalIntegral.integral_comp_neg (f := studentTPDFReal 61) (a := 0) (b := 2)
    simp only [studentTPDFReal_neg, neg_zero] at hneg
    linarith
  rw [hmeas_eq, hIcc_eq_Ioc, heven]
  let uMap : ℝ → ℝ := fun x => x / Real.sqrt (61 + x ^ 2)
  have hu_deriv : ∀ x : ℝ,
      HasDerivAt uMap (61 / ((61 + x ^ 2) * Real.sqrt (61 + x ^ 2))) x := by
    intro x
    have hpos : 0 < 61 + x ^ 2 := by positivity
    have hsq : HasDerivAt (fun y : ℝ => 61 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 61
    have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (61 + y ^ 2))
        (2 * x / (2 * Real.sqrt (61 + x ^ 2))) x := hsq.sqrt hpos.ne'
    have hquot := (hasDerivAt_id' x).div hsqrt (Real.sqrt_pos.mpr hpos).ne'
    refine hquot.congr_deriv ?_
    have hsne : Real.sqrt (61 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq_eq : Real.sqrt (61 + x ^ 2) ^ 2 = 61 + x ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hsne]
    nlinarith [hsq_eq]
  set C61 : ℝ := (2 ^ 31 * (Nat.factorial 30) : ℝ) / ((59)‼ : ℝ) with hC61_def
  have hC61_pos : 0 < C61 := by rw [hC61_def]; positivity
  have hpref : 2 * (Real.Gamma ((61 + 1) / 2) / (Real.sqrt (61 * Real.pi) * Real.Gamma (61 / 2))) =
      (C61 / Real.pi) / Real.sqrt 61 := by
    have h31 : ((61 : ℝ) + 1) / 2 = (30 : ℕ) + 1 := by norm_num
    have h30h : (61 : ℝ) / 2 = (30 : ℕ) + 1 / 2 := by norm_num
    have hg30 := Real.Gamma_nat_add_half 30
    have h59 : (2 * 30 - 1 : ℕ) = 59 := by norm_num
    rw [h59] at hg30
    rw [h31, Real.Gamma_nat_eq_factorial 30, h30h, hg30,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 61) Real.pi, hC61_def]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs61 : Real.sqrt 61 ≠ 0 := (Real.sqrt_pos.mpr hr61).ne'
    have hdf : ((59)‼ : ℝ) ≠ 0 := by positivity
    field_simp [hspi, hpi, hs61, hdf]
    rw [Real.sq_sqrt Real.pi_pos.le]
  let g_low : ℝ → ℝ := fun x =>
    (1 - (uMap x) ^ 2) ^ 30 * p3Poly ((uMap x) ^ 2) * (61 / ((61 + x ^ 2) * Real.sqrt (61 + x ^ 2)))
  have hg_deriv : ∀ x ∈ uIcc (0 : ℝ) 2, HasDerivAt (t61Antideriv ∘ uMap) (g_low x) x :=
    fun x _ => (hasDerivAt_t61Antideriv (uMap x)).comp x (hu_deriv x)
  have huc : Continuous uMap :=
    continuous_id.div (Continuous.sqrt (by fun_prop)) fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hp3_cont : Continuous p3Poly := by unfold p3Poly; fun_prop
  have hg_cont : Continuous g_low := by
    dsimp only [g_low]
    refine (((continuous_const.sub (huc.pow 2)).pow 30).mul (hp3_cont.comp (huc.pow 2))).mul ?_
    refine continuous_const.div ((by fun_prop : Continuous fun x : ℝ => 61 + x ^ 2).mul
      (Continuous.sqrt (by fun_prop))) fun x => ?_
    exact mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hftc : ∫ x in (0 : ℝ)..2, g_low x = t61Antideriv (2 / Real.sqrt 65) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg_cont.intervalIntegrable 0 2)]
    have hu0 : uMap 0 = 0 := by simp [uMap]
    have hu2 : uMap 2 = 2 / Real.sqrt 65 := by norm_num [uMap]
    have ht0 : t61Antideriv 0 = 0 := by simp [t61Antideriv]
    simp [Function.comp_apply, hu0, hu2, ht0]
  have hCpi_pos : 0 < C61 / Real.pi := div_pos hC61_pos Real.pi_pos
  have hpt_le : ∀ x ∈ Icc (0 : ℝ) 2, (C61 / Real.pi) * g_low x ≤ 2 * studentTPDFReal 61 x := by
    intro x _
    have hpos : 0 < 61 + x ^ 2 := by positivity
    have hu2_eq : 1 - (uMap x) ^ 2 = 61 / (61 + x ^ 2) := by
      dsimp only [uMap]
      rw [div_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
      ring
    have ht0 : 0 ≤ (uMap x) ^ 2 := sq_nonneg _
    have ht1 : (uMap x) ^ 2 < 1 := by
      have : 0 < 1 - (uMap x) ^ 2 := by rw [hu2_eq]; positivity
      linarith
    have hp_le := p3Poly_le_inv_sqrt ht0 ht1
    have h1 : g_low x ≤
        (1 - (uMap x) ^ 2) ^ 30 * (1 / Real.sqrt (1 - (uMap x) ^ 2)) *
          (61 / ((61 + x ^ 2) * Real.sqrt (61 + x ^ 2))) := by
      dsimp only [g_low]
      have hf1 : 0 ≤ (1 - (uMap x) ^ 2) ^ 30 := by rw [hu2_eq]; positivity
      have hf3 : 0 ≤ 61 / ((61 + x ^ 2) * Real.sqrt (61 + x ^ 2)) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le hf1) hf3
    have h2 : (1 - (uMap x) ^ 2) ^ 30 * (1 / Real.sqrt (1 - (uMap x) ^ 2)) *
        (61 / ((61 + x ^ 2) * Real.sqrt (61 + x ^ 2))) =
        (1 / Real.sqrt 61) * (1 + x ^ 2 / 61) ^ (-((61 : ℝ) + 1) / 2) := by
      rw [hu2_eq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 61)]
      have hexp : (-((61 : ℝ) + 1) / 2) = (-31 : ℤ) := by norm_num
      have hbase : 1 + x ^ 2 / 61 = (61 + x ^ 2) / 61 := by ring
      rw [hexp, Real.rpow_intCast, hbase, _root_.zpow_neg]
      have hs61 : Real.sqrt 61 ≠ 0 := (Real.sqrt_pos.mpr hr61).ne'
      have hspos : Real.sqrt (61 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hs61, hspos, hpos.ne']
    have hpdf : 2 * studentTPDFReal 61 x =
        (C61 / Real.pi) * ((1 / Real.sqrt 61) * (1 + x ^ 2 / 61) ^ (-((61 : ℝ) + 1) / 2)) := by
      unfold studentTPDFReal
      calc
        2 * (Real.Gamma (((61 : ℝ) + 1) / 2) / (Real.sqrt ((61 : ℝ) * Real.pi) * Real.Gamma ((61 : ℝ) / 2)) *
            (1 + x ^ 2 / (61 : ℝ)) ^ (-((61 : ℝ) + 1) / 2))
          = (2 * (Real.Gamma (((61 : ℝ) + 1) / 2) / (Real.sqrt ((61 : ℝ) * Real.pi) * Real.Gamma ((61 : ℝ) / 2)))) *
              (1 + x ^ 2 / (61 : ℝ)) ^ (-((61 : ℝ) + 1) / 2) := by ring
        _ = ((C61 / Real.pi) / Real.sqrt 61) * (1 + x ^ 2 / (61 : ℝ)) ^ (-((61 : ℝ) + 1) / 2) := by rw [hpref]
        _ = (C61 / Real.pi) * ((1 / Real.sqrt 61) * (1 + x ^ 2 / (61 : ℝ)) ^ (-((61 : ℝ) + 1) / 2)) := by ring
    rw [hpdf]
    exact mul_le_mul_of_nonneg_left (h1.trans_eq h2) hCpi_pos.le
  have hint_le : (C61 / Real.pi) * t61Antideriv (2 / Real.sqrt 65) ≤
      2 * ∫ x in (0 : ℝ)..2, studentTPDFReal 61 x := by
    rw [← hftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((hg_cont.const_mul (C61 / Real.pi)).intervalIntegrable 0 2)
      (((integrable_studentTPDFReal hr61).const_mul 2).intervalIntegrable) hpt_le
  set Q_rat : ℝ := C61 * ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 31,
    p3Coeff i * ((-1 : ℝ) ^ j * (Nat.choose 30 j : ℝ)) *
      (2 * (4 / 65 : ℝ) ^ (i + j) / (2 * (i + j) + 1 : ℝ)) with hQ_def
  have hval_eq : (C61 / Real.pi) * t61Antideriv (2 / Real.sqrt 65) =
      Q_rat / (Real.pi * Real.sqrt 65) := by
    have h1 : C61 * t61Antideriv (2 / Real.sqrt 65) = Q_rat / Real.sqrt 65 := by
      rw [hQ_def, t61Antideriv, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow65 : (2 / Real.sqrt 65) ^ (2 * (i + j) + 1) =
          2 * (4 / 65 : ℝ) ^ (i + j) / Real.sqrt 65 := by
        rw [pow_succ, pow_mul, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65)]
        norm_num
        ring
      rw [hpow65]
      ring
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs65 : Real.sqrt 65 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc
      (C61 / Real.pi) * t61Antideriv (2 / Real.sqrt 65)
        = (C61 * t61Antideriv (2 / Real.sqrt 65)) / Real.pi := by ring
      _ = (Q_rat / Real.sqrt 65) / Real.pi := by rw [h1]
      _ = Q_rat / (Real.pi * Real.sqrt 65) := by field_simp [hpi, hs65]
  rw [hval_eq] at hint_le
  suffices hgt : (19 / 20 : ℝ) < Q_rat / (Real.pi * Real.sqrt 65) from hgt.trans_le hint_le
  have hs65 : 0 < Real.sqrt 65 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < Real.pi * Real.sqrt 65 := mul_pos Real.pi_pos hs65
  rw [lt_div_iff₀ hden_pos]
  have hpi_lt : (19 / 20 : ℝ) * (Real.pi * Real.sqrt 65) < (19 / 20 : ℝ) * (3.1416 * Real.sqrt 65) := by
    have hlt := Real.pi_lt_d4
    nlinarith [hs65]
  refine hpi_lt.trans ?_
  have hQ_sq : ((19 / 20 : ℝ) * (3.1416 * Real.sqrt 65)) ^ 2 < Q_rat ^ 2 ∧ 0 < Q_rat := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65), hQ_def, hC61_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p3Coeff]
    norm_num [Nat.doubleFactorial, Nat.factorial, Nat.choose]
  exact lt_of_pow_lt_pow_left₀ 2 hQ_sq.2.le hQ_sq.1

-- Step 2: Monotonicity of r ↦ (studentT r).real (Icc (-c) c) for r ≥ 1, c > 0 via Jensen!

private def tTailFunc (c u : ℝ) : ℝ :=
  2 * Hansen_PSE.Ch05.stdNormalCDF (c * Real.sqrt u) - 1

private lemma tTailFunc_bounds {c u : ℝ} (hc : 0 ≤ c) (_hu : 0 ≤ u) :
    0 ≤ tTailFunc c u ∧ tTailFunc c u ≤ 1 := by
  have hsym := (Hansen_PSE.Ch05.result_5_2_standard_normal_symmetry 0).2
  simp only [neg_zero] at hsym
  have h0 : Hansen_PSE.Ch05.stdNormalCDF 0 = 1 / 2 := by
    unfold Hansen_PSE.Ch05.stdNormalCDF; linarith
  have hmono : Monotone Hansen_PSE.Ch05.stdNormalCDF :=
    ProbabilityTheory.monotone_cdf (gaussianReal 0 1)
  have hge : 1 / 2 ≤ Hansen_PSE.Ch05.stdNormalCDF (c * Real.sqrt u) := by
    rw [← h0]; exact hmono (mul_nonneg hc (Real.sqrt_nonneg u))
  have hlt := Hansen_PSE.Ch05.stdNormalCDF_lt_one (c * Real.sqrt u)
  unfold tTailFunc
  exact ⟨by linarith, by linarith⟩

private lemma concaveOn_tTailFunc {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ (Ici 0) (tTailFunc c) := by
  have hcont_all : Continuous (tTailFunc c) := by
    unfold tTailFunc
    have hdiff : Differentiable ℝ Hansen_PSE.Ch05.stdNormalCDF :=
      fun x => (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF x).differentiableAt
    exact ((continuous_const.mul (hdiff.continuous.comp
      (continuous_const.mul Real.continuous_sqrt))).sub continuous_const)
  let f' : ℝ → ℝ := fun u => c * Hansen_PSE.Ch05.stdNormalPDF (c * Real.sqrt u) / Real.sqrt u
  have hf_deriv : ∀ u ∈ interior (Ici (0 : ℝ)), HasDerivAt (tTailFunc c) (f' u) u := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hsq : HasDerivAt (fun v : ℝ => c * Real.sqrt v) (c * (1 / (2 * Real.sqrt u))) u :=
      (Real.hasDerivAt_sqrt hu.ne').const_mul c
    have hcdf := (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF (c * Real.sqrt u)).comp u hsq
    have hd := (hcdf.const_mul 2).sub_const 1
    refine hd.congr_deriv ?_
    dsimp only [f']
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    field_simp [hsu]
  have hdiff_int : DifferentiableOn ℝ (tTailFunc c) (interior (Ici (0 : ℝ))) :=
    fun u hu => (hf_deriv u hu).differentiableAt.differentiableWithinAt
  have hderiv_anti : AntitoneOn (deriv (tTailFunc c)) (interior (Ici (0 : ℝ))) := by
    intro u hu v hv huv
    rw [(hf_deriv u hu).deriv, (hf_deriv v hv).deriv]
    rw [interior_Ici, mem_Ioi] at hu hv
    dsimp only [f', Hansen_PSE.Ch05.stdNormalPDF, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsu : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
    have hsq_le : (c * Real.sqrt u) ^ 2 ≤ (c * Real.sqrt v) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsu hc.le) 2
    have hexp_le : Real.exp (-(c * Real.sqrt v) ^ 2 / 2) ≤ Real.exp (-(c * Real.sqrt u) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpdf_le : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c * Real.sqrt v) ^ 2 / 2) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c * Real.sqrt u) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hinv_le : (Real.sqrt v)⁻¹ ≤ (Real.sqrt u)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hu) hsu
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpdf_le hc.le) hinv_le
      (by positivity) (by positivity)
  exact hderiv_anti.concaveOn_of_deriv (convex_Ici 0) hcont_all.continuousOn hdiff_int

private lemma studentT_Icc_eq_integral_tTailFunc {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    (studentT (r : ℝ)).real (Icc (-c) c) =
      ∫ q, tTailFunc c (q / (r : ℝ)) ∂(chiSquared r) := by
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have : NeZero r := ⟨hr.ne'⟩
  let P_prod := (chiSquared r).prod (gaussianReal 0 1)
  have hind : IndepFun Prod.snd Prod.fst P_prod :=
    (indepFun_prod measurable_id measurable_id).symm
  have hQ : HasLaw Prod.fst (chiSquared r) P_prod :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hZ : HasLaw Prod.snd (gaussianReal 0 1) P_prod :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hT := Hansen_PSE.Ch05.theorem_5_20_nat hr hind hZ hQ
  let g : ℝ × ℝ → ℝ := fun p => p.2 / Real.sqrt (p.1 / (r : ℝ))
  have hg_meas : Measurable g := measurable_snd.div ((measurable_fst.div_const (r : ℝ)).sqrt)
  have hlhs : (studentT (r : ℝ)).real (Icc (-c) c) = P_prod.real (g ⁻¹' Icc (-c) c) := by
    rw [← hT.map_eq, map_measureReal_apply hg_meas measurableSet_Icc]
  rw [hlhs, measureReal_def, Measure.prod_apply (hg_meas measurableSet_Icc)]
  have hq_pos_ae : ∀ᵐ q ∂(chiSquared r), 0 < q := by
    rw [ae_iff]
    have : {q : ℝ | ¬ 0 < q} = Iic 0 := by ext q; simp
    rw [this]
    exact chiSqReal_Iic_zero hr_real
  have hslice_ae : (fun q : ℝ => (gaussianReal 0 1) (Prod.mk q ⁻¹' (g ⁻¹' Icc (-c) c)))
      =ᵐ[chiSquared r] fun q => ENNReal.ofReal (tTailFunc c (q / (r : ℝ))) := by
    filter_upwards [hq_pos_ae] with q hq
    set s : ℝ := c * Real.sqrt (q / (r : ℝ))
    have hsqrt_pos : 0 < Real.sqrt (q / (r : ℝ)) := Real.sqrt_pos.mpr (div_pos hq hr_real)
    have hpre : Prod.mk q ⁻¹' (g ⁻¹' Icc (-c) c) = Icc (-s) s := by
      ext z
      simp only [mem_preimage, g, mem_Icc, s]
      rw [le_div_iff₀ hsqrt_pos, div_le_iff₀ hsqrt_pos, neg_mul]
    rw [hpre]
    have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal hv1
    have hs_pos : 0 < s := mul_pos hc hsqrt_pos
    have hIcc : gaussianReal 0 1 (Icc (-s) s) = gaussianReal 0 1 (Ioc (-s) s) := by
      have hsub : Icc (-s) s = {-s} ∪ Ioc (-s) s := by
        ext z; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ => eq_or_lt_of_le h1 |>.imp Eq.symm (fun h => ⟨h, h2⟩),
          fun h => h.elim (fun he => ⟨he.symm.le, by linarith⟩) fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
      rw [hsub, measure_union (by simp) measurableSet_Ioc, measure_singleton, zero_add]
    have hdisj : gaussianReal 0 1 (Iic s) = gaussianReal 0 1 (Iic (-s)) + gaussianReal 0 1 (Ioc (-s) s) := by
      rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic (by linarith)]
    have hreal : (gaussianReal 0 1).real (Ioc (-s) s) = tTailFunc c (q / (r : ℝ)) := by
      have h1 : (gaussianReal 0 1).real (Iic s) =
          (gaussianReal 0 1).real (Iic (-s)) + (gaussianReal 0 1).real (Ioc (-s) s) := by
        rw [measureReal_def, hdisj, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        rfl
      have hcdf_pos : (gaussianReal 0 1).real (Iic s) = Hansen_PSE.Ch05.stdNormalCDF s := by
        rw [Hansen_PSE.Ch05.stdNormalCDF, cdf_eq_real]
      have hcdf_neg : (gaussianReal 0 1).real (Iic (-s)) = 1 - Hansen_PSE.Ch05.stdNormalCDF s := by
        rw [← cdf_eq_real, (Hansen_PSE.Ch05.result_5_2_standard_normal_symmetry (-s)).2, neg_neg]
        rfl
      unfold tTailFunc
      linarith
    rw [hIcc, ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) (Ioc (-s) s))]
    exact congrArg ENNReal.ofReal hreal
  have ht_meas : Measurable (fun q : ℝ => tTailFunc c (q / (r : ℝ))) := by
    unfold tTailFunc Hansen_PSE.Ch05.stdNormalCDF
    exact ((measurable_const.mul ((ProbabilityTheory.monotone_cdf _).measurable.comp
      (measurable_const.mul (measurable_id.div_const (r : ℝ)).sqrt))).sub measurable_const)
  have ht_int : Integrable (fun q : ℝ => tTailFunc c (q / (r : ℝ))) (chiSquared r) := by
    refine Integrable.of_bound ht_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hq_pos_ae] with q hq
    have hb := tTailFunc_bounds hc.le (div_pos hq hr_real).le
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have ht_nn : ∀ᵐ q ∂(chiSquared r), 0 ≤ tTailFunc c (q / (r : ℝ)) := by
    filter_upwards [hq_pos_ae] with q hq
    exact (tTailFunc_bounds hc.le (div_pos hq hr_real).le).1
  rw [lintegral_congr_ae hslice_ae, ← ofReal_integral_eq_lintegral_ofReal ht_int ht_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae ht_nn)]

private lemma studentT_Icc_mono {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) {c : ℝ} (hc : 0 < c) :
    (studentT (r₁ : ℝ)).real (Icc (-c) c) ≤ (studentT (r₂ : ℝ)).real (Icc (-c) c) := by
  refine Nat.le_induction le_rfl (fun r hr ih => ih.trans ?_) r₂ hle
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hr₁.trans hr)
  have hr1_pos : 0 < r + 1 := Nat.succ_pos r
  rw [studentT_Icc_eq_integral_tTailFunc hr_pos hc,
    studentT_Icc_eq_integral_tTailFunc hr1_pos hc]
  let P := Measure.pi (fun _ : Fin (r + 1) => gaussianReal 0 1)
  let Z : Fin (r + 1) → (Fin (r + 1) → ℝ) → ℝ := fun i ω => ω i
  have hZ_indep : iIndepFun Z P := iIndepFun_pi fun _ => measurable_id.aemeasurable
  have hZ_law : ∀ i : Fin (r + 1), HasLaw (Z i) (gaussianReal 0 1) P :=
    fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  let S_full : (Fin (r + 1) → ℝ) → ℝ := fun ω => ∑ i : Fin (r + 1), (ω i) ^ 2
  have hS_full_meas : Measurable S_full :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2
  have hS_full_law : HasLaw S_full (chiSquared (r + 1)) P :=
    Hansen_PSE.Ch05.theorem_5_18 hr1_pos hZ_indep hZ_law
  let S_sub : Fin (r + 1) → (Fin (r + 1) → ℝ) → ℝ :=
    fun m ω => ∑ k : Fin r, (ω (m.succAbove k)) ^ 2
  have hS_sub_meas : ∀ m : Fin (r + 1), Measurable (S_sub m) :=
    fun m => Finset.measurable_sum Finset.univ fun k _ =>
      (measurable_pi_apply (m.succAbove k)).pow_const 2
  have hS_sub_law : ∀ m : Fin (r + 1), HasLaw (S_sub m) (chiSquared r) P := by
    intro m
    have hind_m : iIndepFun (fun k : Fin r => Z (m.succAbove k)) P :=
      hZ_indep.precomp m.succAbove_right_injective
    exact Hansen_PSE.Ch05.theorem_5_18 hr_pos hind_m (fun k => hZ_law (m.succAbove k))
  have ht_meas : Measurable (tTailFunc c) := by
    unfold tTailFunc Hansen_PSE.Ch05.stdNormalCDF
    exact ((measurable_const.mul ((ProbabilityTheory.monotone_cdf _).measurable.comp
      (measurable_const.mul measurable_id.sqrt))).sub measurable_const)
  have hpull_full : ∫ q, tTailFunc c (q / ((r + 1 : ℕ) : ℝ)) ∂(chiSquared (r + 1)) =
      ∫ ω, tTailFunc c (S_full ω / ((r + 1 : ℕ) : ℝ)) ∂P := by
    rw [← hS_full_law.map_eq]
    exact integral_map hS_full_law.aemeasurable
      (f := fun q => tTailFunc c (q / ((r + 1 : ℕ) : ℝ)))
      (ht_meas.comp (measurable_id.div_const _)).aestronglyMeasurable
  have hpull_sub : ∀ m : Fin (r + 1),
      ∫ q, tTailFunc c (q / (r : ℝ)) ∂(chiSquared r) =
        ∫ ω, tTailFunc c (S_sub m ω / (r : ℝ)) ∂P := by
    intro m
    rw [← (hS_sub_law m).map_eq]
    exact integral_map (hS_sub_law m).aemeasurable
      (f := fun q => tTailFunc c (q / (r : ℝ)))
      (ht_meas.comp (measurable_id.div_const _)).aestronglyMeasurable
  have hr1_ne : (((r + 1 : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr hr1_pos).ne'
  have havg_pt : ∀ ω : Fin (r + 1) → ℝ,
      S_full ω / ((r + 1 : ℕ) : ℝ) =
        ∑ m : Fin (r + 1), (((r + 1 : ℕ) : ℝ)⁻¹) • (S_sub m ω / (r : ℝ)) := by
    intro ω
    have hsum_sub : ∑ m : Fin (r + 1), S_sub m ω = (r : ℝ) * S_full ω := by
      have hm_eq : ∀ m : Fin (r + 1), S_sub m ω = ∑ i ∈ Finset.univ.erase m, (ω i) ^ 2 := by
        intro m
        have hsucc := Fin.sum_univ_succAbove (fun i : Fin (r + 1) => (ω i) ^ 2) m
        have herase := Finset.add_sum_erase Finset.univ (fun i : Fin (r + 1) => (ω i) ^ 2)
          (Finset.mem_univ m)
        dsimp only [S_sub]
        linarith
      simp_rw [hm_eq]
      have htot : ∑ m : Fin (r + 1), ((ω m) ^ 2 + ∑ i ∈ Finset.univ.erase m, (ω i) ^ 2) =
          ((r + 1 : ℕ) : ℝ) * S_full ω := by
        have hall : ∀ m : Fin (r + 1),
            (ω m) ^ 2 + ∑ i ∈ Finset.univ.erase m, (ω i) ^ 2 = S_full ω :=
          fun m => Finset.add_sum_erase Finset.univ (fun i => (ω i) ^ 2) (Finset.mem_univ m)
        simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_add_distrib] at htot
      change S_full ω + ∑ m : Fin (r + 1), ∑ i ∈ Finset.univ.erase m, (ω i) ^ 2 = _ at htot
      push_cast at htot
      linarith
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, hsum_sub]
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
    field_simp [hr_ne, hr1_ne]
  have hconc := concaveOn_tTailFunc hc
  have hjensen_pt : ∀ ω : Fin (r + 1) → ℝ,
      ∑ m : Fin (r + 1), (((r + 1 : ℕ) : ℝ)⁻¹) * tTailFunc c (S_sub m ω / (r : ℝ)) ≤
        tTailFunc c (S_full ω / ((r + 1 : ℕ) : ℝ)) := by
    intro ω
    rw [havg_pt ω]
    refine hconc.le_map_sum (t := Finset.univ)
      (w := fun _ => (((r + 1 : ℕ) : ℝ)⁻¹))
      (p := fun m => S_sub m ω / (r : ℝ))
      (fun _ _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hr1_ne)
      (fun m _ => by
        rw [mem_Ici]
        exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg r))
  have hint_sub : ∀ m : Fin (r + 1),
      Integrable (fun ω => (((r + 1 : ℕ) : ℝ)⁻¹) * tTailFunc c (S_sub m ω / (r : ℝ))) P := by
    intro m
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound
      ((ht_meas.comp ((hS_sub_meas m).div_const _)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ S_sub m ω / (r : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg (ω (m.succAbove k))) (Nat.cast_nonneg r)
    have hb := tTailFunc_bounds hc.le hnn
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hint_full : Integrable (fun ω => tTailFunc c (S_full ω / ((r + 1 : ℕ) : ℝ))) P := by
    refine Integrable.of_bound
      ((ht_meas.comp (hS_full_meas.div_const _)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ S_full ω / ((r + 1 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (ω i)) (Nat.cast_nonneg (r + 1))
    have hb := tTailFunc_bounds hc.le hnn
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hint_ineq := integral_mono (integrable_finsetSum Finset.univ fun m _ => hint_sub m)
    hint_full hjensen_pt
  rw [integral_finsetSum Finset.univ fun m _ => hint_sub m] at hint_ineq
  have hlhs_eq : ∑ m : Fin (r + 1),
      ∫ ω, (((r + 1 : ℕ) : ℝ)⁻¹) * tTailFunc c (S_sub m ω / (r : ℝ)) ∂P =
      ∫ q, tTailFunc c (q / (r : ℝ)) ∂(chiSquared r) := by
    simp_rw [integral_const_mul, ← hpull_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ hr1_ne, one_mul]
  rw [hlhs_eq, ← hpull_full] at hint_ineq
  exact hint_ineq


private theorem studentT_Icc_two_ge_95 {r : ℕ} (hr : 61 ≤ r) :
    (19 / 20 : ℝ) ≤ (studentT (r : ℝ)).real (Icc (-2) 2) :=
  studentT_61_Icc_two_gt.le.trans (studentT_Icc_mono (by norm_num : 1 ≤ 61) hr two_pos)

/-- ECON Theorem 5.10.
In the normal regression model with `61 ≤ n - k` (`0 < σ`, `e ⟂ X`, `X.rank = k` a.s.), the
two-standard-error confidence interval `[β̂_j - 2 s(β̂_j), β̂_j + 2 s(β̂_j)]` has exact coverage
probability `(studentT (n - k)).real (Icc (-2) 2) ≥ 19 / 20` (`0.95`). -/
theorem theorem_5_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (h61 : 61 ≤ n - k) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin k)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    let se_j : Ω → ℝ := fun ω => Real.sqrt (sSq ω * ((X ω)ᵀ * X ω)⁻¹ j j)
    P.real {ω | β j ∈ Icc (β_hat ω j - 2 * se_j ω) (β_hat ω j + 2 * se_j ω)} =
        (studentT ((n - k : ℕ) : ℝ)).real (Icc (-2) 2) ∧
      (19 / 20 : ℝ) ≤
        P.real {ω | β j ∈ Icc (β_hat ω j - 2 * se_j ω) (β_hat ω j + 2 * se_j ω)} := by
  intro β_hat sSq se_j
  have hkn : k < n := by omega
  have hT_law := theorem_5_8 hkn β hσ j hX_meas hX_rank he_meas he_ind he_law hY
  have hse_ae := ae_se_pos hkn β hσ j hX_meas hX_rank he_meas he_ind he_law hY
  let T : Ω → ℝ := fun ω => (β_hat ω j - β j) / se_j ω
  have hset_ae : ({ω | β j ∈ Icc (β_hat ω j - 2 * se_j ω) (β_hat ω j + 2 * se_j ω)} : Set Ω) =ᵐ[P]
      T ⁻¹' Icc (-2) 2 := by
    filter_upwards [hse_ae] with ω hse
    simp only [eq_iff_iff, mem_Icc, mem_preimage, T]
    change (β_hat ω j - 2 * se_j ω ≤ β j ∧ β j ≤ β_hat ω j + 2 * se_j ω) ↔
      ((-2 : ℝ) ≤ (β_hat ω j - β j) / se_j ω ∧ (β_hat ω j - β j) / se_j ω ≤ 2)
    rw [le_div_iff₀ hse, div_le_iff₀ hse, neg_mul]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmeas_cov : P.real {ω | β j ∈ Icc (β_hat ω j - 2 * se_j ω) (β_hat ω j + 2 * se_j ω)} =
      (studentT ((n - k : ℕ) : ℝ)).real (Icc (-2) 2) := by
    rw [measureReal_congr hset_ae, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hT_law.aemeasurable measurableSet_Icc,
      hT_law.map_eq, ← measureReal_def]
  exact ⟨hmeas_cov, hmeas_cov ▸ studentT_Icc_two_ge_95 h61⟩

private lemma cdf_quantile_chiSqReal {r : ℝ} (hr : 0 < r) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.cdf (chiSqReal r)
        (StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf (chiSqReal r))) p) = p ∧
      0 < StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf (chiSqReal r))) p := by
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf (chiSqReal r))
  set q : ℝ := StatLean.HypothesisTesting.quantile F p
  have hmono : Monotone F := ProbabilityTheory.monotone_cdf (chiSqReal r)
  have hrc : ∀ y : ℝ, ContinuousWithinAt F (Ici y) y :=
    fun y => (ProbabilityTheory.cdf (chiSqReal r)).right_continuous y
  have hne : {y : ℝ | p ≤ F y}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((ProbabilityTheory.tendsto_cdf_atTop (chiSqReal r)).eventually_const_lt hp1)
    exact ⟨M, (hM M le_rfl).le⟩
  have hbdd : BddBelow {y : ℝ | p ≤ F y} := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp
      ((ProbabilityTheory.tendsto_cdf_atBot (chiSqReal r)).eventually_lt_const hp0)
    refine ⟨M, fun y hy => ?_⟩
    by_contra hlt
    exact not_lt_of_ge hy (hM y (not_le.mp hlt).le)
  have hgalois : ∀ x : ℝ, q ≤ x ↔ p ≤ F x :=
    fun x => StatLean.HypothesisTesting.quantile_le_iff hmono hrc hne hbdd
  have hge : p ≤ F q := (hgalois q).mp le_rfl
  have hlt_left : ∀ y : ℝ, y < q → F y < p := by
    intro y hy; by_contra h
    exact not_le_of_gt hy ((hgalois y).mpr (not_lt.mp h))
  have htend : Tendsto F (𝓝[<] q) (𝓝 (F q)) :=
    (continuous_cdf_chiSqReal hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : F q ≤ p := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hlt_left y hy).le
  have hFq : F q = p := le_antisymm hle hge
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, chiSqReal_Iic_zero hr, ENNReal.toReal_zero]
  have hq_pos : 0 < q := by
    by_contra hle0
    have hm := hmono (not_lt.mp hle0)
    linarith
  exact ⟨hFq, hq_pos⟩

/-- ECON Theorem 5.11.
Exact `1 - α` coverage probability of the equal-tail chi-square confidence interval
`[(n - k) s² / c₂, (n - k) s² / c₁]` for `σ²`, where `c₁ = F_{χ²_{n - k}}^{-1}(α / 2)` and
`c₂ = F_{χ²_{n - k}}^{-1}(1 - α / 2)` (`α ∈ (0, 1)`, `k < n`, `0 < σ`). -/
theorem theorem_5_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k < n) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    let c₁ : ℝ := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (chiSquared (n - k)))) (α / 2)
    let c₂ : ℝ := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (chiSquared (n - k)))) (1 - α / 2)
    P.real {ω | σ ^ 2 ∈ Icc (((n - k : ℕ) : ℝ) * sSq ω / c₂) (((n - k : ℕ) : ℝ) * sSq ω / c₁)} =
      1 - α := by
  intro β_hat sSq c₁ c₂
  set ν : ℕ := n - k
  have hν_pos : 0 < ν := Nat.sub_pos_of_lt hkn
  have hν_real : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
  have : NeZero ν := ⟨hν_pos.ne'⟩
  have : IsProbabilityMeasure (chiSquared ν) := isProbabilityMeasure_chiSquared ν
  obtain ⟨hQ_law, _⟩ := theorem_5_7 hkn β hσ hX_meas hX_rank he_meas he_ind he_law hY
  obtain ⟨hFc₁, hc₁_pos⟩ := cdf_quantile_chiSqReal hν_real (p := α / 2) (by linarith) (by linarith)
  obtain ⟨hFc₂, hc₂_pos⟩ := cdf_quantile_chiSqReal hν_real (p := 1 - α / 2)
    (by linarith) (by linarith)
  change ProbabilityTheory.cdf (chiSquared ν) c₁ = α / 2 at hFc₁
  change 0 < c₁ at hc₁_pos
  change ProbabilityTheory.cdf (chiSquared ν) c₂ = 1 - α / 2 at hFc₂
  change 0 < c₂ at hc₂_pos
  have hc₁₂_lt : c₁ < c₂ := by
    by_contra hge
    have hm := (ProbabilityTheory.monotone_cdf (chiSquared ν)) (not_lt.mp hge)
    linarith
  have hv_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let Q : Ω → ℝ := fun ω => (ν : ℝ) * sSq ω / σ ^ 2
  have hset_eq : {ω | σ ^ 2 ∈ Icc ((ν : ℝ) * sSq ω / c₂) ((ν : ℝ) * sSq ω / c₁)} =
      Q ⁻¹' Icc c₁ c₂ := by
    ext ω
    change ((ν : ℝ) * sSq ω / c₂ ≤ σ ^ 2 ∧ σ ^ 2 ≤ (ν : ℝ) * sSq ω / c₁) ↔
      (c₁ ≤ (ν : ℝ) * sSq ω / σ ^ 2 ∧ (ν : ℝ) * sSq ω / σ ^ 2 ≤ c₂)
    rw [div_le_iff₀ hc₂_pos, le_div_iff₀ hc₁_pos, le_div_iff₀ hv_pos, div_le_iff₀ hv_pos]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset_eq, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hQ_law.aemeasurable measurableSet_Icc,
    hQ_law.map_eq]
  have hIcc : chiSquared ν (Icc c₁ c₂) = chiSquared ν (Ioc c₁ c₂) := by
    have hsub : Icc c₁ c₂ = {c₁} ∪ Ioc c₁ c₂ := by
      ext u; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => eq_or_lt_of_le h1 |>.imp Eq.symm (fun h => ⟨h, h2⟩),
        fun h => h.elim (fun he => ⟨he.symm.le, he ▸ hc₁₂_lt.le⟩) fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
    rw [hsub, measure_union (by simp) measurableSet_Ioc, measure_singleton, zero_add]
  have hdisj : chiSquared ν (Iic c₂) = chiSquared ν (Iic c₁) + chiSquared ν (Ioc c₁ c₂) := by
    rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic hc₁₂_lt.le]
  have hsplit : (chiSquared ν).real (Iic c₂) =
      (chiSquared ν).real (Iic c₁) + (chiSquared ν).real (Ioc c₁ c₂) := by
    rw [measureReal_def, hdisj, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [hIcc, ← measureReal_def]
  have h1 : (chiSquared ν).real (Iic c₁) = ProbabilityTheory.cdf (chiSquared ν) c₁ :=
    (ProbabilityTheory.cdf_eq_real (chiSquared ν) c₁).symm
  have h2 : (chiSquared ν).real (Iic c₂) = ProbabilityTheory.cdf (chiSquared ν) c₂ :=
    (ProbabilityTheory.cdf_eq_real (chiSquared ν) c₂).symm
  linarith

/-- ECON Theorem 5.12.
Null distribution `T ~ studentT (n - k)` and exact significance level `P(|T| > c) = α` of the
two-sided `t`-test under `H₀ : β_j = β₀` when `P(|t_{n - k}| ≥ c) = α`. -/
theorem theorem_5_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k < n) (β : Fin k → ℝ) (β₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin k)
    (hH₀ : β j = β₀) {c α : ℝ}
    (hc : (studentT ((n - k : ℕ) : ℝ)).real {u | c ≤ |u|} = α)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    let se_j : Ω → ℝ := fun ω => Real.sqrt (sSq ω * ((X ω)ᵀ * X ω)⁻¹ j j)
    let T : Ω → ℝ := fun ω => (β_hat ω j - β₀) / se_j ω
    HasLaw T (studentT ((n - k : ℕ) : ℝ)) P ∧
      P.real {ω | c < |T ω|} = α := by
  intro β_hat sSq se_j T
  subst hH₀
  have hT_law := theorem_5_8 hkn β hσ j hX_meas hX_rank he_meas he_ind he_law hY
  refine ⟨hT_law, ?_⟩
  set r : ℝ := ((n - k : ℕ) : ℝ)
  have hmeas_lt : MeasurableSet {u : ℝ | c < |u|} :=
    continuous_abs.isOpen_preimage (Ioi c) isOpen_Ioi |>.measurableSet
  change P.real (T ⁻¹' {u : ℝ | c < |u|}) = α
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hT_law.aemeasurable hmeas_lt,
    hT_law.map_eq]
  have heq_meas : studentT r {u : ℝ | c < |u|} = studentT r {u : ℝ | c ≤ |u|} := by
    refine le_antisymm (measure_mono fun u (hu : c < |u|) => hu.le) ?_
    have hsub : {u : ℝ | c ≤ |u|} ⊆ {u : ℝ | c < |u|} ∪ ({c} ∪ {-c}) := by
      intro u (hu : c ≤ |u|)
      rcases lt_or_eq_of_le hu with hlt | heq
      · exact Or.inl hlt
      · right
        rcases le_or_gt 0 u with hu0 | hu0
        · left; rw [abs_of_nonneg hu0] at heq; exact heq.symm
        · right; rw [abs_of_neg hu0] at heq; exact mem_singleton_iff.mpr (by linarith)
    calc
      studentT r {u | c ≤ |u|}
        ≤ studentT r ({u | c < |u|} ∪ ({c} ∪ {-c})) := measure_mono hsub
      _ ≤ studentT r {u | c < |u|} + studentT r ({c} ∪ {-c}) := measure_union_le _ _
      _ ≤ studentT r {u | c < |u|} + (studentT r {c} + studentT r {-c}) :=
          add_le_add_right (measure_union_le _ _) _
      _ = studentT r {u | c < |u|} := by simp
  rw [heq_meas, ← measureReal_def, hc]

-- Nested projection / annihilator helper for Result 5.13 and Theorem 5.13
private lemma nested_proj_diff_properties {n k k₁ : ℕ} (hk₁ : k₁ ≤ k)
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k) :
    let X₁ : Matrix (Fin n) (Fin k₁) ℝ := X.submatrix id (Fin.castLE hk₁)
    let P_X : Matrix (Fin n) (Fin n) ℝ := X * (Xᵀ * X)⁻¹ * Xᵀ
    let P₁ : Matrix (Fin n) (Fin n) ℝ := X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ
    let Q_Δ : Matrix (Fin n) (Fin n) ℝ := P_X - P₁
    let M_X : Matrix (Fin n) (Fin n) ℝ := 1 - P_X
    X₁.rank = k₁ ∧
      Q_Δᵀ = Q_Δ ∧
      Q_Δ * Q_Δ = Q_Δ ∧
      Q_Δ.trace = ((k - k₁ : ℕ) : ℝ) ∧
      Q_Δ * M_X = 0 ∧
      ∀ w : Fin n → ℝ,
        (∑ i : Fin n, (w i - (X₁ *ᵥ ((X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ w))) i) ^ 2) -
          (∑ i : Fin n, (w i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w))) i) ^ 2) =
          ∑ i : Fin n, ((Q_Δ *ᵥ w) i) ^ 2 := by
  intro X₁ P_X P₁ Q_Δ M_X
  obtain ⟨hpd_X, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  let E₁ : Matrix (Fin k) (Fin k₁) ℝ := Matrix.of fun r c => if r.1 = c.1 then 1 else 0
  have hX₁_eq : X₁ = X * E₁ := by
    have hsum_c : ∀ (i : Fin n) (c : Fin k₁),
        (∑ r : Fin k, if r.1 = c.1 then X i r else 0) = X i (Fin.castLE hk₁ c) := fun i c => by
      refine (Finset.sum_eq_single (Fin.castLE hk₁ c)
        (fun r _ hne => ite_eq_right (fun hv => hne (Fin.ext hv)))
        (fun hc => False.elim (hc (Finset.mem_univ _)))).trans ?_
      simp
    ext i c
    simp only [X₁, submatrix_apply, id_eq, E₁, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero]
    exact (hsum_c i c).symm
  have hrank₁ : X₁.rank = k₁ := by
    rw [rank_eq_iff_posDef_and_isUnit]
    have hpd₁ : (X₁ᵀ * X₁).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · simp only [star_trivial]
        have hEc_ne : E₁ *ᵥ c ≠ 0 := by
          obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hc
          intro h0
          have hm := congrFun h0 (Fin.castLE hk₁ m₀)
          simp only [E₁, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul,
            Pi.zero_apply] at hm
          rw [Finset.sum_eq_single m₀
            (fun m _ hne => ite_eq_right (fun hv => hne (Fin.ext hv.symm)))
            (fun hm' => False.elim (hm' (Finset.mem_univ m₀)))] at hm
          simp at hm
          exact hm₀ hm
        have hdot : c ⬝ᵥ ((X₁ᵀ * X₁) *ᵥ c) = (E₁ *ᵥ c) ⬝ᵥ ((Xᵀ * X) *ᵥ (E₁ *ᵥ c)) := by
          have hsq : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ),
              v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := fun A v => by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rw [hsq, hsq, hX₁_eq, Matrix.mulVec_mulVec]
        rw [hdot]
        exact hpd_X.dotProduct_mulVec_pos hEc_ne
    exact ⟨hpd₁, isUnit_iff_ne_zero.mpr hpd₁.det_pos.ne'⟩
  obtain ⟨hpd₁, hdet₁⟩ := (rank_eq_iff_posDef_and_isUnit X₁).mp hrank₁
  have hPX_symm : P_Xᵀ = P_X := by
    dsimp [P_X]
    have hinv_s : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_X.inv.isHermitian
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_s,
      Matrix.mul_assoc]
  have hP₁_symm : P₁ᵀ = P₁ := by
    dsimp [P₁]
    have hinv_s : ((X₁ᵀ * X₁)⁻¹)ᵀ = (X₁ᵀ * X₁)⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd₁.inv.isHermitian
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_s,
      Matrix.mul_assoc]
  have hPX_idem : P_X * P_X = P_X := by
    dsimp [P_X]
    calc (X * (Xᵀ * X)⁻¹ * Xᵀ) * (X * (Xᵀ * X)⁻¹ * Xᵀ)
        = ((X * (Xᵀ * X)⁻¹) * (Xᵀ * X)) * ((Xᵀ * X)⁻¹ * Xᵀ) := by simp only [Matrix.mul_assoc]
      _ = (X * ((Xᵀ * X)⁻¹ * (Xᵀ * X))) * ((Xᵀ * X)⁻¹ * Xᵀ) := by rw [Matrix.mul_assoc X]
      _ = X * (Xᵀ * X)⁻¹ * Xᵀ := by
            rw [Matrix.nonsing_inv_mul _ hdet_X, Matrix.mul_one, Matrix.mul_assoc]
  have hP₁_idem : P₁ * P₁ = P₁ := by
    dsimp [P₁]
    calc (X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ) * (X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ)
        = ((X₁ * (X₁ᵀ * X₁)⁻¹) * (X₁ᵀ * X₁)) * ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (X₁ * ((X₁ᵀ * X₁)⁻¹ * (X₁ᵀ * X₁))) * ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ) := by rw [Matrix.mul_assoc X₁]
      _ = X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ := by
            rw [Matrix.nonsing_inv_mul _ hdet₁, Matrix.mul_one, Matrix.mul_assoc]
  have hPX_X₁ : P_X * X₁ = X₁ := by
    dsimp [P_X]
    calc X * (Xᵀ * X)⁻¹ * Xᵀ * X₁
        = ((X * (Xᵀ * X)⁻¹) * (Xᵀ * X)) * E₁ := by rw [hX₁_eq]; simp only [Matrix.mul_assoc]
      _ = (X * ((Xᵀ * X)⁻¹ * (Xᵀ * X))) * E₁ := by rw [Matrix.mul_assoc X]
      _ = X₁ := by rw [Matrix.nonsing_inv_mul _ hdet_X, Matrix.mul_one, hX₁_eq]
  have hPX_P₁ : P_X * P₁ = P₁ := by
    dsimp [P₁]
    calc P_X * (X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ)
        = (P_X * X₁) * ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ) := by simp only [Matrix.mul_assoc]
      _ = X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ := by rw [hPX_X₁, Matrix.mul_assoc]
  have hP₁_PX : P₁ * P_X = P₁ := by
    calc P₁ * P_X = (P_Xᵀ * P₁ᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
      _ = (P_X * P₁)ᵀ := by rw [hPX_symm, hP₁_symm]
      _ = P₁ := by rw [hPX_P₁, hP₁_symm]
  have hQ_symm : Q_Δᵀ = Q_Δ := by
    dsimp [Q_Δ]; rw [Matrix.transpose_sub, hPX_symm, hP₁_symm]
  have hQ_idem : Q_Δ * Q_Δ = Q_Δ := by
    dsimp [Q_Δ]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPX_idem, hPX_P₁, hP₁_PX, hP₁_idem,
      sub_self, sub_zero]
  have hQ_tr : Q_Δ.trace = ((k - k₁ : ℕ) : ℝ) := by
    have htr_X : P_X.trace = (k : ℝ) := by
      dsimp [P_X]
      rw [Matrix.trace_mul_comm (X * (Xᵀ * X)⁻¹) Xᵀ, ← Matrix.mul_assoc Xᵀ X (Xᵀ * X)⁻¹,
        Matrix.mul_nonsing_inv _ hdet_X, Matrix.trace_one, Fintype.card_fin]
    have htr_1 : P₁.trace = (k₁ : ℝ) := by
      dsimp [P₁]
      rw [Matrix.trace_mul_comm (X₁ * (X₁ᵀ * X₁)⁻¹) X₁ᵀ, ← Matrix.mul_assoc X₁ᵀ X₁ (X₁ᵀ * X₁)⁻¹,
        Matrix.mul_nonsing_inv _ hdet₁, Matrix.trace_one, Fintype.card_fin]
    dsimp [Q_Δ]
    rw [Matrix.trace_sub, htr_X, htr_1, Nat.cast_sub hk₁]
  have hQM0 : Q_Δ * M_X = 0 := by
    dsimp [Q_Δ, M_X]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPX_idem, hP₁_PX, sub_self]
  refine ⟨hrank₁, hQ_symm, hQ_idem, hQ_tr, hQM0, fun w => ?_⟩
  have hres_eq : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
      (hAsym : (1 - A * (Aᵀ * A)⁻¹ * Aᵀ)ᵀ = 1 - A * (Aᵀ * A)⁻¹ * Aᵀ)
      (hAid : (1 - A * (Aᵀ * A)⁻¹ * Aᵀ) * (1 - A * (Aᵀ * A)⁻¹ * Aᵀ) = 1 - A * (Aᵀ * A)⁻¹ * Aᵀ),
      (∑ i : Fin n, (w i - (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ w))) i) ^ 2) =
        w ⬝ᵥ ((1 - A * (Aᵀ * A)⁻¹ * Aᵀ) *ᵥ w) := by
    intro p A hAsym hAid
    let M_A := 1 - A * (Aᵀ * A)⁻¹ * Aᵀ
    have hw : (fun i => w i - (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ w))) i) = M_A *ᵥ w := by
      dsimp [M_A]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
      rfl
    have hsq : (∑ i : Fin n, ((M_A *ᵥ w) i) ^ 2) = (M_A *ᵥ w) ⬝ᵥ (M_A *ᵥ w) := by
      simp [dotProduct, sq]
    simp_rw [congrFun hw]
    rw [hsq]
    calc (M_A *ᵥ w) ⬝ᵥ (M_A *ᵥ w)
        = ((M_A *ᵥ w) ᵥ* M_Aᵀ) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec, hAsym]
      _ = (M_A *ᵥ (M_A *ᵥ w)) ⬝ᵥ w := by rw [Matrix.vecMul_transpose]
      _ = (M_A *ᵥ w) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec, hAid]
      _ = w ⬝ᵥ (M_A *ᵥ w) := dotProduct_comm _ _
  have hM₁_symm : (1 - P₁)ᵀ = 1 - P₁ := by rw [Matrix.transpose_sub, Matrix.transpose_one, hP₁_symm]
  have hM₁_idem : (1 - P₁) * (1 - P₁) = 1 - P₁ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP₁_idem, sub_self, sub_zero]
  have hMX_symm : M_Xᵀ = M_X := by dsimp [M_X]; rw [Matrix.transpose_sub, Matrix.transpose_one, hPX_symm]
  have hMX_idem : M_X * M_X = M_X := by
    dsimp [M_X]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPX_idem, sub_self, sub_zero]
  rw [hres_eq X₁ hM₁_symm hM₁_idem, hres_eq X hMX_symm hMX_idem,
    ← dotProduct_sub, ← Matrix.sub_mulVec]
  have hsub_M : (1 - P₁) - (1 - P_X) = Q_Δ := by dsimp [Q_Δ]; abel
  rw [hsub_M]
  have hQ_dot : (∑ i : Fin n, ((Q_Δ *ᵥ w) i) ^ 2) = w ⬝ᵥ (Q_Δ *ᵥ w) := by
    have hsq : (∑ i : Fin n, ((Q_Δ *ᵥ w) i) ^ 2) = (Q_Δ *ᵥ w) ⬝ᵥ (Q_Δ *ᵥ w) := by
      simp [dotProduct, sq]
    rw [hsq]
    calc (Q_Δ *ᵥ w) ⬝ᵥ (Q_Δ *ᵥ w)
        = ((Q_Δ *ᵥ w) ᵥ* Q_Δᵀ) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec, hQ_symm]
      _ = (Q_Δ *ᵥ (Q_Δ *ᵥ w)) ⬝ᵥ w := by rw [Matrix.vecMul_transpose]
      _ = (Q_Δ *ᵥ w) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec, hQ_idem]
      _ = w ⬝ᵥ (Q_Δ *ᵥ w) := dotProduct_comm _ _
  exact hQ_dot.symm

/-- ECON Result (5.13 normal regression log-likelihood ratio).
Twice the difference between the unconstrained and constrained maximized normal regression
log-likelihoods equals `n log(σ̃² / σ̂²)` with `σ̂² ≤ σ̃²` (`0 < n`, `k₁ ≤ k`, `X.rank = k`,
`0 < σ̂²`). -/
theorem result_5_13_normal_regression_log_likelihood {n k k₁ : ℕ} (hn : 0 < n) (hk₁ : k₁ ≤ k)
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k) (Y : Fin n → ℝ)
    (hv_hat : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) i) ^ 2) :
    let X₁ : Matrix (Fin n) (Fin k₁) ℝ := X.submatrix id (Fin.castLE hk₁)
    let β_hat : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)
    let v_hat : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - (X *ᵥ β_hat) i) ^ 2
    let β_tilde₁ : Fin k₁ → ℝ := (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ Y)
    let v_tilde : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - (X₁ *ᵥ β_tilde₁) i) ^ 2
    let ell {m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (v : ℝ) : ℝ :=
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
        (1 / (2 * v)) * ∑ i : Fin n, (Y i - (A *ᵥ b) i) ^ 2
    v_hat ≤ v_tilde ∧
      2 * (ell X β_hat v_hat - ell X₁ β_tilde₁ v_tilde) =
        (n : ℝ) * Real.log (v_tilde / v_hat) := by
  intro X₁ β_hat v_hat β_tilde₁ v_tilde ell
  have hdiff_ssr := (nested_proj_diff_properties hk₁ hrank).2.2.2.2.2 Y
  have hssr_ge : (∑ i : Fin n, (Y i - (X *ᵥ β_hat) i) ^ 2) ≤
      ∑ i : Fin n, (Y i - (X₁ *ᵥ β_tilde₁) i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n,
        (((X * (Xᵀ * X)⁻¹ * Xᵀ - X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ) *ᵥ Y) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hdiff_ssr]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_le : v_hat ≤ v_tilde :=
    mul_le_mul_of_nonneg_left hssr_ge (inv_nonneg.mpr hn_pos.le)
  have hv_tilde_pos : 0 < v_tilde := lt_of_lt_of_le hv_hat hv_le
  have hv_hat_pos : 0 < v_hat := hv_hat
  have hell_hat : ell X β_hat v_hat =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * v_hat) - (n : ℝ) / 2 := by
    dsimp [ell]
    have h1 : (∑ i : Fin n, (Y i - (X *ᵥ β_hat) i) ^ 2) = (n : ℝ) * v_hat := by
      dsimp [v_hat]; field_simp [hn_pos.ne']
    rw [h1]; field_simp [hv_hat_pos.ne']
  have hell_tilde : ell X₁ β_tilde₁ v_tilde =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * v_tilde) - (n : ℝ) / 2 := by
    dsimp [ell]
    have h1 : (∑ i : Fin n, (Y i - (X₁ *ᵥ β_tilde₁) i) ^ 2) = (n : ℝ) * v_tilde := by
      dsimp [v_tilde]; field_simp [hn_pos.ne']
    rw [h1]; field_simp [hv_tilde_pos.ne']
  refine ⟨hv_le, ?_⟩
  rw [hell_hat, hell_tilde]
  have hlog : Real.log (2 * Real.pi * v_tilde) - Real.log (2 * Real.pi * v_hat) =
      Real.log (v_tilde / v_hat) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hv_hat.ne']
  calc
    2 * (-((n : ℝ) / 2) * Real.log (2 * Real.pi * v_hat) - (n : ℝ) / 2 -
        (-((n : ℝ) / 2) * Real.log (2 * Real.pi * v_tilde) - (n : ℝ) / 2))
      = (n : ℝ) * (Real.log (2 * Real.pi * v_tilde) - Real.log (2 * Real.pi * v_hat)) := by ring
    _ = (n : ℝ) * Real.log (v_tilde / v_hat) := by rw [hlog]

/-- ECON Result (5.13 equivalent F statistic).
Deterministic monotone equivalence between the likelihood-ratio statistic
`LR = n log(σ̃² / σ̂²)` and the `F` statistic `F = ((σ̃² - σ̂²) / q) / (σ̂² / (n - k))`
(`0 < q`, `k < n`, `0 < σ̂² ≤ σ̃²`): `LR = n log(1 + q F / (n - k))`, and for every cutoff
`c₁ : ℝ` and `c₂ = (exp(c₁ / n) - 1) * (n - k) / q`, `(c₁ ≤ LR ↔ c₂ ≤ F) ∧ (c₁ < LR ↔ c₂ < F)`. -/
theorem result_5_13_equivalent_f_statistic {n k q : ℕ} (hq : 0 < q) (hkn : k < n)
    {v_hat v_tilde : ℝ} (hv_hat : 0 < v_hat) (hv_le : v_hat ≤ v_tilde) :
    let LR : ℝ := (n : ℝ) * Real.log (v_tilde / v_hat)
    let F : ℝ := ((v_tilde - v_hat) / (q : ℝ)) / (v_hat / ((n - k : ℕ) : ℝ))
    LR = (n : ℝ) * Real.log (1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ)) ∧
      ∀ c₁ : ℝ,
        let c₂ : ℝ := (Real.exp (c₁ / (n : ℝ)) - 1) * ((n - k : ℕ) : ℝ) / (q : ℝ)
        (c₁ ≤ LR ↔ c₂ ≤ F) ∧ (c₁ < LR ↔ c₂ < F) := by
  intro LR F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hkn)
  have hratio : v_tilde / v_hat = 1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by
    dsimp [F]; field_simp [hv_hat.ne', hq_pos.ne', hr_pos.ne']; ring
  have hLR_eq : LR = (n : ℝ) * Real.log (1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ)) := by
    dsimp [LR]; rw [hratio]
  have harg_pos : 0 < 1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by
    rw [← hratio]; exact div_pos (lt_of_lt_of_le hv_hat hv_le) hv_hat
  refine ⟨hLR_eq, fun c₁ => ?_⟩
  intro c₂
  constructor
  · rw [hLR_eq]
    constructor
    · intro hle
      have hdiv : c₁ / (n : ℝ) ≤ Real.log (1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ)) := by
        rw [div_le_iff₀ hn_pos]; linarith
      have hexp := Real.exp_le_exp.mpr hdiv
      rw [Real.exp_log harg_pos] at hexp
      dsimp [c₂]
      rw [div_le_iff₀ hq_pos]
      have h1 : (Real.exp (c₁ / (n : ℝ)) - 1) ≤ (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by linarith
      have h2 := (le_div_iff₀ hr_pos).mp h1
      linarith
    · intro hle
      dsimp [c₂] at hle
      have h1 : Real.exp (c₁ / (n : ℝ)) ≤ 1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by
        have hm1 := (div_le_iff₀ hq_pos).mp hle
        have hm2 : Real.exp (c₁ / (n : ℝ)) - 1 ≤ (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by
          rw [le_div_iff₀ hr_pos]; linarith
        linarith
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog hn_pos.le
      have hc : (n : ℝ) * (c₁ / (n : ℝ)) = c₁ := mul_div_cancel₀ c₁ hn_pos.ne'
      linarith
  · rw [hLR_eq]
    constructor
    · intro hlt
      have hdiv : c₁ / (n : ℝ) < Real.log (1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ)) := by
        rw [div_lt_iff₀ hn_pos]; linarith
      have hexp := Real.exp_lt_exp.mpr hdiv
      rw [Real.exp_log harg_pos] at hexp
      dsimp [c₂]
      rw [div_lt_iff₀ hq_pos]
      have h1 : Real.exp (c₁ / (n : ℝ)) - 1 < (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by linarith
      have h2 := (lt_div_iff₀ hr_pos).mp h1
      linarith
    · intro hlt
      dsimp [c₂] at hlt
      have h1 : Real.exp (c₁ / (n : ℝ)) < 1 + (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by
        have hm1 := (div_lt_iff₀ hq_pos).mp hlt
        have hm2 : Real.exp (c₁ / (n : ℝ)) - 1 < (q : ℝ) * F / ((n - k : ℕ) : ℝ) := by
          rw [lt_div_iff₀ hr_pos]; linarith
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) h1
      rw [Real.log_exp] at hlog
      have hm := mul_lt_mul_of_pos_left hlog hn_pos
      have hc : (n : ℝ) * (c₁ / (n : ℝ)) = c₁ := mul_div_cancel₀ c₁ hn_pos.ne'
      linarith

private instance nullSingletonClass_fisherF (m r : ℝ) :
    NullSingletonClass (fisherF m r) :=
  ⟨fun x => withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- ECON Theorem 5.13.
Exact null `F_{q, n - k}` distribution (`fisherF q (n - k)`) and exact significance level
`P(F > c) = α` of the joint exclusion `F` test under `H₀ : β₂ = 0` (`k₁ + q = k`, `0 < q`,
`k < n`, `0 < σ`), both conditionally on `X` and unconditionally for random `X` with `e ⟂ X`
and `X.rank = k` a.s. -/
theorem theorem_5_13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k k₁ q : ℕ} (hk_eq : k₁ + q = k) (hq : 0 < q) (hkn : k < n)
    (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hH₀ : ∀ m : Fin q, β ⟨k₁ + m.1, by omega⟩ = 0)
    {c α : ℝ} (hc : (fisherF (q : ℝ) ((n - k : ℕ) : ℝ)).real {u | c ≤ u} = α)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let hk₁ : k₁ ≤ k := by omega
    let X₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ := fun ω => (X ω).submatrix id (Fin.castLE hk₁)
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let v_hat : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    let β_tilde₁ : Ω → Fin k₁ → ℝ := fun ω => ((X₁ ω)ᵀ * X₁ ω)⁻¹ *ᵥ ((X₁ ω)ᵀ *ᵥ Y ω)
    let v_tilde : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, (Y ω i - (X₁ ω *ᵥ β_tilde₁ ω) i) ^ 2
    let F_stat : Ω → ℝ :=
      fun ω => ((v_tilde ω - v_hat ω) / (q : ℝ)) / (v_hat ω / ((n - k : ℕ) : ℝ))
    HasLaw F_stat (fisherF (q : ℝ) ((n - k : ℕ) : ℝ)) P ∧
      P.real {ω | c < F_stat ω} = α := by
  intro hk₁ X₁ β_hat v_hat β_tilde₁ v_tilde F_stat
  set ν : ℕ := n - k
  have hν_pos : 0 < ν := Nat.sub_pos_of_lt hkn
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hν_real : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hkn)
  have : IsProbabilityMeasure (fisherF (q : ℝ) (ν : ℝ)) := isProbabilityMeasure_fisherF hq_real hν_real
  set μ_e := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
  let sub₁ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k₁) ℝ :=
    fun M => M.submatrix id (Fin.castLE hk₁)
  have hsub₁_cont : Continuous sub₁ :=
    continuous_pi fun i => continuous_pi fun m =>
      (continuous_apply (Fin.castLE hk₁ m)).comp (continuous_apply i)
  let qDiff : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun M => M * (Mᵀ * M)⁻¹ * Mᵀ - (sub₁ M) * ((sub₁ M)ᵀ * sub₁ M)⁻¹ * (sub₁ M)ᵀ
  have hqDiff_meas : Measurable qDiff := by
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c' => ?_
    have hexp : (fun M => qDiff M r c') =
        fun M => (M * (Mᵀ * M)⁻¹ * Mᵀ) r c' -
          ((sub₁ M) * ((sub₁ M)ᵀ * sub₁ M)⁻¹ * (sub₁ M)ᵀ) r c' := funext fun _ => rfl
    rw [hexp]
    exact (((measurable_pi_apply c').comp ((measurable_pi_apply r).comp measurable_proj))).sub
      (((measurable_pi_apply c').comp ((measurable_pi_apply r).comp
        (measurable_proj.comp hsub₁_cont.measurable))))
  let fFn : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p =>
      (((∑ i : Fin n, ((qDiff p.1 *ᵥ p.2.ofLp) i) ^ 2) / σ ^ 2) / (q : ℝ)) /
        ((((∑ i : Fin n, (((1 - p.1 * (p.1ᵀ * p.1)⁻¹ * p.1ᵀ) *ᵥ p.2.ofLp) i) ^ 2) / σ ^ 2)) /
          (ν : ℝ))
  have hfFn_meas : Measurable fFn := by
    have hs1 : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        ∑ i : Fin n, ((qDiff p.1 *ᵥ p.2.ofLp) i) ^ 2) := by
      refine Finset.measurable_sum Finset.univ fun i _ => Measurable.pow_const ?_ 2
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun c' _ =>
        (((measurable_pi_apply c').comp ((measurable_pi_apply i).comp
          (hqDiff_meas.comp measurable_fst)))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) c').continuous.measurable.comp measurable_snd)
    have hs2 : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        ∑ i : Fin n, (((1 - p.1 * (p.1ᵀ * p.1)⁻¹ * p.1ᵀ) *ᵥ p.2.ofLp) i) ^ 2) := by
      refine Finset.measurable_sum Finset.univ fun i _ => Measurable.pow_const ?_ 2
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun c' _ =>
        (((measurable_pi_apply c').comp ((measurable_pi_apply i).comp
          (measurable_annih.comp measurable_fst)))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) c').continuous.measurable.comp measurable_snd)
    exact (((hs1.div_const (σ ^ 2)).div_const (q : ℝ))).div
      (((hs2.div_const (σ ^ 2)).div_const (ν : ℝ)))
  have hcond_F : ∀ M ∈ {M : Matrix (Fin n) (Fin k) ℝ | M.rank = k},
      HasLaw (fun u => fFn (M, u)) (fisherF (q : ℝ) (ν : ℝ)) μ_e := by
    intro M hMrank
    obtain ⟨_, hQ_symm, hQ_idem, hQ_tr_raw, hQM0, _⟩ := nested_proj_diff_properties hk₁ hMrank
    obtain ⟨hpd_M, hdet_M⟩ := (rank_eq_iff_posDef_and_isUnit M).mp hMrank
    have hQ_tr : (qDiff M).trace = (q : ℝ) := by
      have hk_sub : k - k₁ = q := by omega
      simpa [qDiff, sub₁, hk_sub] using hQ_tr_raw
    let M_ann : Matrix (Fin n) (Fin n) ℝ := 1 - M * (Mᵀ * M)⁻¹ * Mᵀ
    have hM_symm : M_annᵀ = M_ann := by
      dsimp [M_ann]
      have hinv_s : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_M.inv.isHermitian
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hinv_s, Matrix.mul_assoc]
    have hM_idem : M_ann * M_ann = M_ann := by
      have hP_idem : (M * (Mᵀ * M)⁻¹ * Mᵀ) * (M * (Mᵀ * M)⁻¹ * Mᵀ) = M * (Mᵀ * M)⁻¹ * Mᵀ := by
        calc (M * (Mᵀ * M)⁻¹ * Mᵀ) * (M * (Mᵀ * M)⁻¹ * Mᵀ)
            = ((M * (Mᵀ * M)⁻¹) * (Mᵀ * M)) * ((Mᵀ * M)⁻¹ * Mᵀ) := by simp only [Matrix.mul_assoc]
          _ = (M * ((Mᵀ * M)⁻¹ * (Mᵀ * M))) * ((Mᵀ * M)⁻¹ * Mᵀ) := by rw [Matrix.mul_assoc M]
          _ = M * (Mᵀ * M)⁻¹ * Mᵀ := by
                rw [Matrix.nonsing_inv_mul _ hdet_M, Matrix.mul_one, Matrix.mul_assoc]
      dsimp [M_ann]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, sub_zero]
    have hM_tr : M_ann.trace = (ν : ℝ) := by
      have htr_P : (M * (Mᵀ * M)⁻¹ * Mᵀ).trace = (k : ℝ) := by
        rw [Matrix.trace_mul_comm (M * (Mᵀ * M)⁻¹) Mᵀ, ← Matrix.mul_assoc Mᵀ M (Mᵀ * M)⁻¹,
          Matrix.mul_nonsing_inv _ hdet_M, Matrix.trace_one, Fintype.card_fin]
      dsimp [M_ann, ν]
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_P, Nat.cast_sub hkn.le]
    have hid_e : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_e μ_e :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    let z_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      ProbabilityTheory.matrixToEuclideanCLMRect (σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
    have hz_std : HasLaw z_fn (multivariateGaussian 0 1) μ_e := hasLaw_stdNormal_of_scale hσ hid_e
    have hW1_law := hasLaw_norm_sq_symm_idempotent_central hq hQ_symm hQ_idem hQ_tr hz_std
    have hW2_law := hasLaw_norm_sq_symm_idempotent_central hν_pos hM_symm hM_idem hM_tr hz_std
    -- Independence of L_Q(z) and L_M(z) under μ_e via zero cross-covariance
    let L_Q := ProbabilityTheory.matrixToEuclideanCLMRect (qDiff M)
    let L_M := ProbabilityTheory.matrixToEuclideanCLMRect M_ann
    have hz_gauss : HasGaussianLaw z_fn μ_e := hz_std.hasGaussianLaw
    have hpair_gauss : HasGaussianLaw (fun u => (L_Q (z_fn u), L_M (z_fn u))) μ_e :=
      hz_gauss.map_fun (ContinuousLinearMap.prod L_Q L_M)
    have hcov0 : ∀ (i₁ i₂ : Fin n),
        cov[fun u => (L_Q (z_fn u)) i₁, fun u => (L_M (z_fn u)) i₂; μ_e] = 0 := by
      intro i₁ i₂
      let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => (L_Q z) i₁
      let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => (L_M z) i₂
      have hf₁ : Measurable f₁ := ((PiLp.continuous_apply 2 _ i₁).comp L_Q.continuous).measurable
      have hf₂ : Measurable f₂ := ((PiLp.continuous_apply 2 _ i₂).comp L_M.continuous).measurable
      have hc_map := covariance_map hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable hz_std.aemeasurable
      rw [hz_std.map_eq] at hc_map
      change cov[f₁ ∘ z_fn, f₂ ∘ z_fn; μ_e] = 0
      rw [← hc_map]
      set μ_std := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
      have hu_L2 : ∀ r : Fin n, MemLp (fun z : EuclideanSpace ℝ (Fin n) => z r) 2 μ_std :=
        fun r => (IsGaussian.memLp_two_id (μ := μ_std)).eval_piLp r
      have hf₁_sum : f₁ = fun z => ∑ r : Fin n, qDiff M i₁ r * z r := by
        ext z; simp [f₁, L_Q, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mulVec, dotProduct]
      have hf₂_sum : f₂ = fun z => ∑ c' : Fin n, M_ann i₂ c' * z c' := by
        ext z; simp [f₂, L_M, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mulVec, dotProduct]
      rw [hf₁_sum, hf₂_sum,
        covariance_fun_sum_fun_sum (fun r => (hu_L2 r).const_mul (qDiff M i₁ r))
          (fun c' => (hu_L2 c').const_mul (M_ann i₂ c'))]
      have hinner : ∀ r : Fin n,
          (∑ c' : Fin n, cov[fun z : EuclideanSpace ℝ (Fin n) => qDiff M i₁ r * z r,
            fun z => M_ann i₂ c' * z c'; μ_std]) = qDiff M i₁ r * M_ann i₂ r := by
        intro r
        have hterm : ∀ c' : Fin n,
            cov[fun z : EuclideanSpace ℝ (Fin n) => qDiff M i₁ r * z r,
              fun z => M_ann i₂ c' * z c'; μ_std] =
              if r = c' then qDiff M i₁ r * M_ann i₂ c' else 0 := by
          intro c'
          rw [covariance_const_mul_left, covariance_const_mul_right,
            covariance_eval_multivariateGaussian Matrix.PosSemidef.one r c']
          simp only [Matrix.one_apply]
          split_ifs <;> ring
        rw [Finset.sum_eq_single r
          (fun c' _ hne => by rw [hterm c', ite_eq_right hne.symm])
          (fun hr => False.elim (hr (Finset.mem_univ r))),
          hterm r, ite_eq_left rfl]
      simp_rw [hinner]
      have hsum0 : ∑ r : Fin n, qDiff M i₁ r * M_ann i₂ r = (qDiff M * M_annᵀ) i₁ i₂ := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hsum0, hM_symm]
      have h0 : qDiff M * M_ann = 0 := hQM0
      rw [h0, Matrix.zero_apply]
    have hind_vec := Hansen_PSE.Ch05.theorem_5_13_euclidean hpair_gauss hcov0
    have hind_W : IndepFun
        (fun u => ∑ i : Fin n, ((qDiff M *ᵥ (z_fn u).ofLp) i) ^ 2)
        (fun u => ∑ i : Fin n, ((M_ann *ᵥ (z_fn u).ofLp) i) ^ 2) μ_e := by
      have h1 : (fun u => ∑ i : Fin n, ((qDiff M *ᵥ (z_fn u).ofLp) i) ^ 2) =
          (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2) ∘ (fun u => L_Q (z_fn u)) := by
        ext u; simp [L_Q, EuclideanSpace.real_norm_sq_eq,
          ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      have h2 : (fun u => ∑ i : Fin n, ((M_ann *ᵥ (z_fn u).ofLp) i) ^ 2) =
          (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2) ∘ (fun u => L_M (z_fn u)) := by
        ext u; simp [L_M, EuclideanSpace.real_norm_sq_eq,
          ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      rw [h1, h2]
      exact hind_vec.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
    have hF_law := Hansen_PSE.Ch05.theorem_5_21_nat hq hν_pos hind_W hW1_law hW2_law
    refine hF_law.congr (ae_of_all _ fun u => ?_)
    have hsc : ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∑ i : Fin n, ((A *ᵥ (z_fn u).ofLp) i) ^ 2) =
          (∑ i : Fin n, ((A *ᵥ u.ofLp) i) ^ 2) / σ ^ 2 := by
      intro A
      have hz_pt : (z_fn u).ofLp = σ⁻¹ • u.ofLp := by
        ext i; simp [z_fn, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hz_pt, Matrix.mulVec_smul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hσ.ne']
    dsimp [fFn, M_ann]
    rw [hsc (qDiff M), hsc (1 - M * (Mᵀ * M)⁻¹ * Mᵀ)]
  obtain ⟨hlaw_fFn, _⟩ := hasLaw_and_indepFun_of_indepFun_cond hX_meas
    measurableSet_full_rank hX_rank he_meas he_ind he_law hfFn_meas
    (g₂ := fun _ => ()) measurable_const hcond_F (fun _ _ => indepFun_const_right _ ())
  have hF_law_final : HasLaw F_stat (fisherF (q : ℝ) (ν : ℝ)) P := by
    refine hlaw_fFn.congr ?_
    filter_upwards [hX_rank] with ω hrk
    obtain ⟨hrank₁, _, _, _, _, hssr_diff⟩ := nested_proj_diff_properties hk₁ hrk
    obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
    obtain ⟨_, hdet₁⟩ := (rank_eq_iff_posDef_and_isUnit (X₁ ω)).mp hrank₁
    -- Under H₀ : β₂ = 0, X ω *ᵥ β = X₁ ω *ᵥ β₁
    let β₁ : Fin k₁ → ℝ := fun m => β (Fin.castLE hk₁ m)
    have hXβ_eq : X ω *ᵥ β = X₁ ω *ᵥ β₁ := by
      ext i
      simp only [mulVec, dotProduct, X₁, submatrix_apply, id_eq, β₁]
      let e_fin : Fin k₁ ⊕ Fin q ≃ Fin k :=
        (finSumFinEquiv).trans (Fin.castOrderIso hk_eq).toEquiv
      rw [← Equiv.sum_comp e_fin (fun r => X ω i r * β r), Fintype.sum_sum_type]
      have h2 : ∑ m : Fin q, X ω i (e_fin (Sum.inr m)) * β (e_fin (Sum.inr m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have he_m : e_fin (Sum.inr m) = ⟨k₁ + m.1, by omega⟩ := by ext; simp [e_fin]
        rw [he_m, hH₀ m, mul_zero]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have he_m : e_fin (Sum.inl m) = Fin.castLE hk₁ m := by ext; simp [e_fin]
      rw [he_m]
    have hY_H₀ : Y ω = X₁ ω *ᵥ β₁ + (e ω).ofLp := by rw [hY ω, hXβ_eq]
    have hres_X : Y ω - X ω *ᵥ β_hat ω = (e ω).ofLp -
        X ω *ᵥ (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (e ω).ofLp)) := by
      dsimp [β_hat]
      rw [hY ω, ols_add_err hdet_X β (e ω).ofLp, Matrix.mulVec_add, add_sub_add_left_eq_sub]
    have hres₁ : Y ω - X₁ ω *ᵥ β_tilde₁ ω = (e ω).ofLp -
        X₁ ω *ᵥ (((X₁ ω)ᵀ * X₁ ω)⁻¹ *ᵥ ((X₁ ω)ᵀ *ᵥ (e ω).ofLp)) := by
      dsimp [β_tilde₁]
      rw [hY_H₀, ols_add_err hdet₁ β₁ (e ω).ofLp, Matrix.mulVec_add, add_sub_add_left_eq_sub]
    have hv_hat_e : v_hat ω = (n : ℝ)⁻¹ *
        ∑ i : Fin n, (((1 - X ω * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ) *ᵥ (e ω).ofLp) i) ^ 2 := by
      dsimp [v_hat]
      simp_rw [← Pi.sub_apply, hres_X]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (e ω).ofLp - X ω *ᵥ (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (e ω).ofLp)) =
          (1 - X ω * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ) *ᵥ (e ω).ofLp := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (fun v : Fin n → ℝ => (v i) ^ 2) h1
    have hv_diff_e : v_tilde ω - v_hat ω = (n : ℝ)⁻¹ *
        ∑ i : Fin n, ((qDiff (X ω) *ᵥ (e ω).ofLp) i) ^ 2 := by
      dsimp [v_tilde, v_hat]
      simp_rw [← Pi.sub_apply, hres₁, hres_X]
      rw [← mul_sub]
      congr 1
      simpa [qDiff, sub₁, X₁, Pi.sub_apply] using hssr_diff (e ω).ofLp
    dsimp [F_stat, fFn, ν]
    rw [hv_diff_e, hv_hat_e]
    set S₁_val := ∑ i : Fin n, ((qDiff (X ω) *ᵥ (e ω).ofLp) i) ^ 2
    set S₂_val := ∑ i : Fin n, (((1 - X ω * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ) *ᵥ (e ω).ofLp) i) ^ 2
    by_cases hS₂ : S₂_val = 0
    · simp [hS₂]
    · field_simp [hn_pos.ne', hσ.ne', hq_real.ne', hν_real.ne', hS₂]
  refine ⟨hF_law_final, ?_⟩
  change P.real (F_stat ⁻¹' Ioi c) = α
  rw [measureReal_def,
    ← Measure.map_apply_of_aemeasurable hF_law_final.aemeasurable measurableSet_Ioi,
    hF_law_final.map_eq]
  have heq_meas : fisherF (q : ℝ) (ν : ℝ) (Ioi c) = fisherF (q : ℝ) (ν : ℝ) (Ici c) := by
    refine le_antisymm (measure_mono Ioi_subset_Ici_self) ?_
    have hsub : Ici c ⊆ Ioi c ∪ {c} := fun u (hu : c ≤ u) =>
      (lt_or_eq_of_le hu).imp id Eq.symm
    calc
      fisherF (q : ℝ) (ν : ℝ) (Ici c)
        ≤ fisherF (q : ℝ) (ν : ℝ) (Ioi c ∪ {c}) := measure_mono hsub
      _ ≤ fisherF (q : ℝ) (ν : ℝ) (Ioi c) + fisherF (q : ℝ) (ν : ℝ) {c} := measure_union_le _ _
      _ = fisherF (q : ℝ) (ν : ℝ) (Ioi c) := by simp
  rw [heq_meas, ← measureReal_def]
  exact hc

private def covMat {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j => cov[fun ω => Z ω i, fun ω => Z ω j; P]

private lemma covMat_posSemidef {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P) :
    (covMat Z P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [covMat, covariance_comm]
  · have hZi : ∀ i : ι, MemLp (fun ω => Z ω i) 2 P := hZ.eval_piLp
    have haZ : ∀ i : ι, MemLp (fun ω => a i * Z ω i) 2 P := fun i => (hZi i).const_mul (a i)
    have hvar : 0 ≤ Var[fun ω => ∑ i : ι, a i * Z ω i; P] := variance_nonneg _ P
    have heq : Var[fun ω => ∑ i : ι, a i * Z ω i; P] = star a ⬝ᵥ (covMat Z P) *ᵥ a := by
      rw [← covariance_self (Finset.aemeasurable_fun_sum Finset.univ fun i _ => (haZ i).aemeasurable),
        covariance_fun_sum_fun_sum haZ haZ]
      simp only [star_trivial, dotProduct, mulVec, covMat, of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
    rwa [← heq]

private def normScore {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (β : Fin k → ℝ) (v : ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin k ⊕ Fin 1) :=
  Hansen_PSE.Ch05.blockVecCLE (Fin k) (Fin 1)
    (WithLp.toLp 2 (v⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))),
     WithLp.toLp 2 fun _ : Fin 1 => (2 * v ^ 2)⁻¹ * ∑ i : Fin n, ((y i - (X *ᵥ β) i) ^ 2 - v))

private lemma continuous_normScore {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (β : Fin k → ℝ) (v : ℝ) :
    Continuous (fun y : Fin n → ℝ => normScore X β v y) := by
  unfold normScore
  refine (Hansen_PSE.Ch05.blockVecCLE (Fin k) (Fin 1)).continuous.comp (Continuous.prodMk ?_ ?_)
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    simp only [Pi.smul_apply, mulVec, dotProduct, transpose_apply, Pi.sub_apply]
    fun_prop
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
    fun_prop

private lemma eval_pi_integral {n : ℕ} (i : Fin n) {g : ℝ → ℝ}
    (hg : Measurable g) :
    (∫ z : Fin n → ℝ, g (z i) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      ∫ x : ℝ, g x ∂(gaussianReal 0 1) := by
  let P_pi := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hmap : P_pi.map (Function.eval i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  have hm := integral_map (μ := P_pi) (measurable_pi_apply i).aemeasurable (f := g)
    (by rw [hmap]; exact hg.aestronglyMeasurable)
  rw [hmap] at hm
  exact hm.symm

private theorem info_matrix_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X *ᵥ β + (e ω).ofLp) :
    MemLp (fun ω => normScore X β (σ ^ 2) (Y ω)) 2 P ∧
      (∀ m : Fin k ⊕ Fin 1, ∫ ω, normScore X β (σ ^ 2) (Y ω) m ∂P = 0) ∧
      covMat (fun ω => normScore X β (σ ^ 2) (Y ω)) P =
        Matrix.fromBlocks ((σ ^ 2)⁻¹ • (Xᵀ * X)) 0 0
          (Matrix.of fun (_ _ : Fin 1) => (n : ℝ) / (2 * σ ^ 4)) := by
  let P_pi := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have he_from_pi : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1) =
      P_pi.map (fun z : Fin n → ℝ => WithLp.toLp 2 (σ • z)) := by
    have hstd : P_pi.map (WithLp.toLp 2) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [map_pi_eq_stdGaussian, multivariateGaussian]
      simp [CFC.sqrt_one]
    have hscale := Hansen_PSE.Ch05.theorem_5_15 (0 : EuclideanSpace ℝ (Fin n))
      (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 Matrix.PosSemidef.one
    have hmat : (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) * 1 *
        (σ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = σ ^ 2 • 1 := by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply, sq]
    rw [map_zero, add_zero, hmat] at hscale
    have h0add : (fun x => (0 : EuclideanSpace ℝ (Fin n)) +
        matrixToEuclideanCLMRect (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) x) =
        matrixToEuclideanCLMRect (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      ext x i; simp
    rw [h0add] at hscale
    rw [← hscale, ← hstd, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext z i
    simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.smul_mulVec, Matrix.one_mulVec]
  let S_pi : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k ⊕ Fin 1) := fun z =>
    Hansen_PSE.Ch05.blockVecCLE (Fin k) (Fin 1)
      (WithLp.toLp 2 fun j : Fin k => σ⁻¹ * ∑ i : Fin n, X i j * z i,
       WithLp.toLp 2 fun _ : Fin 1 => (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1))
  have hS_comp : (fun ω => normScore X β (σ ^ 2) (Y ω)) =
      (fun u : EuclideanSpace ℝ (Fin n) => normScore X β (σ ^ 2) (X *ᵥ β + u.ofLp)) ∘ e := by
    ext ω m; simp [hY ω]
  have hS_scale : ∀ z : Fin n → ℝ,
      normScore X β (σ ^ 2) (X *ᵥ β + (WithLp.toLp 2 (σ • z)).ofLp) = S_pi z := by
    intro z
    ext m
    cases m with
    | inl j =>
      change ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ (X *ᵥ β + σ • z - X *ᵥ β))) j =
        σ⁻¹ * ∑ i : Fin n, X i j * z i
      simp only [add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hσ.ne']
    | inr u =>
      change (2 * (σ ^ 2) ^ 2)⁻¹ * ∑ i : Fin n, (((X *ᵥ β + σ • z) i - (X *ᵥ β) i) ^ 2 - σ ^ 2) =
        (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      field_simp [hσ.ne']
  have hg_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n) =>
      normScore X β (σ ^ 2) (X *ᵥ β + u.ofLp)) :=
    (continuous_normScore X β (σ ^ 2)).comp (continuous_const.add (PiLp.continuous_ofLp 2 _))
  have hmap_S : P.map (fun ω => normScore X β (σ ^ 2) (Y ω)) = P_pi.map S_pi := by
    rw [hS_comp, ← AEMeasurable.map_map_of_aemeasurable hg_cont.measurable.aemeasurable he.aemeasurable,
      he.map_eq, he_from_pi, Measure.map_map hg_cont.measurable (by fun_prop)]
    congr 1; funext z; exact hS_scale z
  let Z_coord : Fin n → (Fin n → ℝ) → ℝ := fun i z => z i
  have hZ_indep : iIndepFun Z_coord P_pi := iIndepFun_pi fun _ => measurable_id.aemeasurable
  have hZ_mp : ∀ i : Fin n, MeasurePreserving (Z_coord i) P_pi (gaussianReal 0 1) :=
    fun i => measurePreserving_eval _ i
  have hZ_L2 : ∀ i : Fin n, MemLp (Z_coord i) 2 P_pi :=
    fun i => (memLp_id_gaussianReal 2).comp_measurePreserving (hZ_mp i)
  have hZ2m1_L2 : ∀ i : Fin n, MemLp (fun z : Fin n → ℝ => z i ^ 2 - 1) 2 P_pi := by
    intro i
    have h4 : MemLp (id : ℝ → ℝ) (4 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 4
    have hsq_g : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine Integrable.mono' (h4.integrable_norm_pow (by norm_num)) (by fun_prop)
        (ae_of_all _ fun x => ?_)
      simp only [id_eq, Real.norm_eq_abs]
      have : (x ^ 2) ^ 2 = |x| ^ 4 := by
        calc (x ^ 2) ^ 2 = (|x| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |x| ^ 4 := by ring
      rw [abs_of_nonneg (sq_nonneg _), this]
    exact (hsq_g.comp_measurePreserving (hZ_mp i)).sub (memLp_const 1)
  have hSpi_coord_L2 : ∀ m : Fin k ⊕ Fin 1, MemLp (fun z => S_pi z m) 2 P_pi := by
    intro m
    cases m with
    | inl j =>
      change MemLp (fun z : Fin n → ℝ => σ⁻¹ * ∑ i : Fin n, X i j * z i) 2 P_pi
      exact (memLp_finsetSum Finset.univ fun i _ => (hZ_L2 i).const_mul (X i j)).const_mul σ⁻¹
    | inr u =>
      change MemLp (fun z : Fin n → ℝ => (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1)) 2 P_pi
      exact (memLp_finsetSum Finset.univ fun i _ => hZ2m1_L2 i).const_mul (2 * σ ^ 2)⁻¹
  have hSpi_L2 : MemLp S_pi 2 P_pi := by
    let emb : (Fin k ⊕ Fin 1) → ℝ →L[ℝ] EuclideanSpace ℝ (Fin k ⊕ Fin 1) :=
      fun m => (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single m 1)
    have hdec : S_pi = fun z => ∑ m : Fin k ⊕ Fin 1, emb m (S_pi z m) := by
      ext z m
      have hsum : (∑ m' : Fin k ⊕ Fin 1, emb m' (S_pi z m')) m =
          ∑ m' : Fin k ⊕ Fin 1, (if m = m' then S_pi z m' else 0) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun m' _ => ?_
        simp [emb]
      rw [hsum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ m)]
    rw [hdec]
    exact memLp_finsetSum Finset.univ fun m _ =>
      ContinuousLinearMap.comp_memLp' (emb m) (hSpi_coord_L2 m)
  have hS_aem : AEMeasurable (fun ω => normScore X β (σ ^ 2) (Y ω)) P :=
    (hg_cont.measurable.comp_aemeasurable he.aemeasurable).congr
      (ae_of_all _ fun ω => congrFun hS_comp.symm ω)
  have hS_L2 : MemLp (fun ω => normScore X β (σ ^ 2) (Y ω)) 2 P := by
    have hid_L2 : MemLp (id : EuclideanSpace ℝ (Fin k ⊕ Fin 1) → _) 2 (P_pi.map S_pi) :=
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hSpi_L2.aemeasurable).mpr hSpi_L2
    rw [← hmap_S] at hid_L2
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hS_aem).mp hid_L2
  have hZi_mean : ∀ i : Fin n, ∫ z, z i ∂P_pi = 0 := fun i =>
    (eval_pi_integral i measurable_id).trans integral_id_gaussianReal
  have hZ2m1_mean : ∀ i : Fin n, ∫ z, (z i ^ 2 - 1) ∂P_pi = 0 := fun i => by
    change ∫ z : Fin n → ℝ, (fun x : ℝ => x ^ 2 - 1) (z i) ∂Measure.pi (fun _ => gaussianReal 0 1) = 0
    have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [eval_pi_integral i (g := fun x => x ^ 2 - 1) (by fun_prop),
      integral_sub hi2 (integrable_const 1)]
    have hsq1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa [Nat.doubleFactorial] using Hansen_PSE.Ch05.theorem_5_6 1
    rw [hsq1, integral_const]
    simp
  have hSpi_mean : ∀ m : Fin k ⊕ Fin 1, ∫ z, S_pi z m ∂P_pi = 0 := by
    intro m
    cases m with
    | inl j =>
      change ∫ z : Fin n → ℝ, σ⁻¹ * ∑ i : Fin n, X i j * z i ∂P_pi = 0
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
        ((hZ_L2 i).const_mul (X i j)).integrable one_le_two]
      have hin : ∀ i : Fin n, ∫ z : Fin n → ℝ, X i j * z i ∂P_pi = 0 := fun i => by
        rw [integral_const_mul, hZi_mean i, mul_zero]
      rw [Finset.sum_eq_zero fun i _ => hin i, mul_zero]
    | inr u =>
      change ∫ z : Fin n → ℝ, (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1) ∂P_pi = 0
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
        (hZ2m1_L2 i).integrable one_le_two]
      simp_rw [hZ2m1_mean, Finset.sum_const_zero, mul_zero]
  have hS_mean : ∀ m : Fin k ⊕ Fin 1, ∫ ω, normScore X β (σ ^ 2) (Y ω) m ∂P = 0 := by
    intro m
    let proj : EuclideanSpace ℝ (Fin k ⊕ Fin 1) → ℝ := fun v => v m
    have hproj : Measurable proj := (PiLp.continuous_apply 2 _ m).measurable
    have h1 := integral_map hS_aem hproj.aestronglyMeasurable
    have h2 := integral_map hSpi_L2.aemeasurable hproj.aestronglyMeasurable
    rw [hmap_S] at h1
    exact h1.symm.trans (h2.trans (hSpi_mean m))
  refine ⟨hS_L2, hS_mean, ?_⟩
  ext m₁ m₂
  have hcov_eq : covMat (fun ω => normScore X β (σ ^ 2) (Y ω)) P m₁ m₂ =
      cov[fun z => S_pi z m₁, fun z => S_pi z m₂; P_pi] := by
    let p1 : EuclideanSpace ℝ (Fin k ⊕ Fin 1) → ℝ := fun v => v m₁
    let p2 : EuclideanSpace ℝ (Fin k ⊕ Fin 1) → ℝ := fun v => v m₂
    have hp1 : Measurable p1 := (PiLp.continuous_apply 2 _ m₁).measurable
    have hp2 : Measurable p2 := (PiLp.continuous_apply 2 _ m₂).measurable
    dsimp [covMat]
    have hc1 := covariance_map (μ := P) hp1.aestronglyMeasurable hp2.aestronglyMeasurable hS_aem
    have hc2 := covariance_map (μ := P_pi) hp1.aestronglyMeasurable hp2.aestronglyMeasurable
      hSpi_L2.aemeasurable
    rw [hmap_S] at hc1
    exact hc1.symm.trans hc2
  rw [hcov_eq]
  have hcov_zz : ∀ i₁ i₂ : Fin n,
      cov[Z_coord i₁, Z_coord i₂; P_pi] = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    by_cases hij : i₁ = i₂
    · subst hij
      rw [ite_eq_left rfl, covariance_eq_sub (hZ_L2 i₁) (hZ_L2 i₁),
        hZi_mean i₁, mul_zero, sub_zero]
      have h1 := eval_pi_integral i₁ (g := fun x => x * x) (by fun_prop)
      have hm2 : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
        simpa [sq, Nat.doubleFactorial] using Hansen_PSE.Ch05.theorem_5_6 1
      exact h1.trans hm2
    · rw [ite_eq_right hij]
      exact (hZ_indep.indepFun hij).covariance_eq_zero (hZ_L2 i₁) (hZ_L2 i₂)
  have hodd3 : ∫ x : ℝ, x * (x ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
    have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hneg_int : ∫ x : ℝ, x * (x ^ 2 - 1) ∂(gaussianReal 0 1) =
        -(∫ x : ℝ, x * (x ^ 2 - 1) ∂(gaussianReal 0 1)) := by
      have hm := integral_map (μ := gaussianReal 0 1)
        (f := fun x : ℝ => x * (x ^ 2 - 1)) measurable_neg.aemeasurable
        (by fun_prop : Measurable fun x : ℝ => x * (x ^ 2 - 1)).aestronglyMeasurable
      rw [hsym] at hm
      have hrew : (fun x : ℝ => (-x) * ((-x) ^ 2 - 1)) = fun x => -(x * (x ^ 2 - 1)) := by
        ext x; ring
      exact hm.trans (by rw [hrew, integral_neg])
    linarith
  have hcov_z_z2 : ∀ i₁ i₂ : Fin n,
      cov[Z_coord i₁, fun z => z i₂ ^ 2 - 1; P_pi] = 0 := by
    intro i₁ i₂
    by_cases hij : i₁ = i₂
    · subst hij
      rw [covariance_eq_sub (hZ_L2 i₁) (hZ2m1_L2 i₁), hZi_mean i₁, zero_mul, sub_zero]
      exact (eval_pi_integral i₁ (g := fun x => x * (x ^ 2 - 1)) (by fun_prop)).trans hodd3
    · have hind : IndepFun (Z_coord i₁) (fun z => z i₂ ^ 2 - 1) P_pi :=
        (hZ_indep.indepFun hij).comp measurable_id ((measurable_id.pow_const 2).sub measurable_const)
      exact hind.covariance_eq_zero (hZ_L2 i₁) (hZ2m1_L2 i₂)
  have hcov_z2_z2 : ∀ i₁ i₂ : Fin n,
      cov[fun z => z i₁ ^ 2 - 1, fun z => z i₂ ^ 2 - 1; P_pi] = if i₁ = i₂ then 2 else 0 := by
    intro i₁ i₂
    by_cases hij : i₁ = i₂
    · subst hij
      rw [ite_eq_left rfl, covariance_eq_sub (hZ2m1_L2 i₁) (hZ2m1_L2 i₁),
        hZ2m1_mean i₁, zero_mul, sub_zero]
      change ∫ z : Fin n → ℝ, (fun x : ℝ => (x ^ 2 - 1) * (x ^ 2 - 1)) (z i₁)
        ∂Measure.pi (fun _ => gaussianReal 0 1) = 2
      rw [eval_pi_integral i₁ (g := fun x => (x ^ 2 - 1) * (x ^ 2 - 1)) (by fun_prop)]
      have h4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) :=
        Integrable.mono' ((memLp_id_gaussianReal (4 : ℝ≥0)).integrable_norm_pow (by norm_num))
          (by fun_prop) (ae_of_all _ fun x => by
            simp only [id_eq, Real.norm_eq_abs]
            have : (x ^ 2) ^ 2 = |x| ^ 4 := by
              calc (x ^ 2) ^ 2 = (|x| ^ 2) ^ 2 := by rw [sq_abs]
                _ = |x| ^ 4 := by ring
            rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 4), show x ^ 4 = (x ^ 2) ^ 2 by ring, this])
      have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      have hexp : (fun x : ℝ => (x ^ 2 - 1) * (x ^ 2 - 1)) =
          fun x => (x ^ 4 - 2 * x ^ 2) + 1 := by ext x; ring
      have h42 : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) (gaussianReal 0 1) :=
        h4.sub (h2.const_mul 2)
      rw [hexp, integral_add h42 (integrable_const 1),
        integral_sub h4 (h2.const_mul 2), integral_const_mul]
      have hm4 := Hansen_PSE.Ch05.theorem_5_6 2
      have hm2 := Hansen_PSE.Ch05.theorem_5_6 1
      simp only [Nat.mul_one] at hm2
      change (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = ↑(3‼) at hm4
      rw [hm4, hm2]
      norm_num [Nat.doubleFactorial]
    · rw [ite_eq_right hij]
      have hind : IndepFun (fun z : Fin n → ℝ => z i₁ ^ 2 - 1) (fun z => z i₂ ^ 2 - 1) P_pi :=
        (hZ_indep.indepFun hij).comp ((measurable_id.pow_const 2).sub measurable_const)
          ((measurable_id.pow_const 2).sub measurable_const)
      exact hind.covariance_eq_zero (hZ2m1_L2 i₁) (hZ2m1_L2 i₂)
  cases m₁ with
  | inl j₁ =>
    cases m₂ with
    | inl j₂ =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul]
      change cov[fun z : Fin n → ℝ => σ⁻¹ * ∑ i : Fin n, X i j₁ * z i,
          fun z : Fin n → ℝ => σ⁻¹ * ∑ i : Fin n, X i j₂ * z i; P_pi] = _
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_fun_sum_fun_sum (fun i => (hZ_L2 i).const_mul (X i j₁))
          (fun i => (hZ_L2 i).const_mul (X i j₂))]
      have hsum : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          cov[fun z : Fin n → ℝ => X i₁ j₁ * z i₁, fun z => X i₂ j₂ * z i₂; P_pi]) =
          ∑ i : Fin n, X i j₁ * X i j₂ := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₁]
        · rw [covariance_const_mul_left, covariance_const_mul_right, hcov_zz i₁ i₁,
            ite_eq_left rfl, mul_one]
        · intro i₂ _ hne
          rw [covariance_const_mul_left, covariance_const_mul_right, hcov_zz i₁ i₂,
            ite_eq_right hne.symm, mul_zero, mul_zero]
        · intro hi; exact False.elim (hi (Finset.mem_univ i₁))
      rw [hsum]
      field_simp [hσ.ne']
    | inr u₂ =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      change cov[fun z : Fin n → ℝ => σ⁻¹ * ∑ i : Fin n, X i j₁ * z i,
          fun z : Fin n → ℝ => (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1); P_pi] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_fun_sum_fun_sum (fun i => (hZ_L2 i).const_mul (X i j₁)) hZ2m1_L2]
      have h0 : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          cov[fun z : Fin n → ℝ => X i₁ j₁ * z i₁, fun z => z i₂ ^ 2 - 1; P_pi]) = 0 := by
        refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => ?_
        rw [covariance_const_mul_left, hcov_z_z2 i₁ i₂, mul_zero]
      rw [h0, mul_zero, mul_zero]
  | inr u₁ =>
    cases m₂ with
    | inl j₂ =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [covariance_comm]
      change cov[fun z : Fin n → ℝ => σ⁻¹ * ∑ i : Fin n, X i j₂ * z i,
          fun z : Fin n → ℝ => (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1); P_pi] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_fun_sum_fun_sum (fun i => (hZ_L2 i).const_mul (X i j₂)) hZ2m1_L2]
      have h0 : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          cov[fun z : Fin n → ℝ => X i₁ j₂ * z i₁, fun z => z i₂ ^ 2 - 1; P_pi]) = 0 := by
        refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => ?_
        rw [covariance_const_mul_left, hcov_z_z2 i₁ i₂, mul_zero]
      rw [h0, mul_zero, mul_zero]
    | inr u₂ =>
      simp only [Matrix.fromBlocks_apply₂₂, of_apply]
      change cov[fun z : Fin n → ℝ => (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1),
          fun z : Fin n → ℝ => (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (z i ^ 2 - 1); P_pi] =
        (n : ℝ) / (2 * σ ^ 4)
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_fun_sum_fun_sum hZ2m1_L2 hZ2m1_L2]
      have hsum : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          cov[fun z : Fin n → ℝ => z i₁ ^ 2 - 1, fun z => z i₂ ^ 2 - 1; P_pi]) = 2 * (n : ℝ) := by
        have hin : ∀ i₁ : Fin n, (∑ i₂ : Fin n,
            cov[fun z : Fin n → ℝ => z i₁ ^ 2 - 1, fun z => z i₂ ^ 2 - 1; P_pi]) = 2 := by
          intro i₁
          rw [Finset.sum_eq_single i₁, hcov_z2_z2 i₁ i₁, ite_eq_left rfl]
          · intro i₂ _ hne; rw [hcov_z2_z2 i₁ i₂, ite_eq_right hne.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ i₁))
        simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rw [hsum]
      field_simp [hσ.ne']

private def normalRegPDF {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (β : Fin k → ℝ) (v : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) *
    Real.exp (-‖y - WithLp.toLp 2 (X *ᵥ β)‖ ^ 2 / (2 * v))

private lemma normalRegLaw_eq_withDensity {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (β : Fin k → ℝ) {v : ℝ} (hv : 0 < v) :
    multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (v • 1) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun y => ENNReal.ofReal (normalRegPDF X β v y)) := by
  let S : Matrix (Fin n) (Fin n) ℝ := v • 1
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    · simp only [S, star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      exact mul_pos hv (Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩)
  have hS_det : S.det ^ (-(1 : ℝ) / 2) = v ^ (-(n : ℝ) / 2) := by
    dsimp [S]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← Real.rpow_natCast v n, ← Real.rpow_mul hv.le]
    congr 1; ring
  have hS_inv : S⁻¹ = v⁻¹ • 1 := by
    have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
    have hmul : S * (v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      ext i j; simp [S, Matrix.mul_apply, Matrix.one_apply, mul_inv_cancel₀ hv.ne']
    calc
      S⁻¹ = S⁻¹ * (S * (v⁻¹ • 1)) := by rw [hmul, Matrix.mul_one]
      _ = (S⁻¹ * S) * (v⁻¹ • 1) := (Matrix.mul_assoc _ _ _).symm
      _ = v⁻¹ • 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hdens_eq : (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-((x - WithLp.toLp 2 (X *ᵥ β)).ofLp ⬝ᵥ
          S⁻¹ *ᵥ (x - WithLp.toLp 2 (X *ᵥ β)).ofLp) / 2))) =
      fun y => ENNReal.ofReal (normalRegPDF X β v y) := by
    funext y
    rw [hS_det, hS_inv]
    set d := y - WithLp.toLp 2 (X *ᵥ β)
    have hdot : d.ofLp ⬝ᵥ ((v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ d.ofLp) = v⁻¹ * ‖d‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [hdot]
    unfold normalRegPDF
    congr 1; congr 1; congr 1
    ring
  rw [Hansen_PSE.Ch05.theorem_5_11 (WithLp.toLp 2 (X *ᵥ β)) hS_pd, hdens_eq]

private theorem crlb_core {n k : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin k) ℝ)
    (hX_inv : IsUnit (Xᵀ * X).det)
    (β₀ : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {θ_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin 1)}
    (hθ_meas : Measurable θ_tilde)
    (hθ_L2 : MemLp θ_tilde 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)))
    (h_unbiased : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2),
      ∀ m : Fin k ⊕ Fin 1,
        ∫ y, θ_tilde y m ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) =
          Sum.elim p.1 (fun _ => p.2) m) :
    let P₀ := multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)
    let B_crlb : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (σ ^ 2 • (Xᵀ * X)⁻¹) 0 0
        (Matrix.of fun (_ _ : Fin 1) => 2 * σ ^ 4 / (n : ℝ))
    (covMat θ_tilde P₀ - B_crlb).PosSemidef := by
  intro P₀ B_crlb
  set v₀ : ℝ := σ ^ 2
  have hv₀ : 0 < v₀ := sq_pos_of_pos hσ
  set μ₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
  let e₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => y - μ₀
  have he₀_law : HasLaw e₀ (multivariateGaussian 0 (σ ^ 2 • 1)) P₀ := by
    have hm := Hansen_PSE.Ch05.theorem_5_15 (-μ₀) (1 : Matrix (Fin n) (Fin n) ℝ) μ₀
      (Matrix.PosSemidef.one.smul (sq_nonneg σ))
    have hclm : ProbabilityTheory.matrixToEuclideanCLMRect (1 : Matrix (Fin n) (Fin n) ℝ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      ext x i; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    have hcov1 : (1 : Matrix (Fin n) (Fin n) ℝ) * (σ ^ 2 • 1) *
        (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = σ ^ 2 • 1 := by simp
    rw [hclm, ContinuousLinearMap.id_apply, neg_add_cancel, hcov1] at hm
    simp only [ContinuousLinearMap.id_apply] at hm
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) => -μ₀ + x) = e₀ := by
      ext x i; simp [e₀]; ring
    rw [hfn] at hm
    exact ⟨(continuous_id.sub continuous_const).measurable.aemeasurable, hm⟩
  have hY_id : ∀ y : EuclideanSpace ℝ (Fin n), y.ofLp = X *ᵥ β₀ + (e₀ y).ofLp := by
    intro y; ext i; simp [e₀, μ₀]
  obtain ⟨hS_L2, hS_mean, hS_cov⟩ := info_matrix_core X β₀ hσ he₀_law hY_id
  -- Integral wrt normalRegLaw as Lebesgue integral against normalRegPDF
  have hint_pdf : ∀ (β : Fin k → ℝ) {v : ℝ} (hv : 0 < v) (m : Fin k ⊕ Fin 1),
      ∫ y, θ_tilde y m ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (v • 1)) =
        ∫ y, θ_tilde y m * normalRegPDF X β v y := by
    intro β v hv m
    have hpdf_m : Measurable (fun y => ENNReal.ofReal (normalRegPDF X β v y)) := by
      unfold normalRegPDF; fun_prop
    have hpdf_nn : ∀ y, 0 ≤ normalRegPDF X β v y := fun y => by unfold normalRegPDF; positivity
    rw [normalRegLaw_eq_withDensity X β hv,
      integral_withDensity_eq_integral_toReal_smul hpdf_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpdf_nn y), smul_eq_mul, mul_comm]
  -- L2(volume) domination factors for parametric differentiation
  set c₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * v₀ ^ (-(n : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let g_tail : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => Real.exp (-5 * ‖e₀ y‖ ^ 2 / (16 * v₀))
  have hg_tail_pos : ∀ y, 0 < g_tail y := fun y => Real.exp_pos _
  let g_exp16 : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => Real.exp (-‖e₀ y‖ ^ 2 / (16 * v₀))
  have hg16_L2 : MemLp g_exp16 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [memLp_two_iff_integrable_sq (by dsimp [g_exp16, e₀]; fun_prop)]
    set c₄ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * (4 * v₀) ^ (-(n : ℝ) / 2)
    have hc₄_pos : 0 < c₄ := by dsimp [c₄]; positivity
    have hprob4 : IsProbabilityMeasure
        (multivariateGaussian μ₀ ((4 * v₀) • (1 : Matrix (Fin n) (Fin n) ℝ))) := inferInstance
    have hl1 : ∫⁻ y, ENNReal.ofReal (normalRegPDF X β₀ (4 * v₀) y) = 1 := by
      have hu := measure_univ (μ := multivariateGaussian μ₀ ((4 * v₀) • 1))
      rwa [normalRegLaw_eq_withDensity X β₀ (by positivity),
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    have hpdf4_int : Integrable (normalRegPDF X β₀ (4 * v₀)) volume := by
      refine ⟨(by unfold normalRegPDF; fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (∫⁻ y, ‖normalRegPDF X β₀ (4 * v₀) y‖ₑ) =
          ∫⁻ y, ENNReal.ofReal (normalRegPDF X β₀ (4 * v₀) y) :=
        lintegral_congr fun y => Real.enorm_eq_ofReal (by unfold normalRegPDF; positivity)
      rw [hcongr, hl1]
      exact ENNReal.one_lt_top
    refine (hpdf4_int.const_mul c₄⁻¹).congr (ae_of_all _ fun y => ?_)
    dsimp only [Pi.mul_apply, g_exp16, normalRegPDF, e₀, μ₀]
    rw [sq (Real.exp _), ← Real.exp_add, inv_mul_cancel_left₀ hc₄_pos.ne']
    congr 1; field_simp [hv₀.ne']; ring
  have hθ_sqrt_L2 : ∀ a : Fin k ⊕ Fin 1,
      MemLp (fun y : EuclideanSpace ℝ (Fin n) =>
        (|(θ_tilde y).ofLp a| : ℝ) * Real.sqrt (normalRegPDF X β₀ v₀ y)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    intro a
    have hθa_meas : @Measurable (EuclideanSpace ℝ (Fin n)) ℝ
        measureSpaceOfInnerProductSpace.toMeasurableSpace _ (fun y => (θ_tilde y).ofLp a) :=
      (PiLp.continuous_apply 2 _ a).measurable.comp hθ_meas
    have hθa_abs_m : @Measurable (EuclideanSpace ℝ (Fin n)) ℝ
        measureSpaceOfInnerProductSpace.toMeasurableSpace _ (fun y => |(θ_tilde y).ofLp a|) :=
      continuous_abs.measurable.comp hθa_meas
    have hpdf0_meas : Measurable (normalRegPDF X β₀ v₀) := by unfold normalRegPDF; fun_prop
    have hpdf0_nn : ∀ y, 0 ≤ normalRegPDF X β₀ v₀ y := fun y => by unfold normalRegPDF; positivity
    have hprod_aem : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) =>
          (|(θ_tilde y).ofLp a| : ℝ) * Real.sqrt (normalRegPDF X β₀ v₀ y))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      (hθa_abs_m.mul hpdf0_meas.sqrt).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hprod_aem]
    refine ⟨(hprod_aem.pow 2), ?_⟩
    rw [HasFiniteIntegral]
    have hθa_sq : Integrable (fun y => (θ_tilde y a) ^ 2) P₀ := (hθ_L2.eval_piLp a).integrable_sq
    have hcongr : (∫⁻ y, ‖(|θ_tilde y a| * Real.sqrt (normalRegPDF X β₀ v₀ y)) ^ 2‖ₑ) =
        ∫⁻ y, ((fun x => ENNReal.ofReal (normalRegPDF X β₀ v₀ x)) *
          fun x => ENNReal.ofReal ((θ_tilde x a) ^ 2)) y := by
      refine lintegral_congr fun y => ?_
      dsimp only [Pi.mul_apply]
      rw [mul_pow, sq_abs, Real.sq_sqrt (hpdf0_nn y),
        Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg _) (hpdf0_nn y)),
        mul_comm ((θ_tilde y a) ^ 2), ENNReal.ofReal_mul (hpdf0_nn y)]
    rw [hcongr, ← lintegral_withDensity_eq_lintegral_mul volume hpdf0_meas.ennreal_ofReal
      ((hθa_meas.pow_const 2).ennreal_ofReal), ← normalRegLaw_eq_withDensity X β₀ hv₀]
    refine (lintegral_congr fun y => ?_).trans_lt hθa_sq.2
    exact (Real.enorm_eq_ofReal (sq_nonneg _)).symm
  have henv_int : ∀ a : Fin k ⊕ Fin 1,
      Integrable (fun y => |θ_tilde y a| * g_tail y) volume := by
    intro a
    have hprod_int : Integrable
        (fun y => (|θ_tilde y a| * Real.sqrt (normalRegPDF X β₀ v₀ y)) * g_exp16 y) volume :=
      (hθ_sqrt_L2 a).integrable_mul hg16_L2
    refine (hprod_int.const_mul ((Real.sqrt c₀)⁻¹)).congr (ae_of_all _ fun y => ?_)
    have hsqrt_pdf : Real.sqrt (normalRegPDF X β₀ v₀ y) =
        Real.sqrt c₀ * Real.exp (-‖e₀ y‖ ^ 2 / (4 * v₀)) := by
      dsimp [normalRegPDF, c₀, e₀, μ₀]
      rw [Real.sqrt_mul hc₀_pos.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
      congr 2; ring
    dsimp [g_tail, g_exp16]
    simp only [hsqrt_pdf]
    have hexp_sum : Real.exp (-‖e₀ y‖ ^ 2 / (4 * v₀)) * Real.exp (-‖e₀ y‖ ^ 2 / (16 * v₀)) =
        Real.exp (-5 * ‖e₀ y‖ ^ 2 / (16 * v₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsc_ne : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.mpr hc₀_pos).ne'
    calc
      (Real.sqrt c₀)⁻¹ * ((|θ_tilde y a| * (Real.sqrt c₀ * Real.exp (-‖e₀ y‖ ^ 2 / (4 * v₀)))) *
          Real.exp (-‖e₀ y‖ ^ 2 / (16 * v₀)))
        = |θ_tilde y a| * ((Real.sqrt c₀)⁻¹ * Real.sqrt c₀) *
            (Real.exp (-‖e₀ y‖ ^ 2 / (4 * v₀)) * Real.exp (-‖e₀ y‖ ^ 2 / (16 * v₀))) := by ring
      _ = |θ_tilde y a| * Real.exp (-5 * ‖e₀ y‖ ^ 2 / (16 * v₀)) := by
          rw [inv_mul_cancel₀ hsc_ne, mul_one, hexp_sum]
  have hF0_int : ∀ a : Fin k ⊕ Fin 1,
      Integrable (fun y => θ_tilde y a * normalRegPDF X β₀ v₀ y) volume := by
    intro a
    have hθa_m : Measurable (fun y => θ_tilde y a) :=
      (PiLp.continuous_apply 2 _ a).measurable.comp hθ_meas
    refine Integrable.mono' ((henv_int a).const_mul c₀)
      (hθa_m.mul (by unfold normalRegPDF; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have hpdf0_pos : 0 < normalRegPDF X β₀ v₀ y := by unfold normalRegPDF; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpdf0_pos]
    have hexp_le : Real.exp (-‖e₀ y‖ ^ 2 / (2 * v₀)) ≤ g_tail y := by
      dsimp [g_tail]
      refine Real.exp_le_exp.mpr ?_
      have h58 : 5 * ‖e₀ y‖ ^ 2 / (16 * v₀) ≤ ‖e₀ y‖ ^ 2 / (2 * v₀) := by
        have h1 : 5 * ‖e₀ y‖ ^ 2 / (16 * v₀) ≤ 8 * ‖e₀ y‖ ^ 2 / (16 * v₀) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖e₀ y‖]) (by positivity)
        exact h1.trans_eq (by field_simp [hv₀.ne']; ring)
      have hrew1 : -‖e₀ y‖ ^ 2 / (2 * v₀) = -(‖e₀ y‖ ^ 2 / (2 * v₀)) := neg_div _ _
      have hrew2 : -5 * ‖e₀ y‖ ^ 2 / (16 * v₀) = -(5 * ‖e₀ y‖ ^ 2 / (16 * v₀)) := by ring
      rw [hrew1, hrew2]
      exact neg_le_neg h58
    calc
      |(θ_tilde y).ofLp a| * normalRegPDF X β₀ v₀ y
        = c₀ * (|(θ_tilde y).ofLp a| * Real.exp (-‖e₀ y‖ ^ 2 / (2 * v₀))) := by
            dsimp [normalRegPDF, c₀, e₀, μ₀]; ring
      _ ≤ c₀ * (|(θ_tilde y).ofLp a| * g_tail y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) hc₀_pos.le
  -- Cross-covariance identity `cov[θ_tilde_a, normScore_m; P₀] = δ_{a, m}`
  have hcov_θS : ∀ (a m : Fin k ⊕ Fin 1),
      cov[fun y => θ_tilde y a, fun y => normScore X β₀ v₀ y.ofLp m; P₀] =
        if a = m then 1 else 0 := by
    intro a m
    have hθa_m : Measurable (fun y => θ_tilde y a) :=
      (PiLp.continuous_apply 2 _ a).measurable.comp hθ_meas
    rw [covariance_eq_sub (hθ_L2.eval_piLp a) (hS_L2.eval_piLp m), hS_mean m, mul_zero, sub_zero]
    have hint_prod_eq : ∫ y,
        ((fun x : EuclideanSpace ℝ (Fin n) => θ_tilde x a) *
          fun x : EuclideanSpace ℝ (Fin n) => normScore X β₀ v₀ x.ofLp m) y ∂P₀ =
        ∫ y, θ_tilde y a * normalRegPDF X β₀ v₀ y * normScore X β₀ v₀ y.ofLp m := by
      have hpdf_m : Measurable (fun y => ENNReal.ofReal (normalRegPDF X β₀ v₀ y)) := by
        unfold normalRegPDF; fun_prop
      have hpdf_nn : ∀ y, 0 ≤ normalRegPDF X β₀ v₀ y := fun y => by unfold normalRegPDF; positivity
      change ∫ y, ((fun x : EuclideanSpace ℝ (Fin n) => θ_tilde x a) *
        fun x : EuclideanSpace ℝ (Fin n) => normScore X β₀ v₀ x.ofLp m) y
        ∂(multivariateGaussian μ₀ (v₀ • 1)) = _
      rw [normalRegLaw_eq_withDensity X β₀ hv₀,
        integral_withDensity_eq_integral_toReal_smul hpdf_m
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [Pi.mul_apply]
      rw [ENNReal.toReal_ofReal (hpdf_nn y), smul_eq_mul]
      ring
    rw [hint_prod_eq]
    cases m with
    | inl j =>
      let x_j : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => X i j)
      let β_curve : ℝ → (Fin k → ℝ) := fun t => β₀ + t • Pi.single j (1 : ℝ)
      let F₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun t y => θ_tilde y a * normalRegPDF X (β_curve t) v₀ y
      let F₁' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun t y => θ_tilde y a * normalRegPDF X (β_curve t) v₀ y *
          ((⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2) / v₀)
      set K₁ : ℝ := c₀ * Real.exp (3 * ‖x_j‖ ^ 2 / (2 * v₀)) *
        ((1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (2 * (1 + 4 * σ)) / v₀)
      have hβ_sub : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
          y - WithLp.toLp 2 (X *ᵥ β_curve t) = e₀ y - t • x_j := by
        intro t y; ext i
        simp [β_curve, e₀, μ₀, x_j, Matrix.mulVec_add, Matrix.mulVec_smul, sub_add_eq_sub_sub]
      have hnorm_sub : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
          ‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 =
            ‖e₀ y‖ ^ 2 - 2 * t * ⟪e₀ y, x_j⟫ + t ^ 2 * ‖x_j‖ ^ 2 := by
        intro t y
        rw [hβ_sub t y, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      have hF₁_diff : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F₁ · y) (F₁' t y) t := by
        refine ae_of_all _ fun y t _ => ?_
        have hq : HasDerivAt
            (fun s : ℝ => -(‖e₀ y‖ ^ 2 - 2 * s * ⟪e₀ y, x_j⟫ + s ^ 2 * ‖x_j‖ ^ 2) / (2 * v₀))
            ((⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2) / v₀) t := by
          have hp1 : HasDerivAt (fun s : ℝ => 2 * s * ⟪e₀ y, x_j⟫) (2 * ⟪e₀ y, x_j⟫) t := by
            simpa [mul_assoc] using ((hasDerivAt_id t).const_mul 2).mul_const ⟪e₀ y, x_j⟫
          have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 * ‖x_j‖ ^ 2) (2 * t * ‖x_j‖ ^ 2) t := by
            simpa using (hasDerivAt_pow 2 t).mul_const (‖x_j‖ ^ 2)
          have hp3 : HasDerivAt
              (fun s : ℝ => ‖e₀ y‖ ^ 2 - 2 * s * ⟪e₀ y, x_j⟫ + s ^ 2 * ‖x_j‖ ^ 2)
              (0 - 2 * ⟪e₀ y, x_j⟫ + 2 * t * ‖x_j‖ ^ 2) t :=
            ((hasDerivAt_const t (‖e₀ y‖ ^ 2)).sub hp1).add hp2
          convert (hp3.neg).div_const (2 * v₀) using 1
          field_simp [hv₀.ne']; ring
        have hexp_d := (hq.exp.const_mul (θ_tilde y a * c₀))
        have hfn_eq : (fun s : ℝ => F₁ s y) =
            fun s => (θ_tilde y a * c₀) *
              Real.exp (-(‖e₀ y‖ ^ 2 - 2 * s * ⟪e₀ y, x_j⟫ + s ^ 2 * ‖x_j‖ ^ 2) / (2 * v₀)) := by
          ext s; dsimp [F₁, normalRegPDF, c₀]; rw [hnorm_sub s y]; ring
        rw [hfn_eq]
        refine hexp_d.congr_deriv ?_
        dsimp [F₁', normalRegPDF, c₀]; rw [hnorm_sub t y]; ring
      have hF₁_bnd : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F₁' t y‖ ≤ K₁ * (|θ_tilde y a| * g_tail y) := by
        refine ae_of_all _ fun y t ht => ?_
        have ht_abs : |t| < 1 := by simpa [Metric.mem_ball] using ht
        have ht_sq : t ^ 2 ≤ 1 := by nlinarith [abs_lt.mp ht_abs]
        have hcs : |⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2| ≤
            (1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (1 + ‖e₀ y‖) := by
          have h1 : |⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2| ≤ |⟪e₀ y, x_j⟫| + |t * ‖x_j‖ ^ 2| :=
            abs_sub _ _
          have h2 : |⟪e₀ y, x_j⟫| ≤ ‖e₀ y‖ * ‖x_j‖ := abs_real_inner_le_norm _ _
          have h3 : |t * ‖x_j‖ ^ 2| ≤ ‖x_j‖ ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x_j‖)]
            exact mul_le_of_le_one_left (sq_nonneg _) ht_abs.le
          have h4 : ‖e₀ y‖ * ‖x_j‖ + ‖x_j‖ ^ 2 ≤ (1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (1 + ‖e₀ y‖) := by
            nlinarith [norm_nonneg (e₀ y), norm_nonneg x_j, sq_nonneg ‖x_j‖,
              mul_nonneg (sq_nonneg ‖x_j‖) (norm_nonneg (e₀ y))]
          linarith
        set u : ℝ := ‖e₀ y‖ / (4 * σ)
        have hu_nn : 0 ≤ u := by positivity
        have hlin_exp : 1 + ‖e₀ y‖ ≤ (2 * (1 + 4 * σ)) * Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) := by
          have he_eq : ‖e₀ y‖ = 4 * σ * u := by dsimp [u]; field_simp [hσ.ne']
          have hu_sq : u ^ 2 = ‖e₀ y‖ ^ 2 / (16 * v₀) := by
            dsimp [u, v₀]; field_simp [hσ.ne']; ring
          have hu_le : 1 + 4 * σ * u ≤ (2 * (1 + 4 * σ)) * (u ^ 2 + 1) := by
            nlinarith [sq_nonneg (u - 1), hσ.le, sq_nonneg u]
          calc
            1 + ‖e₀ y‖ = 1 + 4 * σ * u := by rw [he_eq]
            _ ≤ (2 * (1 + 4 * σ)) * (u ^ 2 + 1) := hu_le
            _ ≤ (2 * (1 + 4 * σ)) * Real.exp (u ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u ^ 2)) (by positivity)
            _ = (2 * (1 + 4 * σ)) * Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) := by rw [hu_sq]
        have hquad_lb : (3 / 4 : ℝ) * ‖e₀ y‖ ^ 2 - 3 * ‖x_j‖ ^ 2 ≤
            ‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 := by
          rw [hnorm_sub t y]
          have hin : t * ⟪e₀ y, x_j⟫ ≤ |t| * (‖e₀ y‖ * ‖x_j‖) := by
            calc
              t * ⟪e₀ y, x_j⟫ ≤ |t * ⟪e₀ y, x_j⟫| := le_abs_self _
              _ = |t| * |⟪e₀ y, x_j⟫| := abs_mul _ _
              _ ≤ |t| * (‖e₀ y‖ * ‖x_j‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg t)
          have hsq0 : 0 ≤ ((1 / 2 : ℝ) * ‖e₀ y‖ - 2 * |t| * ‖x_j‖) ^ 2 := sq_nonneg _
          have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
          nlinarith [mul_le_mul_of_nonneg_right ht_sq (sq_nonneg ‖x_j‖)]
        have hexp_prod : Real.exp (-‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 / (2 * v₀)) *
            Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) ≤
            Real.exp (3 * ‖x_j‖ ^ 2 / (2 * v₀)) * g_tail y := by
          dsimp [g_tail]
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hdiv_le : -‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 / (2 * v₀) ≤
              -((3 / 4 : ℝ) * ‖e₀ y‖ ^ 2 - 3 * ‖x_j‖ ^ 2) / (2 * v₀) :=
            div_le_div_of_nonneg_right (neg_le_neg hquad_lb) (by positivity)
          have halg : -((3 / 4 : ℝ) * ‖e₀ y‖ ^ 2 - 3 * ‖x_j‖ ^ 2) / (2 * v₀) +
              ‖e₀ y‖ ^ 2 / (16 * v₀) =
              3 * ‖x_j‖ ^ 2 / (2 * v₀) + (-5 * ‖e₀ y‖ ^ 2 / (16 * v₀)) := by
            field_simp [hv₀.ne']; ring
          linarith
        rw [Real.norm_eq_abs]
        dsimp [F₁', normalRegPDF]
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hv₀,
          abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            v₀ ^ (-(n : ℝ) / 2) * Real.exp (-‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 / (2 * v₀)))]
        have hstep1 : |⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2| / v₀ ≤
            ((1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (2 * (1 + 4 * σ)) / v₀) *
              Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) := by
          have h12 : |⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2| ≤
              ((1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (2 * (1 + 4 * σ))) *
                Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) := by
            calc
              |⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2| ≤ (1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (1 + ‖e₀ y‖) := hcs
              _ ≤ (1 + ‖x_j‖ + ‖x_j‖ ^ 2) *
                    ((2 * (1 + 4 * σ)) * Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀))) :=
                  mul_le_mul_of_nonneg_left hlin_exp (by positivity)
              _ = ((1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (2 * (1 + 4 * σ))) *
                    Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) := by ring
          calc
            |⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2| / v₀
              ≤ (((1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (2 * (1 + 4 * σ))) *
                  Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀))) / v₀ :=
                div_le_div_of_nonneg_right h12 hv₀.le
            _ = ((1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (2 * (1 + 4 * σ)) / v₀) *
                  Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) := by ring
        set C_poly : ℝ := (1 + ‖x_j‖ + ‖x_j‖ ^ 2) * (2 * (1 + 4 * σ)) / v₀
        calc
          |θ_tilde y a| * (c₀ * Real.exp (-‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 / (2 * v₀))) *
              (|⟪e₀ y, x_j⟫ - t * ‖x_j‖ ^ 2| / v₀)
            ≤ |θ_tilde y a| *
                (c₀ * Real.exp (-‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 / (2 * v₀))) *
                (C_poly * Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀))) :=
              mul_le_mul_of_nonneg_left hstep1 (by positivity)
          _ = |θ_tilde y a| * c₀ * C_poly *
                (Real.exp (-‖y - WithLp.toLp 2 (X *ᵥ β_curve t)‖ ^ 2 / (2 * v₀)) *
                  Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀))) := by ring
          _ ≤ |θ_tilde y a| * c₀ * C_poly *
                (Real.exp (3 * ‖x_j‖ ^ 2 / (2 * v₀)) * g_tail y) :=
              mul_le_mul_of_nonneg_left hexp_prod (by positivity)
          _ = K₁ * (|θ_tilde y a| * g_tail y) := by dsimp [K₁, C_poly]; ring
      have hF₁_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F₁ t) volume :=
        Eventually.of_forall fun t =>
          (hθa_m.mul (by unfold normalRegPDF; fun_prop)).aestronglyMeasurable
      have hF₁0_eq : F₁ 0 = fun y => θ_tilde y a * normalRegPDF X β₀ v₀ y := by
        ext y; simp [F₁, β_curve]
      have hF₁'0_eq : F₁' 0 =
          fun y => θ_tilde y a * normalRegPDF X β₀ v₀ y * normScore X β₀ v₀ y.ofLp (Sum.inl j) := by
        ext y
        dsimp [F₁']
        rw [show β_curve 0 = β₀ by simp [β_curve], zero_mul, sub_zero]
        congr 1
        change ⟪e₀ y, x_j⟫ / v₀ = (v₀⁻¹ • (Xᵀ *ᵥ (y.ofLp - X *ᵥ β₀))) j
        simp only [e₀, μ₀, x_j, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          WithLp.ofLp_sub, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply, div_eq_inv_mul]
      have hF₁'0_meas : AEStronglyMeasurable (F₁' 0) volume := by
        rw [hF₁'0_eq]
        exact ((hθa_m.mul (by unfold normalRegPDF; fun_prop)).mul
          (((PiLp.continuous_apply 2 _ (Sum.inl j)).comp
            ((continuous_normScore X β₀ v₀).comp (PiLp.continuous_ofLp 2 _))).measurable)).aestronglyMeasurable
      obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF₁_meas (hF₁0_eq ▸ hF0_int a)
        hF₁'0_meas hF₁_bnd ((henv_int a).const_mul K₁) hF₁_diff
      have hcurve_cont : Continuous (fun t : ℝ => (β_curve t, v₀)) := by
        dsimp [β_curve]; fun_prop
      have hev : (fun t : ℝ => ∫ y, F₁ t y) =ᶠ[𝓝 0]
          fun t => Sum.elim (β_curve t) (fun _ => v₀) a := by
        have hpt0 : (β_curve 0, v₀) = (β₀, σ ^ 2) := by simp [β_curve, v₀]
        have hmem := hcurve_cont.continuousAt.eventually (hpt0 ▸ h_unbiased)
        filter_upwards [hmem] with t ht
        rw [← hint_pdf (β_curve t) hv₀ a]
        exact ht a
      have hd_rhs : HasDerivAt (fun t : ℝ => Sum.elim (β_curve t) (fun _ => v₀) a)
          (if a = Sum.inl j then 1 else 0) 0 := by
        cases a with
        | inl j' =>
          by_cases hjj : j' = j
          · subst hjj
            simp only [Sum.elim_inl, β_curve, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one, ite_true]
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (β₀ j')
          · have hne : (Sum.inl j' : Fin k ⊕ Fin 1) ≠ Sum.inl j := fun h => hjj (Sum.inl.inj h)
            simp only [Sum.elim_inl, β_curve, Pi.add_apply, Pi.smul_apply,
              Pi.single_eq_of_ne hjj, smul_eq_mul, mul_zero, add_zero, ite_eq_right hne]
            exact hasDerivAt_const 0 (β₀ j')
        | inr u =>
          simp only [Sum.elim_inr, reduceCtorEq, ite_false]
          exact hasDerivAt_const 0 v₀
      rw [← hF₁'0_eq]
      exact hd_int.unique (hd_rhs.congr_of_eventuallyEq hev)
    | inr u =>
      have hu0 : u = 0 := Subsingleton.elim u 0
      subst hu0
      let F₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun t y => θ_tilde y a * normalRegPDF X β₀ (v₀ + t) y
      let F₂' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun t y => θ_tilde y a * normalRegPDF X β₀ (v₀ + t) y *
          (-(n : ℝ) / (2 * (v₀ + t)) + ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2))
      set K₂ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((4 / 5 : ℝ) * v₀) ^ (-(n : ℝ) / 2) *
        (5 * (n : ℝ) / (8 * v₀) + 25 / (2 * v₀))
      have hrad : 0 < v₀ / 5 := by positivity
      have hF₂_diff : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ∀ t ∈ Metric.ball (0 : ℝ) (v₀ / 5), HasDerivAt (F₂ · y) (F₂' t y) t := by
        refine ae_of_all _ fun y t ht => ?_
        have ht_abs : |t| < v₀ / 5 := by simpa [Metric.mem_ball] using ht
        have hvt_pos : 0 < v₀ + t := by linarith [(abs_lt.mp ht_abs).1]
        have hvt : HasDerivAt (fun s : ℝ => v₀ + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add v₀
        have hrpow_d : HasDerivAt (fun s : ℝ => (v₀ + s) ^ (-(n : ℝ) / 2))
            ((-(n : ℝ) / 2) * (v₀ + t) ^ (-(n : ℝ) / 2 - 1)) t := by
          simpa using hvt.rpow_const (Or.inl hvt_pos.ne')
        have hexp_arg : HasDerivAt (fun s : ℝ => -‖e₀ y‖ ^ 2 / (2 * (v₀ + s)))
            (‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2)) t := by
          have hden : HasDerivAt (fun s : ℝ => 2 * (v₀ + s)) 2 t := by
            simpa using hvt.const_mul 2
          have hq := (hasDerivAt_const t (-‖e₀ y‖ ^ 2)).div hden (by positivity)
          refine hq.congr_deriv ?_
          field_simp [hvt_pos.ne']; ring
        have hprod_d := (hrpow_d.mul hexp_arg.exp).const_mul
          (θ_tilde y a * (2 * Real.pi) ^ (-(n : ℝ) / 2))
        have hfn_eq : (fun s : ℝ => F₂ s y) =
            fun s => (θ_tilde y a * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
              ((v₀ + s) ^ (-(n : ℝ) / 2) * Real.exp (-‖e₀ y‖ ^ 2 / (2 * (v₀ + s)))) := by
          ext s; dsimp [F₂, normalRegPDF, e₀, μ₀]; ring
        rw [hfn_eq]
        refine hprod_d.congr_deriv ?_
        have hrp_split : (v₀ + t) ^ (-(n : ℝ) / 2 - 1) =
            (v₀ + t) ^ (-(n : ℝ) / 2) * (v₀ + t)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hvt_pos, Real.rpow_neg_one]
        dsimp [F₂', normalRegPDF, e₀, μ₀]
        rw [hrp_split]
        field_simp [hvt_pos.ne']
      have hF₂_bnd : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ∀ t ∈ Metric.ball (0 : ℝ) (v₀ / 5), ‖F₂' t y‖ ≤ K₂ * (|θ_tilde y a| * g_tail y) := by
        refine ae_of_all _ fun y t ht => ?_
        have ht_abs : |t| < v₀ / 5 := by simpa [Metric.mem_ball] using ht
        have hvt_lb : (4 / 5 : ℝ) * v₀ < v₀ + t := by linarith [(abs_lt.mp ht_abs).1]
        have hvt_ub : v₀ + t < (6 / 5 : ℝ) * v₀ := by linarith [(abs_lt.mp ht_abs).2]
        have hvt_pos : 0 < v₀ + t := by linarith
        have hrpow_ub : (v₀ + t) ^ (-(n : ℝ) / 2) ≤ ((4 / 5 : ℝ) * v₀) ^ (-(n : ℝ) / 2) := by
          rw [neg_div, Real.rpow_neg hvt_pos.le,
            Real.rpow_neg (by positivity : 0 ≤ (4 / 5 : ℝ) * v₀)]
          refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
          exact Real.rpow_le_rpow (by positivity) hvt_lb.le (by positivity)
        have hpoly_ub : |-(n : ℝ) / (2 * (v₀ + t)) + ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2)| ≤
            (5 * (n : ℝ) / (8 * v₀) + 25 / (2 * v₀)) *
              Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) := by
          have h1 : |-(n : ℝ) / (2 * (v₀ + t)) + ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2)| ≤
              (n : ℝ) / (2 * (v₀ + t)) + ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2) := by
            have ha := abs_add_le (-(n : ℝ) / (2 * (v₀ + t))) (‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2))
            have ha1 : |-(n : ℝ) / (2 * (v₀ + t))| = (n : ℝ) / (2 * (v₀ + t)) := by
              rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity))]
            have ha2 : |‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2)| = ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2) :=
              abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))
            linarith
          have h2 : (n : ℝ) / (2 * (v₀ + t)) ≤ 5 * (n : ℝ) / (8 * v₀) := by
            have : (n : ℝ) / (2 * (v₀ + t)) ≤ (n : ℝ) / (2 * ((4 / 5 : ℝ) * v₀)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
            refine this.trans_eq (by field_simp [hv₀.ne']; ring)
          have h3 : ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2) ≤
              (25 / (2 * v₀)) * (‖e₀ y‖ ^ 2 / (16 * v₀)) := by
            have hsq_le : ((4 / 5 : ℝ) * v₀) ^ 2 ≤ (v₀ + t) ^ 2 :=
              sq_le_sq' (by linarith) hvt_lb.le
            have hd : ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2) ≤
                ‖e₀ y‖ ^ 2 / (2 * ((4 / 5 : ℝ) * v₀) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
            refine hd.trans_eq (by field_simp [hv₀.ne']; ring)
          set w : ℝ := ‖e₀ y‖ ^ 2 / (16 * v₀)
          have hw_nn : 0 ≤ w := by positivity
          calc
            |-(n : ℝ) / (2 * (v₀ + t)) + ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2)|
              ≤ 5 * (n : ℝ) / (8 * v₀) + (25 / (2 * v₀)) * w := by linarith
            _ ≤ (5 * (n : ℝ) / (8 * v₀) + 25 / (2 * v₀)) * (w + 1) := by
                have hc1 : 0 ≤ 5 * (n : ℝ) / (8 * v₀) := by positivity
                have hc2 : 0 ≤ 25 / (2 * v₀) := by positivity
                nlinarith
            _ ≤ (5 * (n : ℝ) / (8 * v₀) + 25 / (2 * v₀)) * Real.exp w :=
                mul_le_mul_of_nonneg_left (Real.add_one_le_exp w) (by positivity)
        have hexp_ub : Real.exp (-‖e₀ y‖ ^ 2 / (2 * (v₀ + t))) *
            Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀)) ≤ g_tail y := by
          dsimp [g_tail]
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hdiv1 : ‖e₀ y‖ ^ 2 / (2 * ((6 / 5 : ℝ) * v₀)) ≤ ‖e₀ y‖ ^ 2 / (2 * (v₀ + t)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
          have h12 : ‖e₀ y‖ ^ 2 / (2 * ((6 / 5 : ℝ) * v₀)) = 5 * ‖e₀ y‖ ^ 2 / (12 * v₀) := by
            field_simp [hv₀.ne']; ring
          have hsub : -5 * ‖e₀ y‖ ^ 2 / (12 * v₀) + ‖e₀ y‖ ^ 2 / (16 * v₀) ≤
              -5 * ‖e₀ y‖ ^ 2 / (16 * v₀) := by
            have hnn : 0 ≤ ‖e₀ y‖ ^ 2 / v₀ := div_nonneg (sq_nonneg _) hv₀.le
            have h1 : -5 * ‖e₀ y‖ ^ 2 / (12 * v₀) + ‖e₀ y‖ ^ 2 / (16 * v₀) =
                -(17 / 48 : ℝ) * (‖e₀ y‖ ^ 2 / v₀) := by field_simp [hv₀.ne']; ring
            have h2 : -5 * ‖e₀ y‖ ^ 2 / (16 * v₀) = -(15 / 48 : ℝ) * (‖e₀ y‖ ^ 2 / v₀) := by
              field_simp [hv₀.ne']; ring
            linarith
          have hneg : -‖e₀ y‖ ^ 2 / (2 * (v₀ + t)) ≤ -5 * ‖e₀ y‖ ^ 2 / (12 * v₀) := by
            rw [neg_div, show -5 * ‖e₀ y‖ ^ 2 / (12 * v₀) = -(5 * ‖e₀ y‖ ^ 2 / (12 * v₀)) by ring,
              ← h12]
            exact neg_le_neg hdiv1
          linarith
        rw [Real.norm_eq_abs]
        dsimp [F₂', normalRegPDF]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity :
          0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) * (v₀ + t) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖y - μ₀‖ ^ 2 / (2 * (v₀ + t))))]
        set C₂ : ℝ := 5 * (n : ℝ) / (8 * v₀) + 25 / (2 * v₀)
        calc
          |θ_tilde y a| * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (v₀ + t) ^ (-(n : ℝ) / 2) *
              Real.exp (-‖e₀ y‖ ^ 2 / (2 * (v₀ + t)))) *
              |-(n : ℝ) / (2 * (v₀ + t)) + ‖e₀ y‖ ^ 2 / (2 * (v₀ + t) ^ 2)|
            ≤ |θ_tilde y a| * ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
                ((4 / 5 : ℝ) * v₀) ^ (-(n : ℝ) / 2) *
                Real.exp (-‖e₀ y‖ ^ 2 / (2 * (v₀ + t)))) *
                (C₂ * Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀))) := by
              refine mul_le_mul ?_ hpoly_ub (abs_nonneg _) (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left hrpow_ub (by positivity)
          _ = |θ_tilde y a| * ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
                ((4 / 5 : ℝ) * v₀) ^ (-(n : ℝ) / 2) * C₂) *
                (Real.exp (-‖e₀ y‖ ^ 2 / (2 * (v₀ + t))) *
                  Real.exp (‖e₀ y‖ ^ 2 / (16 * v₀))) := by ring
          _ ≤ |θ_tilde y a| * ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
                ((4 / 5 : ℝ) * v₀) ^ (-(n : ℝ) / 2) * C₂) * g_tail y :=
              mul_le_mul_of_nonneg_left hexp_ub (by positivity)
          _ = K₂ * (|θ_tilde y a| * g_tail y) := by dsimp [K₂, C₂]; ring
      have hF₂_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F₂ t) volume :=
        Eventually.of_forall fun t =>
          (hθa_m.mul (by unfold normalRegPDF; fun_prop)).aestronglyMeasurable
      have hF₂0_eq : F₂ 0 = fun y => θ_tilde y a * normalRegPDF X β₀ v₀ y := by
        ext y; simp [F₂]
      have hF₂'0_eq : F₂' 0 =
          fun y => θ_tilde y a * normalRegPDF X β₀ v₀ y * normScore X β₀ v₀ y.ofLp (Sum.inr 0) := by
        ext y
        dsimp [F₂']
        rw [add_zero]
        congr 1
        change -(n : ℝ) / (2 * v₀) + ‖e₀ y‖ ^ 2 / (2 * v₀ ^ 2) =
          (2 * v₀ ^ 2)⁻¹ * ∑ i : Fin n, ((y.ofLp i - (X *ᵥ β₀) i) ^ 2 - v₀)
        have hsum_sq : ∑ i : Fin n, ((y.ofLp i - (X *ᵥ β₀) i) ^ 2 - v₀) =
            ‖e₀ y‖ ^ 2 - (n : ℝ) * v₀ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, EuclideanSpace.real_norm_sq_eq]
          rfl
        rw [hsum_sq]
        field_simp [hv₀.ne']; ring
      have hF₂'0_meas : AEStronglyMeasurable (F₂' 0) volume := by
        rw [hF₂'0_eq]
        exact ((hθa_m.mul (by unfold normalRegPDF; fun_prop)).mul
          (((PiLp.continuous_apply 2 _ (Sum.inr 0)).comp
            ((continuous_normScore X β₀ v₀).comp (PiLp.continuous_ofLp 2 _))).measurable)).aestronglyMeasurable
      obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds (0 : ℝ) hrad) hF₂_meas (hF₂0_eq ▸ hF0_int a)
        hF₂'0_meas hF₂_bnd ((henv_int a).const_mul K₂) hF₂_diff
      have hcurve_cont : Continuous (fun t : ℝ => (β₀, v₀ + t)) := by fun_prop
      have hev : (fun t : ℝ => ∫ y, F₂ t y) =ᶠ[𝓝 0]
          fun t => Sum.elim β₀ (fun _ => v₀ + t) a := by
        have hpt0 : (β₀, v₀ + 0) = (β₀, σ ^ 2) := by simp [v₀]
        have hmem := (hcurve_cont.continuousAt.eventually (hpt0 ▸ h_unbiased)).and
          (Metric.ball_mem_nhds (0 : ℝ) hrad)
        filter_upwards [hmem] with t ⟨ht, htb⟩
        have ht_abs : |t| < v₀ / 5 := by simpa [Metric.mem_ball] using htb
        have hvt_pos : 0 < v₀ + t := by linarith [(abs_lt.mp ht_abs).1]
        rw [← hint_pdf β₀ hvt_pos a]
        exact ht a
      have hd_rhs : HasDerivAt (fun t : ℝ => Sum.elim β₀ (fun _ => v₀ + t) a)
          (if a = Sum.inr 0 then 1 else 0) 0 := by
        cases a with
        | inl j' =>
          simp only [Sum.elim_inl, reduceCtorEq, ite_false]
          exact hasDerivAt_const 0 (β₀ j')
        | inr u' =>
          have hu' : u' = 0 := Subsingleton.elim u' 0
          subst hu'
          simp only [Sum.elim_inr, ite_true]
          simpa using (hasDerivAt_id (0 : ℝ)).const_add v₀
      rw [← hF₂'0_eq]
      exact hd_int.unique (hd_rhs.congr_of_eventuallyEq hev)
  -- Cauchy-Schwarz / covariance-projection PSD bound: covMat(θ_tilde - B_crlb * S) ⪰ 0
  let S_rv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin 1) :=
    fun y => normScore X β₀ v₀ y.ofLp
  let B_clm : EuclideanSpace ℝ (Fin k ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin k ⊕ Fin 1) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B_crlb
  let R_rv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin 1) :=
    fun y => θ_tilde y - B_clm (S_rv y)
  have hR_L2 : MemLp R_rv 2 P₀ := hθ_L2.sub (B_clm.comp_memLp' hS_L2)
  have hpsd_R := covMat_posSemidef hR_L2
  set I_mat : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (v₀⁻¹ • (Xᵀ * X)) 0 0
      (Matrix.of fun (_ _ : Fin 1) => (n : ℝ) / (2 * σ ^ 4))
  have hBI : B_crlb * I_mat = 1 := by
    dsimp [B_crlb, I_mat]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h11 : (σ ^ 2 • (Xᵀ * X)⁻¹) * (v₀⁻¹ • (Xᵀ * X)) = 1 := by
      dsimp [v₀]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv₀.ne', one_smul,
        Matrix.nonsing_inv_mul _ hX_inv]
    have h22 : (Matrix.of fun (_ _ : Fin 1) => 2 * σ ^ 4 / (n : ℝ)) *
        (Matrix.of fun (_ _ : Fin 1) => (n : ℝ) / (2 * σ ^ 4)) = 1 := by
      ext u₁ u₂
      have hu1 : u₁ = 0 := Subsingleton.elim u₁ 0
      have hu2 : u₂ = 0 := Subsingleton.elim u₂ 0
      subst hu1 hu2
      simp only [Matrix.mul_apply, of_apply, Fin.sum_univ_one, Matrix.one_apply, ite_true]
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn_ne, hσ.ne']
    rw [h11, h22, Matrix.fromBlocks_one]
  have hB_symm : B_crlbᵀ = B_crlb := by
    have hinv_sym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
      have hsym_gram : (Xᵀ * X).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact hsym_gram.inv
    dsimp [B_crlb]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, hinv_sym, Matrix.transpose_zero]
    congr 1
  set B_mat : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ := Matrix.of fun a b => B_crlb a b
  have hBmat_eq : B_mat = B_crlb := by ext a b; rfl
  have hBS_coord : ∀ (y : EuclideanSpace ℝ (Fin n)) (a : Fin k ⊕ Fin 1),
      (B_clm (S_rv y)) a = ∑ c : Fin k ⊕ Fin 1, B_mat a c * S_rv y c := by
    intro y a
    change (B_crlb *ᵥ (S_rv y).ofLp) a = _
    rw [← hBmat_eq]
    simp [mulVec, dotProduct]
  have hcov_BS_left : ∀ a b : Fin k ⊕ Fin 1,
      cov[fun y => (B_clm (S_rv y)) a, fun y => θ_tilde y b; P₀] = B_mat a b := by
    intro a b
    simp_rw [hBS_coord]
    rw [covariance_fun_sum_left (fun c => (hS_L2.eval_piLp c).const_mul (B_mat a c))
      (hθ_L2.eval_piLp b)]
    have hterm : ∀ c : Fin k ⊕ Fin 1,
        cov[fun y => B_mat a c * S_rv y c, fun y => θ_tilde y b; P₀] =
          if b = c then B_mat a c else 0 := by
      intro c
      rw [covariance_const_mul_left, covariance_comm, hcov_θS b c]
      split_ifs <;> ring
    rw [Finset.sum_eq_single b
      (fun c _ hne => by rw [hterm c, ite_eq_right hne.symm])
      (fun hb => False.elim (hb (Finset.mem_univ b))),
      hterm b, ite_eq_left rfl]
  have hcov_BS_both : ∀ a b : Fin k ⊕ Fin 1,
      cov[fun y => (B_clm (S_rv y)) a, fun y => (B_clm (S_rv y)) b; P₀] = B_mat a b := by
    intro a b
    simp_rw [hBS_coord]
    rw [covariance_fun_sum_fun_sum
      (fun c => (hS_L2.eval_piLp c).const_mul (B_mat a c))
      (fun d => (hS_L2.eval_piLp d).const_mul (B_mat b d))]
    have hentry : (∑ c : Fin k ⊕ Fin 1, ∑ d : Fin k ⊕ Fin 1,
        cov[fun y => B_mat a c * S_rv y c, fun y => B_mat b d * S_rv y d; P₀]) =
        (B_crlb * I_mat * B_crlbᵀ) a b := by
      rw [← hBmat_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      have hSc : cov[fun y => S_rv y c, fun y => S_rv y d; P₀] = I_mat c d := by
        have := congrFun (congrFun hS_cov c) d
        simpa [covMat] using this
      rw [hSc]; ring
    rw [hentry, hBI, Matrix.one_mul, hB_symm, ← hBmat_eq]
  have hcovR_eq : covMat R_rv P₀ = covMat θ_tilde P₀ - B_crlb := by
    rw [← hBmat_eq]
    ext a b
    dsimp only [covMat, of_apply, Matrix.sub_apply, R_rv]
    have hsub1 : (fun y => (θ_tilde y - B_clm (S_rv y)) a) =
        (fun y => θ_tilde y a) - (fun y => (B_clm (S_rv y)) a) := rfl
    have hsub2 : (fun y => (θ_tilde y - B_clm (S_rv y)) b) =
        (fun y => θ_tilde y b) - (fun y => (B_clm (S_rv y)) b) := rfl
    have hBL2_a : MemLp (fun y => (B_clm (S_rv y)) a) 2 P₀ :=
      (B_clm.comp_memLp' hS_L2).eval_piLp a
    have hBL2_b : MemLp (fun y => (B_clm (S_rv y)) b) 2 P₀ :=
      (B_clm.comp_memLp' hS_L2).eval_piLp b
    rw [hsub1, hsub2,
      covariance_sub_left (hθ_L2.eval_piLp a) hBL2_a ((hθ_L2.eval_piLp b).sub hBL2_b),
      covariance_sub_right (hθ_L2.eval_piLp a) (hθ_L2.eval_piLp b) hBL2_b,
      covariance_sub_right hBL2_a (hθ_L2.eval_piLp b) hBL2_b,
      hcov_BS_left a b,
      covariance_comm (fun y => (θ_tilde y).ofLp a) (fun y => (B_clm (S_rv y)).ofLp b),
      hcov_BS_left b a, hcov_BS_both a b]
    have hsym_ab : B_mat b a = B_mat a b := by
      rw [hBmat_eq]
      have := congrFun (congrFun hB_symm a) b
      simpa using this
    rw [hsym_ab]
    ring
  rwa [← hcovR_eq]

/-- ECON Result (5.14 normal regression information matrix).
In the normal regression model conditional on `X` (`0 < σ`, `e ~ N(0, σ² I_n)`, `Y = X β + e`),
the `(k + 1) × 1` log-likelihood score vector
`S(β, σ²) = (σ⁻² Xᵀ(Y - X β), (2 σ⁴)⁻¹ ∑ᵢ ((Yᵢ - (X β)ᵢ)² - σ²))` is square-integrable with mean
zero and block-diagonal Fisher information covariance matrix `diag(σ⁻² Xᵀ X, n / (2 σ⁴))`. -/
theorem result_5_14_normal_regression_information_matrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X *ᵥ β + (e ω).ofLp) :
    let score : Ω → EuclideanSpace ℝ (Fin k ⊕ Fin 1) := fun ω =>
      Hansen_PSE.Ch05.blockVecCLE (Fin k) (Fin 1)
        (WithLp.toLp 2 ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ (Y ω - X *ᵥ β))),
         WithLp.toLp 2 fun _ : Fin 1 =>
           (2 * (σ ^ 2) ^ 2)⁻¹ * ∑ i : Fin n, ((Y ω i - (X *ᵥ β) i) ^ 2 - σ ^ 2))
    let scoreCov : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
      Matrix.of fun m₁ m₂ => cov[fun ω => score ω m₁, fun ω => score ω m₂; P]
    MemLp score 2 P ∧
      (∀ m : Fin k ⊕ Fin 1, ∫ ω, score ω m ∂P = 0) ∧
      scoreCov =
        Matrix.fromBlocks ((σ ^ 2)⁻¹ • (Xᵀ * X)) 0 0
          (Matrix.of fun (_ _ : Fin 1) => (n : ℝ) / (2 * σ ^ 4)) := by
  have : IsProbabilityMeasure (P.map e) := by rw [he.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map he.aemeasurable
  exact info_matrix_core X β hσ he hY

/-- ECON Result (5.14 Cramér-Rao lower bound).
Conditional Cramér-Rao lower bound in the normal regression model (`0 < n`, `X.rank = k`,
`0 < σ`): for any measurable square-integrable estimator `θ̃ : ℝⁿ → ℝ^{k+1}` of `(β, σ²)` that is
locally unbiased on a neighborhood of `(β₀, σ²)`, its covariance matrix under
`P₀ = N(X β₀, σ² I_n)` satisfies `Cov_{P₀}(θ̃) ⪰ diag(σ² (Xᵀ X)⁻¹, 2 σ⁴ / n)` in the Loewner
order, and the OLS estimator `β̂(y) = (Xᵀ X)⁻¹ Xᵀ y` is unbiased for `β` across all `(β, v)`
(`0 ≤ v`) and attains the `β` Cramér-Rao bound `σ² (Xᵀ X)⁻¹` at `(β₀, σ²)`. -/
theorem result_5_14_cram_r_rao_lower {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β₀ : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {θ_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin 1)}
    (hθ_meas : Measurable θ_tilde)
    (hθ_L2 : MemLp θ_tilde 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)))
    (h_unbiased : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2),
      ∀ m : Fin k ⊕ Fin 1,
        ∫ y, θ_tilde y m ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) =
          Sum.elim p.1 (fun _ => p.2) m) :
    let P₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
      multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)
    let crlb : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (σ ^ 2 • (Xᵀ * X)⁻¹) 0 0
        (Matrix.of fun (_ _ : Fin 1) => 2 * σ ^ 4 / (n : ℝ))
    let covθ : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
      Matrix.of fun m₁ m₂ => cov[fun y => θ_tilde y m₁, fun y => θ_tilde y m₂; P₀]
    let β_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) :=
      fun y => WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp))
    let covβ_hat : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun j₁ j₂ => cov[fun y => β_hat y j₁, fun y => β_hat y j₂; P₀]
    (covθ - crlb).PosSemidef ∧
      (∀ (β : Fin k → ℝ) {v : ℝ}, 0 ≤ v →
        ∫ y, β_hat y ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (v • 1)) =
          WithLp.toLp 2 β) ∧
      covβ_hat = σ ^ 2 • (Xᵀ * X)⁻¹ := by
  intro P₀ crlb covθ β_hat covβ_hat
  obtain ⟨hpd_X, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  have hcrlb := crlb_core hn X hdet_X β₀ hσ hθ_meas hθ_L2 h_unbiased
  let A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hβ_clm : β_hat = ProbabilityTheory.matrixToEuclideanCLMRect A := by
    ext y j
    simp [β_hat, A, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec_mulVec]
  have hβ_meas : Measurable β_hat := by
    rw [hβ_clm]; exact (ProbabilityTheory.matrixToEuclideanCLMRect A).continuous.measurable
  have hAX : A * X = 1 := by
    dsimp [A]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_X]
  have hinv_T : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_X.inv.isHermitian
  have hmap_β : ∀ (β : Fin k → ℝ) {v : ℝ}, 0 ≤ v →
      (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (v • 1)).map β_hat =
        multivariateGaussian (WithLp.toLp 2 β) (v • (Xᵀ * X)⁻¹) := by
    intro β v hv
    have hm := Hansen_PSE.Ch05.theorem_5_15 0 A (WithLp.toLp 2 (X *ᵥ β))
      (Matrix.PosSemidef.one.smul hv)
    have hmean : (0 : EuclideanSpace ℝ (Fin k)) +
        ProbabilityTheory.matrixToEuclideanCLMRect A (WithLp.toLp 2 (X *ᵥ β)) =
        WithLp.toLp 2 β := by
      rw [zero_add]
      ext j
      simp only [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      exact congrFun (by rw [Matrix.mulVec_mulVec, hAX, Matrix.one_mulVec]) j
    have hcovA : A * (v • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = v • (Xᵀ * X)⁻¹ := by
      dsimp [A]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, hinv_T, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X (Xᵀ * X)⁻¹,
        Matrix.mul_nonsing_inv _ hdet_X, Matrix.mul_one]
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) =>
        (0 : EuclideanSpace ℝ (Fin k)) + ProbabilityTheory.matrixToEuclideanCLMRect A x) =
        β_hat := by
      ext y j; simp [hβ_clm]
    rwa [hmean, hcovA, hfn] at hm
  refine ⟨hcrlb, fun β {v} hv => ?_, ?_⟩
  · have hm := integral_map (μ := multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (v • 1))
      hβ_meas.aemeasurable (f := id)
      (by rw [hmap_β β hv]; exact measurable_id.aestronglyMeasurable)
    rw [hmap_β β hv] at hm
    exact hm.symm.trans integral_id_multivariateGaussian
  · ext j₁ j₂
    dsimp only [covβ_hat, of_apply, Matrix.smul_apply, smul_eq_mul]
    have hc := covariance_map (μ := P₀)
      (X := fun b : EuclideanSpace ℝ (Fin k) => b j₁)
      (Y := fun b : EuclideanSpace ℝ (Fin k) => b j₂)
      (PiLp.continuous_apply 2 _ j₁).measurable.aestronglyMeasurable
      (PiLp.continuous_apply 2 _ j₂).measurable.aestronglyMeasurable
      hβ_meas.aemeasurable
    rw [hmap_β β₀ (sq_nonneg σ)] at hc
    exact hc.symm.trans (by
      simpa [Matrix.smul_apply, smul_eq_mul] using
        covariance_eval_multivariateGaussian (hpd_X.inv.posSemidef.smul (sq_nonneg σ)) j₁ j₂)

/-- The joint mean and variance bound in the regime with residual degrees of freedom. -/
theorem result_5_14_cram_r_rao_lower_joint {n k : ℕ} (hkn : k < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β₀ : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {θ_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin 1)}
    (hθ_meas : Measurable θ_tilde)
    (hθ_L2 : MemLp θ_tilde 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)))
    (h_unbiased : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2),
      ∀ m : Fin k ⊕ Fin 1,
        ∫ y, θ_tilde y m ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) =
          Sum.elim p.1 (fun _ => p.2) m) :
    let P₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
      multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)
    let crlb : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (σ ^ 2 • (Xᵀ * X)⁻¹) 0 0
        (Matrix.of fun (_ _ : Fin 1) => 2 * σ ^ 4 / (n : ℝ))
    let covθ : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
      Matrix.of fun m₁ m₂ => cov[fun y => θ_tilde y m₁, fun y => θ_tilde y m₂; P₀]
    let β_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) :=
      fun y => WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp))
    let covβ_hat : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun j₁ j₂ => cov[fun y => β_hat y j₁, fun y => β_hat y j₂; P₀]
    (covθ - crlb).PosSemidef ∧
      (∀ (β : Fin k → ℝ) {v : ℝ}, 0 ≤ v →
        ∫ y, β_hat y ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (v • 1)) =
          WithLp.toLp 2 β) ∧
      covβ_hat = σ ^ 2 • (Xᵀ * X)⁻¹ :=
  result_5_14_cram_r_rao_lower (Nat.zero_le k |>.trans_lt hkn) hrank β₀ hσ
    hθ_meas hθ_L2 h_unbiased

/-- ECON Result (5.14 Cramér-Rao lower bound).
Marginal Cramér-Rao bound for `σ²` alone (the book's "the lower bound for `σ²` is `2 σ⁴ / n`"):
in the normal regression model conditional on `X` (`0 < n`, `X.rank = k`, `0 < σ`), every
measurable square-integrable estimator `σ̃²(y)` that is unbiased for `σ²` on a neighbourhood of
`(β₀, σ²)` has `Var_{P₀}(σ̃²) ≥ 2 σ⁴ / n`, `P₀ = N(X β₀, σ² I_n)`. No estimator of `β` is
required: the proof pairs `σ̃²` with the OLS estimator. -/
theorem result_5_14_cram_r_rao_lower_sigma_sq {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β₀ : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {v_tilde : EuclideanSpace ℝ (Fin n) → ℝ} (hv_meas : Measurable v_tilde)
    (hv_L2 : MemLp v_tilde 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)))
    (h_unbiased : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2),
      ∫ y, v_tilde y ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) = p.2) :
    2 * σ ^ 4 / (n : ℝ) ≤
      Var[v_tilde; multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)] := by
  -- `X.rank = k` gives an invertible Gram matrix.
  have hdet : IsUnit (Xᵀ * X).det := by
    have hker0 : LinearMap.ker X.mulVecLin = ⊥ := by
      have hrr := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      change X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) =
        Module.finrank ℝ (Fin k → ℝ) at hrr
      rw [hrank, Module.finrank_fin_fun] at hrr
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hpd : (Xᵀ * X).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · simp only [star_trivial]
        have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin n, ((X *ᵥ v) i) ^ 2 := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp [dotProduct, sq]
        rw [hdot]
        have hXv_ne : X *ᵥ v ≠ 0 := by
          intro h0
          have hmem : v ∈ LinearMap.ker X.mulVecLin := h0
          rw [hker0, Submodule.mem_bot] at hmem
          exact hv hmem
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXv_ne
        exact Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    exact isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  set A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ with hA_def
  have hAX : A * X = 1 := by
    rw [hA_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hlin : ∀ (B : Matrix (Fin k) (Fin n) ℝ) (j : Fin k),
      (fun y : EuclideanSpace ℝ (Fin n) => (B *ᵥ y.ofLp) j) =
        fun y => ∑ i : Fin n, B j i * y i := by
    intro B j; funext y; rfl
  have hcoord_L2 : ∀ (m0 : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      MemLp (fun y : EuclideanSpace ℝ (Fin n) => y i) 2 (multivariateGaussian m0 S) :=
    fun m0 S i => (IsGaussian.memLp_id (multivariateGaussian m0 S) 2 (by norm_num)).eval_piLp i
  have hmean : ∀ (m0 : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      ∫ y, y i ∂(multivariateGaussian m0 S) = m0 i := by
    intro m0 S i
    have h := eval_integral_piLp (μ := multivariateGaussian m0 S)
      (f := fun y : EuclideanSpace ℝ (Fin n) => y)
      (fun i => (hcoord_L2 m0 S i).integrable one_le_two) i
    simp only [integral_id_multivariateGaussian] at h
    exact h.symm
  have hlin_L2 : ∀ (m0 : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (j : Fin k),
      MemLp (fun y : EuclideanSpace ℝ (Fin n) => (A *ᵥ y.ofLp) j) 2
        (multivariateGaussian m0 S) := by
    intro m0 S j
    rw [hlin A j]
    exact memLp_finsetSum _ (fun i _ => (hcoord_L2 m0 S i).const_mul (A j i))
  have hβunb : ∀ (b : Fin k → ℝ) (v : ℝ) (j : Fin k),
      ∫ y, (A *ᵥ y.ofLp) j ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ b)) (v • 1)) = b j := by
    intro b v j
    rw [hlin A j, integral_finsetSum _
      (fun i _ => ((hcoord_L2 _ _ i).integrable one_le_two).const_mul (A j i))]
    simp_rw [integral_const_mul, hmean]
    change (A *ᵥ (X *ᵥ b)) j = b j
    rw [Matrix.mulVec_mulVec, hAX, Matrix.one_mulVec]
  -- Pair `σ̃²` with the OLS estimator.
  let θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin 1) :=
    fun y => WithLp.toLp 2 (Sum.elim (A *ᵥ y.ofLp) (fun _ => v_tilde y))
  have hθ_meas : Measurable θ := by
    have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) =>
        (Sum.elim (A *ᵥ y.ofLp) (fun _ => v_tilde y) : Fin k ⊕ Fin 1 → ℝ)) := by
      refine measurable_pi_iff.mpr fun m => ?_
      rcases m with j | o
      · simp only [Sum.elim_inl]
        rw [hlin A j]
        exact Finset.measurable_sum Finset.univ fun i _ =>
          measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable
      · simpa using hv_meas
    exact (WithLp.measurable_toLp 2 _).comp h1
  have hθ_L2 : MemLp θ 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)) := by
    refine MemLp.of_eval_piLp fun m => ?_
    rcases m with j | o
    · exact hlin_L2 _ _ j
    · exact hv_L2
  have hθ_unb : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2), ∀ m : Fin k ⊕ Fin 1,
      ∫ y, θ y m ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) =
        Sum.elim p.1 (fun _ => p.2) m := by
    filter_upwards [h_unbiased] with p hp
    intro m
    rcases m with j | o
    · exact hβunb p.1 p.2 j
    · exact hp
  have hpsd := (result_5_14_cram_r_rao_lower hn hrank β₀ hσ hθ_meas hθ_L2 hθ_unb).1
  have h := hpsd.diag_nonneg (i := (Sum.inr 0 : Fin k ⊕ Fin 1))
  change 0 ≤ cov[fun y => θ y (Sum.inr 0), fun y => θ y (Sum.inr 0);
    multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)] - 2 * σ ^ 4 / (n : ℝ) at h
  have hcov : cov[fun y => θ y (Sum.inr 0), fun y => θ y (Sum.inr 0);
      multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)] =
      Var[v_tilde; multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)] :=
    covariance_self hv_meas.aemeasurable
  linarith

/-- ECON Result (5.14 Cramér-Rao lower bound).
Marginal Cramér-Rao bound for `β` alone when `k < n` (the book's "the lower bound for estimation
of `β` is `σ² (Xᵀ X)⁻¹`"): every measurable square-integrable estimator `β̃(y)` that is unbiased
for `β` on a neighbourhood of `(β₀, σ²)` has `Cov_{P₀}(β̃) - σ² (Xᵀ X)⁻¹` positive semidefinite.
No estimator of `σ²` is required: the proof pairs `β̃` with `s²`. -/
theorem result_5_14_cram_r_rao_lower_beta {n k : ℕ} (hkn : k < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β₀ : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {β_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hb_meas : Measurable β_tilde)
    (hb_L2 : MemLp β_tilde 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)))
    (h_unbiased : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2), ∀ j : Fin k,
      ∫ y, β_tilde y j ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) = p.1 j) :
    (Matrix.of (fun j₁ j₂ => cov[fun y => β_tilde y j₁, fun y => β_tilde y j₂;
        multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)]) -
      σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hν_pos : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hν_real : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hν_pos
  let s2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n,
      (y.ofLp i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp))) i) ^ 2
  have hs2_meas : Measurable s2 := by
    have hc : Continuous s2 := by fun_prop
    exact hc.measurable
  -- Under `N(X b, v I_n)` with `v > 0`: `s²` is unbiased for `v` and square-integrable.
  have hs2 : ∀ (b : Fin k → ℝ) (v : ℝ), 0 < v →
      ∫ y, s2 y ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ b)) (v • 1)) = v ∧
        MemLp s2 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ b)) (v • 1)) := by
    intro b v hv
    set Pb := multivariateGaussian (WithLp.toLp 2 (X *ᵥ b)) (v • (1 : Matrix (Fin n) (Fin n) ℝ))
      with hPb
    set μ₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ b)
    let e₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => y - μ₀
    have he₀_meas : Measurable e₀ := (continuous_id.sub continuous_const).measurable
    have he₀_law : HasLaw e₀ (multivariateGaussian 0 (v • 1)) Pb := by
      have hm := Hansen_PSE.Ch05.theorem_5_15 (-μ₀) (1 : Matrix (Fin n) (Fin n) ℝ) μ₀
        (Matrix.PosSemidef.one.smul hv.le)
      have hclm : ProbabilityTheory.matrixToEuclideanCLMRect (1 : Matrix (Fin n) (Fin n) ℝ) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        ext x i; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      have hcov1 : (1 : Matrix (Fin n) (Fin n) ℝ) * (v • 1) *
          (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = v • 1 := by simp
      rw [hclm, ContinuousLinearMap.id_apply, neg_add_cancel, hcov1] at hm
      simp only [ContinuousLinearMap.id_apply] at hm
      have hfn : (fun x : EuclideanSpace ℝ (Fin n) => -μ₀ + x) = e₀ := by
        ext x i; simp [e₀]; ring
      rw [hfn] at hm
      exact ⟨he₀_meas.aemeasurable, hm⟩
    have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    have he₀_law' : HasLaw e₀ (multivariateGaussian 0 (Real.sqrt v ^ 2 • 1)) Pb := by
      rw [hsq]; exact he₀_law
    have hYid : ∀ y : EuclideanSpace ℝ (Fin n), y.ofLp = X *ᵥ b + (e₀ y).ofLp := by
      intro y; funext i; simp [e₀, μ₀]
    have hQ : HasLaw (fun y => ((n - k : ℕ) : ℝ) * s2 y / Real.sqrt v ^ 2)
        (StatLean.MultipleTesting.chiSquared (n - k)) Pb :=
      (theorem_5_7 (P := Pb) hkn b (Real.sqrt_pos.mpr hv) (X := fun _ => X) measurable_const
        (ae_of_all _ fun _ => hrank) he₀_meas (indepFun_const_right _ _) he₀_law'
        (Y := fun y => y.ofLp) hYid).1
    let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ((n - k : ℕ) : ℝ) * s2 y / Real.sqrt v ^ 2
    have hQ_mean : ∫ y, Q y ∂Pb = ((n - k : ℕ) : ℝ) := by
      have hm := integral_map hQ.aemeasurable measurable_id.aestronglyMeasurable
      rw [hQ.map_eq] at hm
      exact hm.symm.trans (StatLean.MultipleTesting.integral_id_chiSquared hν_pos)
    have hQ_var : Var[Q; Pb] = 2 * ((n - k : ℕ) : ℝ) := by
      rw [variance_eq_integral hQ.aemeasurable, hQ_mean]
      have hm := integral_map hQ.aemeasurable
        (f := fun x : ℝ => (x - ((n - k : ℕ) : ℝ)) ^ 2)
        (by fun_prop : Measurable fun x : ℝ => (x - ((n - k : ℕ) : ℝ)) ^ 2).aestronglyMeasurable
      rw [hQ.map_eq] at hm
      exact hm.symm.trans (StatLean.MultipleTesting.variance_chiSquared hν_pos)
    have hsv : Real.sqrt v ^ 2 ≠ 0 := by rw [hsq]; exact hv.ne'
    have hpt : ∀ y, s2 y = (Real.sqrt v ^ 2 / ((n - k : ℕ) : ℝ)) * Q y := by
      intro y; dsimp only [Q]; field_simp
    have hfun : s2 = fun y => (Real.sqrt v ^ 2 / ((n - k : ℕ) : ℝ)) * Q y := funext hpt
    refine ⟨?_, ?_⟩
    · rw [hfun, integral_const_mul, hQ_mean, div_mul_cancel₀ _ hν_real.ne', hsq]
    · have hQ_L2 : MemLp Q 2 Pb := memLp_two_of_variance_ne_zero
        hQ.aemeasurable.aestronglyMeasurable (by rw [hQ_var]; positivity)
      rw [hfun]
      exact hQ_L2.const_mul _
  have hpos : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2), 0 < p.2 :=
    (continuous_snd.tendsto (β₀, σ ^ 2)).eventually_const_lt (sq_pos_of_pos hσ)
  let θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin 1) :=
    fun y => WithLp.toLp 2 (Sum.elim (β_tilde y).ofLp (fun _ => s2 y))
  have hθ_meas : Measurable θ := by
    have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) =>
        (Sum.elim (β_tilde y).ofLp (fun _ => s2 y) : Fin k ⊕ Fin 1 → ℝ)) := by
      refine measurable_pi_iff.mpr fun m => ?_
      rcases m with j | o
      · simp only [Sum.elim_inl]
        exact (PiLp.continuous_apply 2 _ j).measurable.comp hb_meas
      · simpa using hs2_meas
    exact (WithLp.measurable_toLp 2 _).comp h1
  have hθ_L2 : MemLp θ 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)) := by
    refine MemLp.of_eval_piLp fun m => ?_
    rcases m with j | o
    · exact hb_L2.eval_piLp j
    · exact (hs2 β₀ (σ ^ 2) (sq_pos_of_pos hσ)).2
  have hθ_unb : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2), ∀ m : Fin k ⊕ Fin 1,
      ∫ y, θ y m ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) =
        Sum.elim p.1 (fun _ => p.2) m := by
    filter_upwards [h_unbiased, hpos] with p hp hp2
    intro m
    rcases m with j | o
    · exact hp j
    · exact (hs2 p.1 p.2 hp2).1
  have hpsd := (result_5_14_cram_r_rao_lower hn hrank β₀ hσ hθ_meas hθ_L2 hθ_unb).1
  convert hpsd.submatrix Sum.inl using 1
  all_goals (ext j₁ j₂; rfl)

/-- ECON Result (5.14 inefficiency of the unbiased variance estimator).
Exact variance `Var[s²] = 2 σ⁴ / (n - k)` of the unbiased residual variance estimator `s²` and
strict Cramér-Rao inefficiency `2 σ⁴ / n < Var[s²]` whenever `1 ≤ k`, `k < n`, and `0 < σ`. -/
theorem result_5_14_inefficiency_unbiased_variance_estimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ :=
      fun ω => (((n - k : ℕ) : ℝ))⁻¹ * ∑ i : Fin n, (Y ω i - (X ω *ᵥ β_hat ω) i) ^ 2
    ∫ ω, sSq ω ∂P = σ ^ 2 ∧
      Var[sSq; P] = 2 * σ ^ 4 / ((n - k : ℕ) : ℝ) ∧
      2 * σ ^ 4 / (n : ℝ) < Var[sSq; P] := by
  intro β_hat sSq
  set ν : ℕ := n - k
  have hν_pos : 0 < ν := Nat.sub_pos_of_lt hkn
  have hν_real : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hkn)
  obtain ⟨hQ_law, _⟩ := theorem_5_7 hkn β hσ hX_meas hX_rank he_meas he_ind he_law hY
  let Q : Ω → ℝ := fun ω => (ν : ℝ) * sSq ω / σ ^ 2
  have hsSq_scale : sSq = fun ω => (σ ^ 2 / (ν : ℝ)) * Q ω := by
    ext ω; dsimp [Q]; field_simp [hν_real.ne', hσ.ne']
  have hQ_mean : ∫ ω, Q ω ∂P = (ν : ℝ) := by
    have hm := integral_map hQ_law.aemeasurable measurable_id.aestronglyMeasurable
    rw [hQ_law.map_eq] at hm
    exact hm.symm.trans (StatLean.MultipleTesting.integral_id_chiSquared hν_pos)
  have hQ_var : Var[Q; P] = 2 * (ν : ℝ) := by
    rw [variance_eq_integral hQ_law.aemeasurable, hQ_mean]
    have hm := integral_map hQ_law.aemeasurable
      (f := fun x : ℝ => (x - (ν : ℝ)) ^ 2)
      (by fun_prop : Measurable fun x : ℝ => (x - (ν : ℝ)) ^ 2).aestronglyMeasurable
    rw [hQ_law.map_eq] at hm
    exact hm.symm.trans (StatLean.MultipleTesting.variance_chiSquared hν_pos)
  have hsSq_mean : ∫ ω, sSq ω ∂P = σ ^ 2 := by
    rw [hsSq_scale, integral_const_mul, hQ_mean, div_mul_cancel₀ _ hν_real.ne']
  have hsSq_var : Var[sSq; P] = 2 * σ ^ 4 / (ν : ℝ) := by
    rw [hsSq_scale, variance_const_mul, hQ_var]
    field_simp [hν_real.ne']
  have hlt_n : (ν : ℝ) < (n : ℝ) := by
    dsimp [ν]
    rw [Nat.cast_sub hkn.le]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
  refine ⟨hsSq_mean, hsSq_var, ?_⟩
  rw [hsSq_var]
  exact div_lt_div_of_pos_left (by positivity) hν_real hlt_n

end Hansen_METRICS.Ch05

end
