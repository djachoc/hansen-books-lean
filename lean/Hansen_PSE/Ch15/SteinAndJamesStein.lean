import Hansen_PSE.Common.Stein
import Hansen_PSE.Ch15.ChiSqIdentities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
PSE Chapter 15, Part 3: K-Dimensional Stein's Lemma and Stein-Rule / James-Stein Risk.

Formalizes Sections 15.5-15.6 of Hansen (2022):
(1) `theorem_15_4` (`theorem_15_4_lipschitz`, `theorem_15_4_contDiff`): `K`-dimensional Stein's lemma,
(2) `theorem_15_3` (`multivariateGaussian_singleton_zero`,
  `hasFDerivAt_and_trace_inv_quadForm_add_smul`, `integrable_and_integral_stein_crossTerm`):
  exact Stein-rule risk formula, dominance range `0 < c < 2 * (K - 2)`, and optimality of the
  James-Stein estimator `js V = stein V (K - 2)`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology Nat RealInnerProductSpace MatrixOrder

namespace Hansen_PSE.Ch15

/-! ### Theorem 15.4 (K-Dimensional Stein's Lemma) -/

/-- PSE Theorem 15.4.
Case (a) (`LipschitzWith L g`): for `V.PosDef` and `N = multivariateGaussian θ V`,
`x ↦ ⟪g x, V⁻¹ (x - θ)⟫` is `N`-integrable and its expectation equals
`∫ x, LinearMap.trace ℝ E (fderiv ℝ g x) ∂N`. -/
theorem theorem_15_4_lipschitz {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)} (hg : LipschitzWith L g) :
    let N := multivariateGaussian θ V
    let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
    Integrable (fun x => ⟪g x, Vinv (x - θ)⟫) N ∧
      (∫ x, ⟪g x, Vinv (x - θ)⟫ ∂N) =
        ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap ∂N :=
  stein_multivariateGaussian hV θ (Or.inl ⟨L, hg⟩)

/-- PSE Theorem 15.4.
Case (b) (`ContDiff ℝ 1 g` with `‖g ·‖` and `‖fderiv ℝ g ·‖` integrable under `N`):
`x ↦ ⟪g x, V⁻¹ (x - θ)⟫` is `N`-integrable and its expectation equals
`∫ x, LinearMap.trace ℝ E (fderiv ℝ g x) ∂N`. -/
theorem theorem_15_4_contDiff {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K))
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable (fun x => ‖g x‖) (multivariateGaussian θ V))
    (hfg_int : Integrable (fun x => ‖fderiv ℝ g x‖) (multivariateGaussian θ V)) :
    let N := multivariateGaussian θ V
    let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
    Integrable (fun x => ⟪g x, Vinv (x - θ)⟫) N ∧
      (∫ x, ⟪g x, Vinv (x - θ)⟫ ∂N) =
        ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap ∂N :=
  stein_multivariateGaussian hV θ (Or.inr ⟨hg, hg_int, hfg_int⟩)

/-- PSE Theorem 15.4.
K-dimensional Stein's lemma (`HasLaw X (multivariateGaussian θ V) μ` with `V.PosDef`):
if `g` is either `(a)` `LipschitzWith L g` or `(b)` `ContDiff ℝ 1 g` with `‖g ·‖` and
`‖fderiv ℝ g ·‖` integrable under `N = multivariateGaussian θ V`, then
`x ↦ ⟪g x, V⁻¹ (x - θ)⟫` is `N`-integrable (and `ω ↦ ⟪g (X ω), V⁻¹ (X ω - θ)⟫` is `μ`-integrable)
and `𝔼[g(X)' V⁻¹ (X - θ)] = 𝔼[tr(fderiv ℝ g (X))]`. -/
theorem theorem_15_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K))
    {X : Ω → EuclideanSpace ℝ (Fin K)}
    (hX : HasLaw X (multivariateGaussian θ V) μ)
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg : (∃ L : ℝ≥0, LipschitzWith L g) ∨
      (ContDiff ℝ 1 g ∧
        Integrable (fun x => ‖g x‖) (multivariateGaussian θ V) ∧
        Integrable (fun x => ‖fderiv ℝ g x‖) (multivariateGaussian θ V))) :
    let N := multivariateGaussian θ V
    let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
    Integrable (fun x => ⟪g x, Vinv (x - θ)⟫) N ∧
      Integrable (fun ω => ⟪g (X ω), Vinv (X ω - θ)⟫) μ ∧
      (∫ x, ⟪g x, Vinv (x - θ)⟫ ∂N) =
        ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap ∂N ∧
      (∫ ω, ⟪g (X ω), Vinv (X ω - θ)⟫ ∂μ) =
        ∫ ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g (X ω)).toLinearMap ∂μ := by
  intro N Vinv
  obtain ⟨hint_N, heq_N⟩ := stein_multivariateGaussian hV θ hg
  have hint_μ : Integrable (fun ω => ⟪g (X ω), Vinv (X ω - θ)⟫) μ := by
    change Integrable ((fun x => ⟪g x, Vinv (x - θ)⟫) ∘ X) μ
    exact (integrable_map_measure (hX.map_eq ▸ hint_N.aestronglyMeasurable) hX.aemeasurable).mp
      (hX.map_eq.symm ▸ hint_N)
  have hmeas_tr : Measurable
      (fun x : EuclideanSpace ℝ (Fin K) =>
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin K) =>
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap) =
        fun x => ∑ k : Fin K, (fderiv ℝ g x (EuclideanSpace.single k 1)) k := by
      ext x; exact trace_clm_eq_sum_apply (fderiv ℝ g x)
    rw [heq]
    refine Finset.measurable_sum _ fun k _ => ?_
    simpa [clmToMatrix_apply] using measurable_clmToMatrix_fderiv_apply g k k
  have hlhs_map : (∫ ω, ⟪g (X ω), Vinv (X ω - θ)⟫ ∂μ) = ∫ x, ⟪g x, Vinv (x - θ)⟫ ∂N := by
    have h := integral_map hX.aemeasurable (hX.map_eq ▸ hint_N.aestronglyMeasurable)
    rw [hX.map_eq] at h
    exact h.symm
  have hrhs_map :
      (∫ ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g (X ω)).toLinearMap ∂μ) =
        ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap ∂N := by
    have h := integral_map hX.aemeasurable hmeas_tr.aestronglyMeasurable
    rw [hX.map_eq] at h
    exact h.symm
  exact ⟨hint_N, hint_μ, heq_N, hlhs_map.trans (heq_N.trans hrhs_map.symm)⟩

/-! ### Theorem 15.3 (Stein-Rule Risk, Dominance Range, and Optimal Shrinkage) -/

/-- PSE Theorem 15.3.
For `1 ≤ K` and `V.PosDef`, `{0}` has measure zero under `multivariateGaussian θ V`. -/
theorem multivariateGaussian_singleton_zero {K : ℕ} (hK : 1 ≤ K)
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) :
    (multivariateGaussian θ V) {(0 : EuclideanSpace ℝ (Fin K))} = 0 := by
  have hK0 : 0 < K := by omega
  set lam := noncentrality V θ
  have hQ_meas : Measurable (quadForm V) := by
    unfold quadForm
    exact Continuous.measurable (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous)
  have hmap := StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared hV θ
  have hbind := noncentralChiSquared_eq_poisson_bind_chiSquared hK0 lam.toNNReal
  have hnc0 : StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal (Iic 0) = 0 := by
    rw [hbind, Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
    have h0 : ∀ i : ℕ, StatLean.MultipleTesting.chiSquared (K + 2 * i) (Iic 0) = 0 :=
      fun i => chiSqReal_Iic_zero (by exact_mod_cast (by omega : 0 < K + 2 * i))
    simp_rw [h0]
    exact lintegral_zero
  have hsub : ({(0 : EuclideanSpace ℝ (Fin K))} : Set (EuclideanSpace ℝ (Fin K))) ⊆
      quadForm V ⁻¹' Iic 0 := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    simp
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply hQ_meas measurableSet_Iic]
  unfold quadForm
  rw [hmap]
  exact hnc0

/-- PSE Theorem 15.3.
Fréchet derivative and trace of the smoothed Stein field `x ↦ (quadForm V x + ε)⁻¹ • x`
(`ε > 0` or `quadForm V x + ε ≠ 0` when `V.PosDef`). -/
theorem hasFDerivAt_and_trace_inv_quadForm_add_smul {K : ℕ}
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin K)} (hne : quadForm V x + ε ≠ 0) :
    let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
    let L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
      (quadForm V x + ε)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) -
        (2 / (quadForm V x + ε) ^ 2) • (innerSL ℝ (Vinv x)).smulRight x
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) => (quadForm V y + ε)⁻¹ • y) L x ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) L.toLinearMap =
        (K : ℝ) / (quadForm V x + ε) - 2 * quadForm V x / (quadForm V x + ε) ^ 2 := by
  intro Vinv L
  have hVinv_mat_sa : IsSelfAdjoint V⁻¹ := hV.inv.isHermitian
  set_option backward.isDefEq.respectTransparency false in
  have hVinv_sa : IsSelfAdjoint Vinv := hVinv_mat_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin K), ⟪u, Vinv v⟫ = ⟪Vinv u, v⟫ := fun u v => by
    have h := ContinuousLinearMap.adjoint_inner_left Vinv v u
    rw [hVinv_sa.adjoint_eq] at h
    exact h.symm
  have hQ_fd : HasFDerivAt (quadForm V) ((2 : ℝ) • innerSL ℝ (Vinv x)) x := by
    have hraw := (hasFDerivAt_id x).inner ℝ (Vinv.hasFDerivAt (x := x))
    change HasFDerivAt (quadForm V) _ x at hraw
    refine hraw.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, _root_.smul_apply,
      innerSL_apply_apply, smul_eq_mul, id_eq]
    rw [hsymm x h, real_inner_comm h (Vinv x)]
    ring
  have hadd_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) => quadForm V y + ε)
      ((2 : ℝ) • innerSL ℝ (Vinv x)) x := hQ_fd.add_const ε
  have hinv_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) => (quadForm V y + ε)⁻¹)
      (-((quadForm V x + ε) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (Vinv x))) x := by
    have hd := (hasDerivAt_inv hne).comp_hasFDerivAt x hadd_fd
    exact hd.congr_fderiv (by ext h; simp [smul_eq_mul])
  have hsmul_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) => (quadForm V y + ε)⁻¹ • y) L x := by
    have hd := hinv_fd.smul (hasFDerivAt_id x)
    refine hd.congr_fderiv ?_
    ext h i
    dsimp only [L]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, id_eq]
    ring
  refine ⟨hsmul_fd, ?_⟩
  rw [trace_clm_eq_sum_apply L]
  have hterm : ∀ k : Fin K,
      (L (EuclideanSpace.single k 1)) k =
        (quadForm V x + ε)⁻¹ - (2 / (quadForm V x + ε) ^ 2) * (Vinv x k * x k) := by
    intro k
    have hinner_single : ⟪Vinv x, EuclideanSpace.single k (1 : ℝ)⟫ = Vinv x k := by
      rw [PiLp.inner_apply]
      simp [PiLp.single_apply]
    have hs1 : (EuclideanSpace.single k (1 : ℝ)).ofLp k = 1 := by
      simp
    dsimp only [L]
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hinner_single, hs1, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_inner : ∑ k : Fin K, Vinv x k * x k = quadForm V x := by
    have h1 : ⟪x, Vinv x⟫ = ∑ k : Fin K, Vinv x k * x k := by
      simp [PiLp.inner_apply]
    exact h1.symm
  rw [hsum_inner]
  ring

/-- PSE Theorem 15.3.
Cross-moment identity via smooth `g_ε` regularization + `Theorem 15.4(b)` + Dominated Convergence:
for `3 ≤ K` and `V.PosDef`, `x ↦ (quadForm V x)⁻¹ * ⟪x, V⁻¹ (x - θ)⟫` is `N`-integrable and
its expectation equals `(K - 2) * invQuadMoment V θ`. -/
theorem integrable_and_integral_stein_crossTerm {K : ℕ} (hK : 3 ≤ K)
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) :
    let N := multivariateGaussian θ V
    let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
    Integrable (fun x => (quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫) N ∧
      (∫ x, (quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫ ∂N) =
        ((K : ℝ) - 2) * invQuadMoment V θ := by
  intro N Vinv
  obtain ⟨hint_invQ, _, _, _⟩ := integrable_and_hasSum_invQuadMoment hK hV θ
  have hA_id : Assumption15_1 N θ V id :=
    Assumption15_1.of_hasLaw_multivariateGaussian hV ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨hint_wloss, _⟩ := result_15_2_weighted_bias_variance hV θ hA_id.memLp
  have hzero_null : ∀ᵐ x : EuclideanSpace ℝ (Fin K) ∂N, x ≠ 0 := by
    rw [ae_iff]
    simpa using multivariateGaussian_singleton_zero (by omega : 1 ≤ K) hV θ
  have hcs_Vinv : ∀ x y : EuclideanSpace ℝ (Fin K),
      |⟪x, Vinv y⟫| ≤ Real.sqrt (quadForm V x) * Real.sqrt (quadForm V y) := by
    intro x y
    set B : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt V
    have hV_nn : 0 ≤ V := hV.posSemidef.nonneg
    have hB_sa : IsSelfAdjoint B := (CFC.sqrt_nonneg V).isSelfAdjoint
    have hBB : B * B = V := CFC.sqrt_mul_sqrt_self V
    have hB_unit : IsUnit B := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hV.isStrictlyPositive
    set A : Matrix (Fin K) (Fin K) ℝ := B⁻¹ with hA_def
    have hA_sa : IsSelfAdjoint A := by
      change star A = A
      rw [hA_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
        ← Matrix.star_eq_conjTranspose, hB_sa]
    have hAA : A * A = V⁻¹ := by rw [hA_def, ← Matrix.mul_inv_rev, hBB]
    let LA : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) A
    set_option backward.isDefEq.respectTransparency false in
    have hLA_sa : IsSelfAdjoint LA := hA_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
    have hLALA : LA.comp LA = Vinv := by
      change LA * LA = Vinv; dsimp only [LA, Vinv]; rw [← map_mul, hAA]
    have hinner_LA : ∀ u v : EuclideanSpace ℝ (Fin K), ⟪u, Vinv v⟫ = ⟪LA u, LA v⟫ := fun u v => by
      have h := ContinuousLinearMap.adjoint_inner_left LA (LA v) u
      rw [hLA_sa.adjoint_eq] at h
      rw [← hLALA]
      exact h.symm
    have hnorm_LA : ∀ u : EuclideanSpace ℝ (Fin K), ‖LA u‖ = Real.sqrt (quadForm V u) := fun u => by
      have hsq : ‖LA u‖ ^ 2 = quadForm V u := by
        rw [← real_inner_self_eq_norm_sq, ← hinner_LA u u]; rfl
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hinner_LA x y, ← hnorm_LA x, ← hnorm_LA y]
    exact abs_real_inner_le_norm (LA x) (LA y)
  have hreg : ∀ ε : ℝ, 0 < ε →
      (∫ x : EuclideanSpace ℝ (Fin K), (quadForm V x + ε)⁻¹ * ⟪x, Vinv (x - θ)⟫ ∂N) =
        ∫ x : EuclideanSpace ℝ (Fin K), ((K : ℝ) / (quadForm V x + ε) -
          2 * quadForm V x / (quadForm V x + ε) ^ 2) ∂N := by
    intro ε hε
    let gε : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
      fun x => (quadForm V x + ε)⁻¹ • x
    have hpos_qε : ∀ x : EuclideanSpace ℝ (Fin K), 0 < quadForm V x + ε := fun x =>
      add_pos_of_nonneg_of_pos (quadForm_nonneg hV x) hε
    have hgε_c1 : ContDiff ℝ 1 gε := by
      have hQ_c1 : ContDiff ℝ 1 (quadForm V) :=
        contDiff_id.inner ℝ Vinv.contDiff
      exact ((hQ_c1.add contDiff_const).inv fun x => (hpos_qε x).ne').smul contDiff_id
    have hgε_int : Integrable (fun x : EuclideanSpace ℝ (Fin K) => ‖gε x‖) N := by
      have hid_norm : Integrable (fun x : EuclideanSpace ℝ (Fin K) => ‖x‖) N :=
        IsGaussian.integrable_id.norm
      refine (hid_norm.const_mul ε⁻¹).mono' hgε_c1.continuous.norm.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      dsimp only [gε]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos_qε x))]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hε (le_add_of_nonneg_left (quadForm_nonneg hV x))) (norm_nonneg x)
    have hfgε_int : Integrable (fun x : EuclideanSpace ℝ (Fin K) => ‖fderiv ℝ gε x‖) N := by
      have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin K) => ‖x‖ ^ 2) N :=
        IsGaussian.memLp_two_id.norm.integrable_sq
      have hdom : Integrable
          (fun x : EuclideanSpace ℝ (Fin K) =>
            ε⁻¹ * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))‖ +
            (2 / ε ^ 2 * ‖Vinv‖) * ‖x‖ ^ 2) N :=
        (integrable_const _).fun_add (hsq_int.const_mul _)
      refine hdom.mono' (hgε_c1.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      obtain ⟨hfd, _⟩ := hasFDerivAt_and_trace_inv_quadForm_add_smul hV (hpos_qε x).ne'
      change HasFDerivAt gε _ x at hfd
      rw [hfd.fderiv]
      have hinv1 : (quadForm V x + ε)⁻¹ ≤ ε⁻¹ :=
        inv_anti₀ hε (le_add_of_nonneg_left (quadForm_nonneg hV x))
      have hinv2 : 2 / (quadForm V x + ε) ^ 2 ≤ 2 / ε ^ 2 :=
        div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hε)
          (pow_le_pow_left₀ hε.le (le_add_of_nonneg_left (quadForm_nonneg hV x)) 2)
      have hsmulR_norm : ‖(innerSL ℝ (Vinv x)).smulRight x‖ ≤ ‖Vinv‖ * ‖x‖ ^ 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
          Real.norm_eq_abs]
        calc
          |⟪Vinv x, h⟫| * ‖x‖
            ≤ (‖Vinv x‖ * ‖h‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ ((‖Vinv‖ * ‖x‖) * ‖h‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Vinv.le_opNorm x) (norm_nonneg h)) (norm_nonneg x)
          _ = ‖Vinv‖ * ‖x‖ ^ 2 * ‖h‖ := by ring
      calc
        ‖(quadForm V x + ε)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) -
            (2 / (quadForm V x + ε) ^ 2) • (innerSL ℝ (Vinv x)).smulRight x‖
          ≤ ‖(quadForm V x + ε)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))‖ +
              ‖(2 / (quadForm V x + ε) ^ 2) • (innerSL ℝ (Vinv x)).smulRight x‖ :=
            norm_sub_le _ _
        _ = (quadForm V x + ε)⁻¹ * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))‖ +
              (2 / (quadForm V x + ε) ^ 2) * ‖(innerSL ℝ (Vinv x)).smulRight x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (hpos_qε x)), abs_of_pos (div_pos two_pos (sq_pos_of_pos (hpos_qε x)))]
        _ ≤ ε⁻¹ * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))‖ +
              (2 / ε ^ 2) * (‖Vinv‖ * ‖x‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _))
              (mul_le_mul hinv2 hsmulR_norm (norm_nonneg _) (by positivity))
        _ = ε⁻¹ * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))‖ +
              (2 / ε ^ 2 * ‖Vinv‖) * ‖x‖ ^ 2 := by ring
    obtain ⟨_, heq⟩ := theorem_15_4_contDiff hV θ hgε_c1 hgε_int hfgε_int
    have hlhs : (fun x : EuclideanSpace ℝ (Fin K) => ⟪gε x, Vinv (x - θ)⟫) =
        fun x => (quadForm V x + ε)⁻¹ * ⟪x, Vinv (x - θ)⟫ := by
      ext x; simp [gε, real_inner_smul_left]
    have hrhs : (fun x : EuclideanSpace ℝ (Fin K) =>
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ gε x).toLinearMap) =
        fun x => (K : ℝ) / (quadForm V x + ε) -
          2 * quadForm V x / (quadForm V x + ε) ^ 2 := by
      ext x
      obtain ⟨hfd, htr⟩ := hasFDerivAt_and_trace_inv_quadForm_add_smul hV (hpos_qε x).ne'
      change HasFDerivAt gε _ x at hfd
      rw [hfd.fderiv, htr]
    rwa [hlhs, hrhs] at heq
  let εSeq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n => inv_pos.mpr (by positivity)
  have hε_tend : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let domL : EuclideanSpace ℝ (Fin K) → ℝ :=
    fun x => (1 / 2) * (quadForm V x)⁻¹ + (1 / 2) * wloss V θ x
  have hdomL_int : Integrable domL N :=
    (hint_invQ.const_mul (1 / 2)).fun_add (hint_wloss.const_mul (1 / 2))
  have hbound_L : ∀ x : EuclideanSpace ℝ (Fin K), x ≠ 0 → ∀ δ : ℝ, 0 ≤ δ →
      ‖(quadForm V x + δ)⁻¹ * ⟪x, Vinv (x - θ)⟫‖ ≤ domL x := by
    intro x hx0 δ hδ
    have hqx : 0 < quadForm V x := quadForm_pos hV hx0
    have hqδ : 0 < quadForm V x + δ := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hqδ)]
    have hinv_le : (quadForm V x + δ)⁻¹ ≤ (quadForm V x)⁻¹ :=
      inv_anti₀ hqx (by linarith)
    have hcs := hcs_Vinv x (x - θ)
    have h1 : (quadForm V x + δ)⁻¹ * |⟪x, Vinv (x - θ)⟫| ≤
        (Real.sqrt (quadForm V x))⁻¹ * Real.sqrt (wloss V θ x) := by
      calc
        (quadForm V x + δ)⁻¹ * |⟪x, Vinv (x - θ)⟫|
          ≤ (quadForm V x)⁻¹ * (Real.sqrt (quadForm V x) * Real.sqrt (quadForm V (x - θ))) :=
            mul_le_mul hinv_le hcs (abs_nonneg _) (inv_nonneg.mpr hqx.le)
        _ = (Real.sqrt (quadForm V x))⁻¹ * Real.sqrt (wloss V θ x) := by
            have hsq : quadForm V x = Real.sqrt (quadForm V x) * Real.sqrt (quadForm V x) :=
              (Real.mul_self_sqrt hqx.le).symm
            have hne_s : Real.sqrt (quadForm V x) ≠ 0 := (Real.sqrt_pos.mpr hqx).ne'
            unfold wloss
            conv_lhs => rw [hsq]
            field_simp [hne_s]
            rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    have hyoung : (Real.sqrt (quadForm V x))⁻¹ * Real.sqrt (wloss V θ x) ≤ domL x := by
      dsimp only [domL]
      have ha2 : ((Real.sqrt (quadForm V x))⁻¹) ^ 2 = (quadForm V x)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hqx.le]
      have hb2 : (Real.sqrt (wloss V θ x)) ^ 2 = wloss V θ x :=
        Real.sq_sqrt (quadForm_nonneg hV (x - θ))
      nlinarith [sq_nonneg ((Real.sqrt (quadForm V x))⁻¹ - Real.sqrt (wloss V θ x)), ha2, hb2]
    exact h1.trans hyoung
  have hint_cross :
      Integrable (fun x : EuclideanSpace ℝ (Fin K) => (quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫) N := by
    have hmeas : Continuous (fun x : EuclideanSpace ℝ (Fin K) => ⟪x, Vinv (x - θ)⟫) :=
      continuous_id.inner (Vinv.continuous.comp (continuous_id.sub continuous_const))
    have hQ_cont : Continuous (quadForm V) :=
      continuous_id.inner Vinv.continuous
    refine hdomL_int.mono' ((hQ_cont.measurable.inv.mul hmeas.measurable).aestronglyMeasurable) ?_
    filter_upwards [hzero_null] with x hx0
    simpa using hbound_L x hx0 0 le_rfl
  have htend_L : Tendsto
      (fun n : ℕ => ∫ x : EuclideanSpace ℝ (Fin K),
        (quadForm V x + εSeq n)⁻¹ * ⟪x, Vinv (x - θ)⟫ ∂N) atTop
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin K), (quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫ ∂N)) := by
    refine tendsto_integral_of_dominated_convergence domL ?_ hdomL_int ?_ ?_
    · intro n
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin K) =>
          (quadForm V x + εSeq n)⁻¹ * ⟪x, Vinv (x - θ)⟫) :=
        (((continuous_id.inner Vinv.continuous).add continuous_const).inv₀
          fun x => (add_pos_of_nonneg_of_pos (quadForm_nonneg hV x) (hε_pos n)).ne').mul
          (continuous_id.inner (Vinv.continuous.comp (continuous_id.sub continuous_const)))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [hzero_null] with x hx0
      exact hbound_L x hx0 (εSeq n) (hε_pos n).le
    · filter_upwards [hzero_null] with x hx0
      have hqx : quadForm V x ≠ 0 := (quadForm_pos hV hx0).ne'
      have ht1 : Tendsto (fun n : ℕ => quadForm V x + εSeq n) atTop (𝓝 (quadForm V x + 0)) :=
        tendsto_const_nhds.add hε_tend
      rw [add_zero] at ht1
      exact (ht1.inv₀ hqx).mul_const _
  let domR : EuclideanSpace ℝ (Fin K) → ℝ := fun x => ((K : ℝ) + 2) * (quadForm V x)⁻¹
  have hdomR_int : Integrable domR N := hint_invQ.const_mul ((K : ℝ) + 2)
  have htend_R : Tendsto
      (fun n : ℕ => ∫ x : EuclideanSpace ℝ (Fin K), ((K : ℝ) / (quadForm V x + εSeq n) -
        2 * quadForm V x / (quadForm V x + εSeq n) ^ 2) ∂N) atTop
      (𝓝 (((K : ℝ) - 2) * invQuadMoment V θ)) := by
    have hlim_eq : ((K : ℝ) - 2) * invQuadMoment V θ =
        ∫ x : EuclideanSpace ℝ (Fin K), ((K : ℝ) - 2) * (quadForm V x)⁻¹ ∂N := by
      rw [integral_const_mul]; rfl
    rw [hlim_eq]
    refine tendsto_integral_of_dominated_convergence domR ?_ hdomR_int ?_ ?_
    · intro n
      have hQ_cont : Continuous (quadForm V) := continuous_id.inner Vinv.continuous
      have hpos : ∀ x : EuclideanSpace ℝ (Fin K), quadForm V x + εSeq n ≠ 0 :=
        fun x => (add_pos_of_nonneg_of_pos (quadForm_nonneg hV x) (hε_pos n)).ne'
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin K) =>
          (K : ℝ) / (quadForm V x + εSeq n) -
          2 * quadForm V x / (quadForm V x + εSeq n) ^ 2) :=
        (continuous_const.div (hQ_cont.add continuous_const) hpos).sub
          ((continuous_const.mul hQ_cont).div ((hQ_cont.add continuous_const).pow 2)
            fun x => pow_ne_zero 2 (hpos x))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [hzero_null] with x hx0
      have hqx : 0 < quadForm V x := quadForm_pos hV hx0
      have hεn : 0 < εSeq n := hε_pos n
      have hqε : 0 < quadForm V x + εSeq n := by linarith
      have ht1 : |(K : ℝ) / (quadForm V x + εSeq n)| ≤ (K : ℝ) * (quadForm V x)⁻¹ := by
        rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hqx (by linarith)) (Nat.cast_nonneg K)
      have ht2 : |2 * quadForm V x / (quadForm V x + εSeq n) ^ 2| ≤ 2 * (quadForm V x)⁻¹ := by
        rw [abs_of_pos (by positivity)]
        have hsq_le : (quadForm V x) ^ 2 ≤ (quadForm V x + εSeq n) ^ 2 :=
          pow_le_pow_left₀ hqx.le (by linarith) 2
        calc
          2 * quadForm V x / (quadForm V x + εSeq n) ^ 2
            ≤ 2 * quadForm V x / (quadForm V x) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hqx) hsq_le
          _ = 2 * (quadForm V x)⁻¹ := by field_simp [hqx.ne']
      rw [Real.norm_eq_abs]
      calc
        |(K : ℝ) / (quadForm V x + εSeq n) -
            2 * quadForm V x / (quadForm V x + εSeq n) ^ 2|
          ≤ |(K : ℝ) / (quadForm V x + εSeq n)| +
              |2 * quadForm V x / (quadForm V x + εSeq n) ^ 2| := abs_sub _ _
        _ ≤ (K : ℝ) * (quadForm V x)⁻¹ + 2 * (quadForm V x)⁻¹ := add_le_add ht1 ht2
        _ = domR x := by dsimp only [domR]; ring
    · filter_upwards [hzero_null] with x hx0
      have hqx : quadForm V x ≠ 0 := (quadForm_pos hV hx0).ne'
      have ht1 : Tendsto (fun n : ℕ => quadForm V x + εSeq n) atTop (𝓝 (quadForm V x)) := by
        simpa using tendsto_const_nhds.add hε_tend
      have hc1 : Tendsto (fun n : ℕ => (K : ℝ) / (quadForm V x + εSeq n)) atTop
          (𝓝 ((K : ℝ) / quadForm V x)) :=
        tendsto_const_nhds.div ht1 hqx
      have hc2 : Tendsto (fun n : ℕ => 2 * quadForm V x / (quadForm V x + εSeq n) ^ 2) atTop
          (𝓝 (2 * quadForm V x / (quadForm V x) ^ 2)) :=
        tendsto_const_nhds.div (ht1.pow 2) (pow_ne_zero 2 hqx)
      have hlim_pt : (K : ℝ) / quadForm V x - 2 * quadForm V x / (quadForm V x) ^ 2 =
          ((K : ℝ) - 2) * (quadForm V x)⁻¹ := by
        field_simp [hqx]
      rw [← hlim_pt]
      exact hc1.sub hc2
  have htend_R' : Tendsto
      (fun n : ℕ => ∫ x : EuclideanSpace ℝ (Fin K),
        (quadForm V x + εSeq n)⁻¹ * ⟪x, Vinv (x - θ)⟫ ∂N) atTop
      (𝓝 (((K : ℝ) - 2) * invQuadMoment V θ)) :=
    htend_R.congr fun n => (hreg (εSeq n) (hε_pos n)).symm
  exact ⟨hint_cross, tendsto_nhds_unique htend_L htend_R'⟩

/-- PSE Theorem 15.3.
Stein-rule risk under `N = multivariateGaussian θ V` with `3 ≤ K`, `V.PosDef`, and `c : ℝ`:
(0) `(Q x)⁻¹` is integrable, `0 < J_K`, and `wloss V θ ∘ stein V c` is integrable.
(1) `∫ wloss V θ (stein V c x) ∂N = K - c * (2 * (K - 2) - c) * J_K`.
(2) `0 < c < 2 * (K - 2) → ∫ wloss V θ (stein V c x) ∂N < K`.
(3) `js V = stein V (K - 2)` minimizes the Stein-rule risk over all `d : ℝ`, attaining
      `K - (K - 2)² * J_K`. -/
theorem theorem_15_3 {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) (c : ℝ) :
    let N := multivariateGaussian θ V
    let J := invQuadMoment V θ
    (Integrable (fun x => (quadForm V x)⁻¹) N ∧
      0 < J ∧
      Integrable (fun x => wloss V θ (stein V c x)) N) ∧
    (∫ x, wloss V θ (stein V c x) ∂N) = (K : ℝ) - c * (2 * ((K : ℝ) - 2) - c) * J ∧
    (0 < c ∧ c < 2 * ((K : ℝ) - 2) → (∫ x, wloss V θ (stein V c x) ∂N) < (K : ℝ)) ∧
    ((∀ d : ℝ, (∫ x, wloss V θ (js V x) ∂N) ≤ ∫ x, wloss V θ (stein V d x) ∂N) ∧
      (∫ x, wloss V θ (js V x) ∂N) = (K : ℝ) - ((K : ℝ) - 2) ^ 2 * J) := by
  intro N J
  obtain ⟨hint_invQ, hJ_pos, _, _⟩ := integrable_and_hasSum_invQuadMoment hK hV θ
  have hrisk_a : ∀ a : ℝ,
      Integrable (fun x => wloss V θ (stein V a x)) N ∧
        (∫ x, wloss V θ (stein V a x) ∂N) =
          (K : ℝ) - a * (2 * ((K : ℝ) - 2) - a) * J := by
    intro a
    let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
    have hVinv_mat_sa : IsSelfAdjoint V⁻¹ := hV.inv.isHermitian
    set_option backward.isDefEq.respectTransparency false in
    have hVinv_sa : IsSelfAdjoint Vinv := hVinv_mat_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
    have hsymm : ∀ u v : EuclideanSpace ℝ (Fin K), ⟪u, Vinv v⟫ = ⟪v, Vinv u⟫ := fun u v => by
      have h := ContinuousLinearMap.adjoint_inner_left Vinv u v
      rw [hVinv_sa.adjoint_eq] at h
      rw [← h, real_inner_comm]
    have hA_id : Assumption15_1 N θ V id :=
      Assumption15_1.of_hasLaw_multivariateGaussian hV ⟨aemeasurable_id, Measure.map_id⟩
    have hint_wloss_id := (result_15_2_weighted_bias_variance hV θ hA_id.memLp).1
    have hmse_id : ∫ x, wloss V θ x ∂N = (K : ℝ) := theorem_15_1 hA_id
    obtain ⟨hint_cross, hval_cross⟩ := integrable_and_integral_stein_crossTerm hK hV θ
    have hzero_null : ∀ᵐ x ∂N, x ≠ 0 := by
      rw [ae_iff]
      simpa using multivariateGaussian_singleton_zero (by omega : 1 ≤ K) hV θ
    have hae_expand : (fun x => wloss V θ (stein V a x)) =ᵐ[N]
        fun x => (wloss V θ x - 2 * a * ((quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫)) +
          a ^ 2 * (quadForm V x)⁻¹ := by
      filter_upwards [hzero_null] with x hx0
      have hqx : quadForm V x ≠ 0 := (quadForm_pos hV hx0).ne'
      have hst : stein V a x - θ = (x - θ) - (a / quadForm V x) • x := by
        ext i
        simp only [stein, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      unfold wloss
      rw [hst]
      unfold quadForm at *
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        hsymm (x - θ) x]
      field_simp [hqx]
      ring
    have hint_wloss_x : Integrable (fun x => wloss V θ x) N := hint_wloss_id
    have hint_cross_2a :
        Integrable (fun x => 2 * a * ((quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫)) N :=
      hint_cross.const_mul (2 * a)
    have hint_diff :
        Integrable (fun x => wloss V θ x - 2 * a * ((quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫)) N :=
      hint_wloss_x.sub hint_cross_2a
    have hint_rhs : Integrable
        (fun x => (wloss V θ x - 2 * a * ((quadForm V x)⁻¹ * ⟪x, Vinv (x - θ)⟫)) +
          a ^ 2 * (quadForm V x)⁻¹) N :=
      hint_diff.fun_add (hint_invQ.const_mul (a ^ 2))
    have hint_stein : Integrable (fun x => wloss V θ (stein V a x)) N :=
      hint_rhs.congr hae_expand.symm
    refine ⟨hint_stein, ?_⟩
    rw [integral_congr_ae hae_expand,
      integral_add hint_diff (hint_invQ.const_mul (a ^ 2)),
      integral_sub hint_wloss_x hint_cross_2a,
      integral_const_mul, integral_const_mul, hmse_id, hval_cross]
    change (K : ℝ) - 2 * a * (((K : ℝ) - 2) * J) + a ^ 2 * J = _
    ring
  obtain ⟨hint_c, hval_c⟩ := hrisk_a c
  obtain ⟨_, hval_js⟩ := hrisk_a ((K : ℝ) - 2)
  have hjs_simp : (∫ x, wloss V θ (js V x) ∂N) = (K : ℝ) - ((K : ℝ) - 2) ^ 2 * J := by
    unfold js
    rw [hval_js]
    ring
  refine ⟨⟨hint_invQ, hJ_pos, hint_c⟩, hval_c, ?_, ⟨?_, hjs_simp⟩⟩
  · rintro ⟨hc0, hc1⟩
    rw [hval_c]
    have hpos_prod : 0 < c * (2 * ((K : ℝ) - 2) - c) := mul_pos hc0 (by linarith)
    nlinarith [mul_pos hpos_prod hJ_pos]
  · intro d
    rw [hjs_simp, (hrisk_a d).2]
    have hsq : ((K : ℝ) - 2) ^ 2 - d * (2 * ((K : ℝ) - 2) - d) = (d - ((K : ℝ) - 2)) ^ 2 := by
      ring
    nlinarith [sq_nonneg (d - ((K : ℝ) - 2)), hJ_pos]

/-- PSE Theorem 15.3.
Part 2 as an equivalence: for `3 ≤ K` and `V.PosDef`, the Stein-rule estimator `stein V c` has
weighted risk strictly below `K` (the risk of `θhat`) if and only if `0 < c < 2 * (K - 2)`. -/
theorem theorem_15_3_part2_iff {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) (c : ℝ) :
    (∫ x, wloss V θ (stein V c x) ∂(multivariateGaussian θ V)) < (K : ℝ) ↔
      0 < c ∧ c < 2 * ((K : ℝ) - 2) := by
  have hJ : 0 < invQuadMoment V θ := (theorem_15_3 hK hV θ c).1.2.1
  have hval : (∫ x, wloss V θ (stein V c x) ∂(multivariateGaussian θ V)) =
      (K : ℝ) - c * (2 * ((K : ℝ) - 2) - c) * invQuadMoment V θ :=
    (theorem_15_3 hK hV θ c).2.1
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  rw [hval]
  constructor
  · intro h
    have h2 : 0 < c * (2 * ((K : ℝ) - 2) - c) := by
      by_contra hneg0
      have hneg := not_lt.mp hneg0
      nlinarith [mul_nonneg (neg_nonneg.mpr hneg) hJ.le]
    rcases mul_pos_iff.mp h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact ⟨hc, by linarith⟩
    · exfalso
      linarith
  · rintro ⟨hc0, hc1⟩
    have hpos : 0 < c * (2 * ((K : ℝ) - 2) - c) := mul_pos hc0 (by linarith)
    nlinarith [mul_pos hpos hJ]

/-- PSE Theorem 15.3.
Part 3 with uniqueness: for `3 ≤ K` and `V.PosDef`, every shrinkage coefficient `d ≠ K - 2`
gives strictly larger weighted risk than the James-Stein estimator `js V = stein V (K - 2)`. -/
theorem theorem_15_3_part3_unique {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) {d : ℝ} (hd : d ≠ (K : ℝ) - 2) :
    (∫ x, wloss V θ (js V x) ∂(multivariateGaussian θ V)) <
      ∫ x, wloss V θ (stein V d x) ∂(multivariateGaussian θ V) := by
  have hJ : 0 < invQuadMoment V θ := (theorem_15_3 hK hV θ d).1.2.1
  have hvald : (∫ x, wloss V θ (stein V d x) ∂(multivariateGaussian θ V)) =
      (K : ℝ) - d * (2 * ((K : ℝ) - 2) - d) * invQuadMoment V θ :=
    (theorem_15_3 hK hV θ d).2.1
  have hjs : (∫ x, wloss V θ (js V x) ∂(multivariateGaussian θ V)) =
      (K : ℝ) - ((K : ℝ) - 2) ^ 2 * invQuadMoment V θ :=
    (theorem_15_3 hK hV θ d).2.2.2.2
  rw [hvald, hjs]
  have hsq : 0 < (d - ((K : ℝ) - 2)) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hd)))
  nlinarith [mul_pos hsq hJ]

/-- PSE Theorem 15.3.
Sharpness of `K > 2` for finiteness of `J_K`: for `K ∈ {1, 2}` and `V.PosDef`,
`x ↦ (x' V⁻¹ x)⁻¹` is not integrable under `multivariateGaussian θ V`, i.e. `J_K = +∞`. -/
theorem theorem_15_3_invQuad_not_integrable_of_le_two {K : ℕ} (hK1 : 1 ≤ K) (hK2 : K ≤ 2)
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) :
    ¬ Integrable (fun x => (quadForm V x)⁻¹) (multivariateGaussian θ V) := by
  intro hint
  have hK0 : 0 < K := by omega
  have hQ_meas : Measurable (quadForm V) := by
    unfold quadForm
    exact Continuous.measurable
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous)
  have hmap : (multivariateGaussian θ V).map (quadForm V) =
      StatLean.HypothesisTesting.noncentralChiSquared K (noncentrality V θ).toNNReal :=
    StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared hV θ
  have hint_map : Integrable (fun q : ℝ => q⁻¹) ((multivariateGaussian θ V).map (quadForm V)) :=
    (integrable_map_measure measurable_inv.aestronglyMeasurable hQ_meas.aemeasurable).mpr hint
  rw [hmap, noncentralChiSquared_eq_poisson_bind_chiSquared hK0] at hint_map
  have hle : poissonMeasure ((noncentrality V θ).toNNReal / 2) {0} •
        StatLean.MultipleTesting.chiSquared K ≤
      (poissonMeasure ((noncentrality V θ).toNNReal / 2)).bind
        (fun i : ℕ => StatLean.MultipleTesting.chiSquared (K + 2 * i)) := by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, Measure.smul_apply,
      smul_eq_mul]
    calc poissonMeasure ((noncentrality V θ).toNNReal / 2) {0} *
          StatLean.MultipleTesting.chiSquared K s
        = ∫⁻ i in {0}, StatLean.MultipleTesting.chiSquared (K + 2 * i) s
            ∂(poissonMeasure ((noncentrality V θ).toNNReal / 2)) := by
          rw [lintegral_singleton, mul_comm]
          simp
      _ ≤ ∫⁻ i, StatLean.MultipleTesting.chiSquared (K + 2 * i) s
            ∂(poissonMeasure ((noncentrality V θ).toNNReal / 2)) :=
          setLIntegral_le_lintegral _ _
  have hP0 : poissonMeasure ((noncentrality V θ).toNNReal / 2) {0} ≠ 0 := by
    rw [poissonMeasure_singleton]
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact Real.exp_pos _
  have hint_chi : Integrable (fun q : ℝ => q⁻¹) (StatLean.MultipleTesting.chiSquared K) :=
    (integrable_smul_measure hP0 (measure_ne_top _ _)).mp (hint_map.mono_measure hle)
  exact result_15_9_inverse_central_chi_square_moment_not_integrable hK1 hK2 hint_chi

/-- PSE Theorem 15.3.
For `K ∈ {1, 2}`, `V.PosDef`, and `c ≠ 0`, the Stein-rule weighted loss
`x ↦ wloss V θ (stein V c x)` is not integrable under `multivariateGaussian θ V`,
i.e. `mse = +∞`. -/
theorem theorem_15_3_wloss_not_integrable_of_le_two {K : ℕ} (hK1 : 1 ≤ K) (hK2 : K ≤ 2)
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K))
    {c : ℝ} (hc : c ≠ 0) :
    ¬ Integrable (fun x => wloss V θ (stein V c x)) (multivariateGaussian θ V) := by
  intro hint
  have hA_id : Assumption15_1 (multivariateGaussian θ V) θ V id :=
    Assumption15_1.of_hasLaw_multivariateGaussian hV ⟨aemeasurable_id, Measure.map_id⟩
  have hint_w : Integrable (fun x => wloss V θ x) (multivariateGaussian θ V) :=
    (result_15_2_weighted_bias_variance hV θ hA_id.memLp).1
  have hQ_meas : Measurable (quadForm V) := by
    unfold quadForm
    exact Continuous.measurable
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous)
  have hzero_null : ∀ᵐ x ∂(multivariateGaussian θ V), x ≠ 0 := by
    rw [ae_iff]
    simpa using multivariateGaussian_singleton_zero hK1 hV θ
  have hpar : ∀ p q : EuclideanSpace ℝ (Fin K),
      quadForm V (p + q) + quadForm V (p - q) = 2 * quadForm V p + 2 * quadForm V q := by
    intro p q
    unfold quadForm
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
      inner_sub_right, inner_sub_right]
    ring
  have hneg : ∀ p : EuclideanSpace ℝ (Fin K), quadForm V (-p) = quadForm V p := by
    intro p
    have h := quadForm_smul V (-1) p
    rw [neg_one_smul] at h
    rw [h]
    ring
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  have hbound : ∀ᵐ x ∂(multivariateGaussian θ V),
      ‖(quadForm V x)⁻¹‖ ≤ 2 / c ^ 2 * (wloss V θ (stein V c x) + wloss V θ x) := by
    filter_upwards [hzero_null] with x hx
    have hq : 0 < quadForm V x := quadForm_pos hV hx
    have hst : stein V c x - θ = (x - θ) - (c / quadForm V x) • x := by
      ext i
      simp only [stein, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hQb : quadForm V ((c / quadForm V x) • x) = c ^ 2 / quadForm V x := by
      rw [quadForm_smul, div_pow, sq (quadForm V x), div_mul_eq_mul_div,
        mul_div_mul_right _ _ hq.ne']
    have hkey : quadForm V ((c / quadForm V x) • x) ≤
        2 * quadForm V ((x - θ) - (c / quadForm V x) • x) + 2 * quadForm V (x - θ) := by
      have h1 := hpar ((c / quadForm V x) • x - (x - θ)) (x - θ)
      have h2 : 0 ≤ quadForm V ((c / quadForm V x) • x - (x - θ) - (x - θ)) :=
        quadForm_nonneg hV _
      have h4 : quadForm V ((c / quadForm V x) • x - (x - θ)) =
          quadForm V ((x - θ) - (c / quadForm V x) • x) := by
        rw [← neg_sub (x - θ) ((c / quadForm V x) • x), hneg]
      rw [sub_add_cancel, h4] at h1
      linarith
    have hw1 : wloss V θ (stein V c x) = quadForm V ((x - θ) - (c / quadForm V x) • x) := by
      unfold wloss
      rw [hst]
    have hw2 : wloss V θ x = quadForm V (x - θ) := rfl
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), hw1, hw2]
    rw [hQb] at hkey
    calc (quadForm V x)⁻¹ = (c ^ 2)⁻¹ * (c ^ 2 / quadForm V x) := by
          rw [← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_div]
      _ ≤ (c ^ 2)⁻¹ * (2 * quadForm V ((x - θ) - (c / quadForm V x) • x) +
            2 * quadForm V (x - θ)) :=
          mul_le_mul_of_nonneg_left hkey (inv_nonneg.mpr hc2.le)
      _ = 2 / c ^ 2 * (quadForm V ((x - θ) - (c / quadForm V x) • x) +
            quadForm V (x - θ)) := by ring
  have hint_inv : Integrable (fun x => (quadForm V x)⁻¹) (multivariateGaussian θ V) :=
    ((hint.add hint_w).const_mul (2 / c ^ 2)).mono' hQ_meas.inv.aestronglyMeasurable hbound
  exact theorem_15_3_invQuad_not_integrable_of_le_two hK1 hK2 hV θ hint_inv

/-- PSE Theorem 15.5.
Bounds on `J_K`: for `3 ≤ K` and `V.PosDef`,
`max (exp (-λ/2) / (K - 2), 1 / (K + λ)) ≤ J_K` (the first is the `i = 0` term of (15.7), the
second is Jensen's inequality with `E[Q] = K + λ`), hence the oracle bound
`risk(js) ≤ K - (K - 2)² / (K + λ)`. -/
theorem theorem_15_5_lower_bounds {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) :
    Real.exp (-noncentrality V θ / 2) / ((K : ℝ) - 2) ≤ invQuadMoment V θ ∧
      1 / ((K : ℝ) + noncentrality V θ) ≤ invQuadMoment V θ ∧
      (∫ x, wloss V θ (js V x) ∂(multivariateGaussian θ V)) ≤
        (K : ℝ) - ((K : ℝ) - 2) ^ 2 / ((K : ℝ) + noncentrality V θ) := by
  have hlam : 0 ≤ noncentrality V θ := noncentrality_nonneg hV θ
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hm : 0 < (K : ℝ) + noncentrality V θ := by linarith
  have hm' : (K : ℝ) + noncentrality V θ ≠ 0 := hm.ne'
  obtain ⟨hint_invQ, hJpos, _, hS⟩ := integrable_and_hasSum_invQuadMoment hK hV θ
  have h1 : Real.exp (-noncentrality V θ / 2) / ((K : ℝ) - 2) ≤ invQuadMoment V θ := by
    have h0 := le_hasSum hS 0 (fun j _ => div_nonneg (poissonWeight_nonneg hlam j) (by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith))
    simpa [poissonWeight] using h0
  have hA_id : Assumption15_1 (multivariateGaussian θ V) θ V id :=
    Assumption15_1.of_hasLaw_multivariateGaussian hV ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨hint_Q0, hdecomp⟩ :=
    result_15_2_weighted_bias_variance hV (0 : EuclideanSpace ℝ (Fin K)) hA_id.memLp
  have hint_Q : Integrable (fun x => quadForm V x) (multivariateGaussian θ V) := by
    simpa [wloss] using hint_Q0
  have hEQ : ∫ x, quadForm V x ∂(multivariateGaussian θ V) =
      (K : ℝ) + noncentrality V θ := by
    have hlhs : mse (multivariateGaussian θ V) V 0 id =
        ∫ x, quadForm V x ∂(multivariateGaussian θ V) := by
      simp [mse, wloss]
    have hb : (∫ ω, (id ω : EuclideanSpace ℝ (Fin K)) ∂(multivariateGaussian θ V)) - 0 = θ := by
      rw [sub_zero]
      exact hA_id.unbiased
    have hC : (Matrix.of fun i j => cov[fun ω => (id ω : EuclideanSpace ℝ (Fin K)) i,
        fun ω => (id ω : EuclideanSpace ℝ (Fin K)) j; multivariateGaussian θ V]) = V := by
      ext i j
      exact (hA_id.cov_eq i j).symm
    have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
    rw [← hlhs, hdecomp, hb, hC, Matrix.nonsing_inv_mul V hdet, Matrix.trace_one,
      Fintype.card_fin]
    change quadForm V θ + (K : ℝ) = (K : ℝ) + noncentrality V θ
    rw [add_comm]
    rfl
  have hzero_null : ∀ᵐ x ∂(multivariateGaussian θ V), x ≠ 0 := by
    rw [ae_iff]
    simpa using multivariateGaussian_singleton_zero (by omega : 1 ≤ K) hV θ
  have hpt : ∀ᵐ x ∂(multivariateGaussian θ V),
      2 / ((K : ℝ) + noncentrality V θ) - quadForm V x / ((K : ℝ) + noncentrality V θ) ^ 2 ≤
        (quadForm V x)⁻¹ := by
    filter_upwards [hzero_null] with x hx
    have hq : 0 < quadForm V x := quadForm_pos hV hx
    have hq' : quadForm V x ≠ 0 := hq.ne'
    have key : (quadForm V x)⁻¹ - (2 / ((K : ℝ) + noncentrality V θ) -
        quadForm V x / ((K : ℝ) + noncentrality V θ) ^ 2) =
        (quadForm V x - ((K : ℝ) + noncentrality V θ)) ^ 2 /
          (quadForm V x * ((K : ℝ) + noncentrality V θ) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (quadForm V x - ((K : ℝ) + noncentrality V θ)) ^ 2 /
        (quadForm V x * ((K : ℝ) + noncentrality V θ) ^ 2) := by positivity
    linarith
  have hint_lin : Integrable (fun x => 2 / ((K : ℝ) + noncentrality V θ) -
      quadForm V x / ((K : ℝ) + noncentrality V θ) ^ 2) (multivariateGaussian θ V) :=
    (integrable_const _).sub (hint_Q.div_const _)
  have hJ_ge : 1 / ((K : ℝ) + noncentrality V θ) ≤ invQuadMoment V θ := by
    have h := integral_mono_ae hint_lin hint_invQ hpt
    rw [integral_sub (integrable_const _) (hint_Q.div_const _), integral_const, probReal_univ,
      one_smul, integral_div, hEQ] at h
    have h2 : 2 / ((K : ℝ) + noncentrality V θ) -
        ((K : ℝ) + noncentrality V θ) / ((K : ℝ) + noncentrality V θ) ^ 2 =
        1 / ((K : ℝ) + noncentrality V θ) := by
      field_simp
      ring
    rw [h2] at h
    exact h
  have hjs : (∫ x, wloss V θ (js V x) ∂(multivariateGaussian θ V)) =
      (K : ℝ) - ((K : ℝ) - 2) ^ 2 * invQuadMoment V θ :=
    (theorem_15_3 hK hV θ ((K : ℝ) - 2)).2.2.2.2
  refine ⟨h1, hJ_ge, ?_⟩
  rw [hjs]
  have h3 : ((K : ℝ) - 2) ^ 2 / ((K : ℝ) + noncentrality V θ) =
      ((K : ℝ) - 2) ^ 2 * (1 / ((K : ℝ) + noncentrality V θ)) := by ring
  rw [h3]
  nlinarith [hJ_ge, sq_nonneg ((K : ℝ) - 2)]

end Hansen_PSE.Ch15
