/-
ECON Theorem 29.5. The conditional sub-Gaussian error kernel is transferred to
the sample law for the two Lasso score events and the outcome-error score event.
On these events and the two restricted-eigenvalue events the sparse rates bound
all five terms of `pr_score_remainder` and the fitted treatment quadratic form.
The treatment-error weak law and `partialLinear_ratio_of_oracle` finish the proof.
-/

import Hansen_METRICS.Ch29.PartialLinearVarianceInputs

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set StatLean.HighDimensionalStatistics Hansen_PSE.Common
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Hansen_METRICS.Ch29

set_option maxHeartbeats 4000000 in
/-- ECON Theorem 29.5. The coefficient error and the four inputs of `partialLinear_ratio_of_oracle` for the
same-sample post-regularization estimator. -/
theorem pl_full_sample_inputs_with_l1 {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (γhat ηhat : ∀ n, Ω → EuclideanSpace ℝ (Fin (p n)))
    (hmγ : ∀ n, Measurable (γhat n)) (hmη : ∀ n, Measurable (ηhat n))
    (hFit : ∀ n, 0 < n → ∀ᵐ ω ∂μ,
      let z := partialLinearArrays Z e V x β γ θ n ω
      IsLassoEstimator z.1 z.2.1 (Cγ * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (γhat n ω) ∧
      IsLassoEstimator z.1 z.2.2 (Cη * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (ηhat n ω)) :
    let T (n : ℕ) (ω : Ω) :=
      let z := partialLinearArrays Z e V x β γ θ n ω
      Real.sqrt n * (partialLinearRegression z.1 z.2.1 z.2.2 (γhat n ω) (ηhat n ω) - θ)
    let J (n : ℕ) (ω : Ω) :=
      let z := partialLinearArrays Z e V x β γ θ n ω
      let v := z.2.1 - designMap z.1 (γhat n ω)
      (n : ℝ)⁻¹ * ⟪v, v⟫_ℝ
    let D (n : ℕ) (ω : Ω) := if J n ω = 0 then 1 else J n ω
    let U (n : ℕ) (ω : Ω) := D n ω * T n ω
    (∀ n, AEMeasurable (U n) μ) ∧ (∀ n, AEMeasurable (D n) μ) ∧
      TendstoInMeasure μ
        (U - fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V (Z i ω) * e (Z i ω))
        atTop 0 ∧ TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ) ∧
      TendstoInMeasure μ (fun n ω => l1Norm (γhat n ω - γ n) +
        l1Norm (ηhat n ω - (β n + θ • γ n))) atTop (fun _ => 0) := by
  intro T J D U
  let X : ∀ n, Ω → Matrix (Fin n) (Fin (p n)) ℝ := fun n ω =>
    Matrix.of fun (i : Fin n) (j : Fin (p n)) => (x n (Z i.val ω)).ofLp j
  let ev : ∀ n, Ω → EuclideanSpace ℝ (Fin n) := fun n ω => euclideanRows (fun i => e ∘ Z i) n ω
  let Vv : ∀ n, Ω → EuclideanSpace ℝ (Fin n) := fun n ω => euclideanRows (fun i => V ∘ Z i) n ω
  let bV : ℝ := ∫ ω, V (Z 0 ω) ^ 2 ∂μ
  let Avg : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (V (Z i ω)) ^ 2
  let O : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V (Z i ω) * e (Z i ω)
  let s : ℕ → ℝ := fun n =>
    (((coefficientSupport (β n)).card + (coefficientSupport (γ n)).card : ℕ) : ℝ)
  let r : ℕ → ℝ := fun n => s n * Real.log (p n) / Real.sqrt n
  let K1 : ℝ := (3 * Cγ * Cη + 3 / 2 * |θ| * Cγ ^ 2 + 9 / 8 * (Cγ ^ 2 + Cη ^ 2) +
    9 / 4 * |θ| * Cγ ^ 2) / c ^ 2
  let K2 : ℝ := (3 * Cγ ^ 2 + 9 / 4 * Cγ ^ 2) / c ^ 2
  have hr : Tendsto r atTop (𝓝 0) := hModel.sparse
  have hb : 0 < bV := hModel.treatment_nonzero
  have hc : 0 < c := hModel.first_stage_RE.constant_pos
  have hAvg : TendstoInMeasure μ Avg atTop (fun _ => bV) :=
    partialLinear_oracle_jacobian hModel tendsto_id
  have hJ (n : ℕ) (ω : Ω) : J n ω = (n : ℝ)⁻¹ *
      ⟪(designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω),
        (designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω)⟫_ℝ := rfl
  have hT (n : ℕ) (ω : Ω) : T n ω = Real.sqrt n *
      (⟪(designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω),
        (θ • (designMap (X n ω) (γ n) + Vv n ω) + designMap (X n ω) (β n) + ev n ω) -
          designMap (X n ω) (ηhat n ω)⟫_ℝ /
      ⟪(designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω),
        (designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω)⟫_ℝ - θ) := rfl
  have hAvgI (n : ℕ) (ω : Ω) : Avg n ω = (n : ℝ)⁻¹ * ⟪Vv n ω, Vv n ω⟫_ℝ := by
    simp only [Avg, Vv]
    rw [pl_rows_inner]
    simp only [Function.comp_apply, sq]
  have hOI (n : ℕ) (hn : 0 < n) (ω : Ω) : Real.sqrt n * O n ω = ⟪Vv n ω, ev n ω⟫_ℝ := by
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    simp only [O, Vv, ev]
    rw [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul, pl_rows_inner]
    simp only [Function.comp_apply]
  -- measurability
  have hXm (n : ℕ) : Measurable (X n) :=
    pl_design_measurable hModel.sample_measurable hModel.covariate_measurable n
  have hVm (n : ℕ) : Measurable (Vv n) := pl_rows_measurable
    (fun i => hModel.treatment_error_measurable.comp (hModel.sample_measurable i)) n
  have hem (n : ℕ) : Measurable (ev n) := pl_rows_measurable
    (fun i => hModel.outcome_error_measurable.comp (hModel.sample_measurable i)) n
  have hDm1 (n : ℕ) : Measurable fun ω => designMap (X n ω) (γ n) + Vv n ω :=
    (pl_designMap_measurable (hXm n) measurable_const).add (hVm n)
  have hYm (n : ℕ) : Measurable fun ω =>
      θ • (designMap (X n ω) (γ n) + Vv n ω) + designMap (X n ω) (β n) + ev n ω :=
    (((hDm1 n).const_smul θ).add (pl_designMap_measurable (hXm n) measurable_const)).add (hem n)
  have hTm (n : ℕ) : Measurable (T n) := by
    have h := pl_regression_measurable (hXm n) (hDm1 n) (hYm n) (hmγ n) (hmη n)
    exact measurable_const.mul (h.sub measurable_const)
  have hJm (n : ℕ) : Measurable (J n) := by
    have hv : Measurable fun ω =>
        (designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω) :=
      (hDm1 n).sub (pl_designMap_measurable (hXm n) (hmγ n))
    exact measurable_const.mul (continuous_inner.measurable.comp (hv.prodMk hv))
  have hDmeas (n : ℕ) : Measurable (D n) :=
    Measurable.ite (measurableSet_eq_fun (hJm n) measurable_const) measurable_const (hJm n)
  have hUm (n : ℕ) : Measurable (U n) := (hDmeas n).mul (hTm n)
  -- good events
  let G1 : ℕ → Set Ω := fun n =>
    {ω | RestrictedEigenvalue (X n ω) (coefficientSupport (γ n)) (c ^ 2) 3}
  let G2 : ℕ → Set Ω := fun n =>
    {ω | RestrictedEigenvalue (X n ω) (coefficientSupport (β n + θ • γ n)) (c ^ 2) 3}
  let G3 : ℕ → Set Ω := fun n => {ω | linfNorm (designMap (X n ω)ᵀ (Vv n ω)) ≤
    Cγ * Real.sqrt ((n : ℝ) * Real.log (p n)) / 4}
  let G4 : ℕ → Set Ω := fun n => {ω | linfNorm (designMap (X n ω)ᵀ (ev n ω)) ≤
    Cη * Real.sqrt ((n : ℝ) * Real.log (p n)) / 4}
  let G5 : ℕ → Set Ω := fun n => {ω | linfNorm (designMap (X n ω)ᵀ (ev n ω + θ • Vv n ω)) ≤
    Cη * Real.sqrt ((n : ℝ) * Real.log (p n)) / 4}
  let G6 : ℕ → Set Ω := fun n => {ω |
    IsLassoEstimator (X n ω) (designMap (X n ω) (γ n) + Vv n ω)
      (Cγ * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n)) (γhat n ω) ∧
    IsLassoEstimator (X n ω)
      (θ • (designMap (X n ω) (γ n) + Vv n ω) + designMap (X n ω) (β n) + ev n ω)
      (Cη * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n)) (ηhat n ω)}
  let G7 : ℕ → Set Ω := fun n => {ω | dist (Avg n ω) bV < bV / 2}
  let G : ℕ → Set Ω := fun n => G1 n ∩ G2 n ∩ G3 n ∩ G4 n ∩ G5 n ∩ G6 n ∩ G7 n
  have hσ0 : (0 : ℝ) ≤ σ2 := σ2.coe_nonneg
  have hG1 : Tendsto (fun n => μ (G1 n)ᶜ) atTop (𝓝 0) :=
    pl_compl_tendsto (fun n => measurableSet_restrictedEigenvalue (hXm n) _ _ _)
      hModel.first_stage_RE.restricted_eigenvalue_probability
  have hG2 : Tendsto (fun n => μ (G2 n)ᶜ) atTop (𝓝 0) :=
    pl_compl_tendsto (fun n => measurableSet_restrictedEigenvalue (hXm n) _ _ _)
      hModel.reduced_form_RE.restricted_eigenvalue_probability
  have hG3 : Tendsto (fun n => μ (G3 n)ᶜ) atTop (𝓝 0) := by
    refine (pl_score_event_tendsto hModel hσ 0 1 Cγ hCγ (by norm_num)
      (by norm_num; linarith)).congr fun n => ?_
    congr 1
    ext ω
    simp only [G3, mem_compl_iff, mem_ofPred_eq, not_le, zero_smul, zero_add, one_smul]
    rfl
  have hG4 : Tendsto (fun n => μ (G4 n)ᶜ) atTop (𝓝 0) := by
    refine (pl_score_event_tendsto hModel hσ 1 0 Cη hCη (by norm_num)
      (by nlinarith [mul_nonneg (sq_nonneg θ) hσ0])).congr fun n => ?_
    congr 1
    ext ω
    simp only [G4, mem_compl_iff, mem_ofPred_eq, not_le, zero_smul, add_zero, one_smul]
    rfl
  have hG5 : Tendsto (fun n => μ (G5 n)ᶜ) atTop (𝓝 0) := by
    refine (pl_score_event_tendsto hModel hσ 1 θ Cη hCη (by positivity)
      (by rw [show (32 : ℝ) * ((1 ^ 2 + θ ^ 2) * σ2) = 32 * (1 + θ ^ 2) * σ2 by ring]
          exact hTuneη)).congr fun n => ?_
    congr 1
    ext ω
    simp only [G5, mem_compl_iff, mem_ofPred_eq, not_le, one_smul]
    rfl
  have hG6 : Tendsto (fun n => μ (G6 n)ᶜ) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := hFit n hn
    rw [ae_iff] at h
    exact h.symm
  have hG7 : Tendsto (fun n => μ (G7 n)ᶜ) atTop (𝓝 0) := by
    refine ((tendstoInMeasure_iff_dist.1 hAvg) (bV / 2) (half_pos hb)).congr fun n => ?_
    congr 1
    ext ω
    simp only [G7, mem_compl_iff, mem_ofPred_eq, not_lt]
  have hG : Tendsto (fun n => μ (G n)ᶜ) atTop (𝓝 0) :=
    pl_inter_compl_tendsto (pl_inter_compl_tendsto (pl_inter_compl_tendsto
      (pl_inter_compl_tendsto (pl_inter_compl_tendsto (pl_inter_compl_tendsto hG1 hG2) hG3)
        hG4) hG5) hG6) hG7
  -- the deterministic estimates on the good events
  have hsmall : ∀ᶠ n in atTop, K2 * r n < bV / 2 := by
    have h := hr.const_mul K2
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 _ (half_pos hb)
  have key : ∀ᶠ n in atTop, ∀ ω ∈ G n,
      J n ω ≠ 0 ∧ |U n ω - O n ω| ≤ K1 * r n ∧ |J n ω - Avg n ω| ≤ K2 * r n := by
    filter_upwards [eventually_gt_atTop 0, hModel.dimension_grows.eventually_ge_atTop 2, hsmall]
      with n hn hp hsm
    intro ω hω
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hω
    have hsγ : ((coefficientSupport (γ n)).card : ℝ) ≤ s n := by
      simp only [s]
      push_cast
      linarith [(Nat.cast_nonneg ((coefficientSupport (β n)).card) : (0 : ℝ) ≤ _)]
    have hsη : ((coefficientSupport (β n + θ • γ n)).card : ℝ) ≤ s n :=
      pl_support_add_card _ _ _
    obtain ⟨hE1, hE2⟩ := pl_event_estimates hn hp (X n ω) (γ n) (β n) (γhat n ω) (ηhat n ω)
      (Vv n ω) (ev n ω) hc hCγ hCη hsγ hsη h1 h2 h3 h4 h5 h6.1 h6.2
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
    have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hinv : (n : ℝ)⁻¹ ≤ (Real.sqrt n)⁻¹ := by
      rw [inv_le_inv₀ hnR hsq]
      nlinarith
    have hK2 : 0 ≤ K2 * (s n * Real.log (p n)) := by
      have hL : 0 ≤ Real.log (p n) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p n))
      have : 0 ≤ K2 := by positivity
      exact mul_nonneg this (mul_nonneg (Nat.cast_nonneg _) hL)
    have hJA : |J n ω - Avg n ω| ≤ K2 * r n := by
      rw [hJ, hAvgI, ← mul_sub, abs_mul, abs_inv, abs_of_pos hnR]
      calc _ ≤ (n : ℝ)⁻¹ * (K2 * (s n * Real.log (p n))) :=
            mul_le_mul_of_nonneg_left hE1 (inv_nonneg.2 hnR.le)
        _ ≤ (Real.sqrt n)⁻¹ * (K2 * (s n * Real.log (p n))) :=
            mul_le_mul_of_nonneg_right hinv hK2
        _ = K2 * r n := by simp only [r]; ring
    have hJpos : 0 < J n ω := by
      have h7' : |Avg n ω - bV| < bV / 2 := by rw [← Real.dist_eq]; exact h7
      have ha := abs_lt.1 h7'
      have hj := abs_le.1 hJA
      linarith
    have hJne : J n ω ≠ 0 := hJpos.ne'
    have hD : D n ω = J n ω := by simp [D, hJne]
    have hQ : ⟪(designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω),
        (designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω)⟫_ℝ ≠ 0 := by
      intro h0
      apply hJne
      rw [hJ, h0, mul_zero]
    have hUO : U n ω - O n ω = (Real.sqrt n)⁻¹ *
        (⟪(designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω),
          (θ • (designMap (X n ω) (γ n) + Vv n ω) + designMap (X n ω) (β n) + ev n ω) -
            designMap (X n ω) (ηhat n ω)⟫_ℝ -
        θ * ⟪(designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω),
          (designMap (X n ω) (γ n) + Vv n ω) - designMap (X n ω) (γhat n ω)⟫_ℝ -
        ⟪Vv n ω, ev n ω⟫_ℝ) := by
      change D n ω * T n ω - O n ω = _
      rw [hD, hJ, hT, pl_ratio_identity hn θ (O n ω) hQ, hOI n hn]
    have hUOb : |U n ω - O n ω| ≤ K1 * r n := by
      rw [hUO, abs_mul, abs_inv, abs_of_pos hsq]
      calc _ ≤ (Real.sqrt n)⁻¹ * (K1 * (s n * Real.log (p n))) :=
            mul_le_mul_of_nonneg_left hE2 (inv_nonneg.2 hsq.le)
        _ = K1 * r n := by simp only [r]; ring
    exact ⟨hJne, hUOb, hJA⟩
  refine ⟨fun n => (hUm n).aemeasurable, fun n => (hDmeas n).aemeasurable, ?_, ?_, ?_⟩
  · have hzero : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop 0 := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      simp [not_le.mpr hε]
    have hr1 : Tendsto (fun n => K1 * r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.const_mul K1
    refine pl_tendstoInMeasure_of_close hr1 hG ?_ hzero
    filter_upwards [key] with n hn ω hω
    obtain ⟨-, h2, -⟩ := hn ω hω
    change |U n ω - O n ω - 0| ≤ K1 * r n
    rw [sub_zero]
    exact h2
  · have hr2 : Tendsto (fun n => K2 * r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.const_mul K2
    refine pl_tendstoInMeasure_of_close (g := Avg) hr2 hG ?_ hAvg
    filter_upwards [key] with n hn ω hω
    obtain ⟨h1, -, h3⟩ := hn ω hω
    have hD : D n ω = J n ω := by simp [D, h1]
    rw [hD]
    exact h3

  · let L (n : ℕ) (ω : Ω) :=
      l1Norm (γhat n ω - γ n) + l1Norm (ηhat n ω - (β n + θ • γ n))
    let C := 6 * Cγ / c^2 + 6 * Cη / c^2
    have hR : Tendsto (fun n => C * r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.const_mul C
    have hzero : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop 0 := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      simp [not_le.mpr hε]
    refine pl_tendstoInMeasure_of_close (f := L) hR hG ?_ hzero
    filter_upwards [eventually_gt_atTop 0, hModel.dimension_grows.eventually_ge_atTop 4] with n hn hp
    intro ω hω
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, h6⟩, -⟩ := hω
    have hsγ : ((coefficientSupport (γ n)).card : ℝ) ≤ s n := by
      simp only [s]
      push_cast
      linarith [(Nat.cast_nonneg ((coefficientSupport (β n)).card) : (0 : ℝ) ≤ _)]
    have hsη : ((coefficientSupport (β n + θ • γ n)).card : ℝ) ≤ s n :=
      pl_support_add_card _ _ _
    have hγ := pl_lasso_l1_rate hn hp (sq_pos_of_pos hc) hCγ hsγ h1 h3 h6.1
    have hy := (pl_residual_identity (X n ω) (γ n) (β n) (γhat n ω) (ηhat n ω)
      (Vv n ω) (ev n ω) θ).2.2
    have fitη := h6.2
    rw [hy] at fitη
    have hη := pl_lasso_l1_rate hn hp (sq_pos_of_pos hc) hCη hsη h2 h5 fitη
    change |L n ω - 0| ≤ C * r n
    rw [sub_zero, abs_of_nonneg (add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _))]
    exact (add_le_add hγ hη).trans_eq (by dsimp [C, r]; ring)

/-- ECON Theorem 29.5. The four inputs of the same-sample Gaussian ratio limit. -/
theorem pl_full_sample_inputs {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (γhat ηhat : ∀ n, Ω → EuclideanSpace ℝ (Fin (p n)))
    (hmγ : ∀ n, Measurable (γhat n)) (hmη : ∀ n, Measurable (ηhat n))
    (hFit : ∀ n, 0 < n → ∀ᵐ ω ∂μ,
      let z := partialLinearArrays Z e V x β γ θ n ω
      IsLassoEstimator z.1 z.2.1 (Cγ * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (γhat n ω) ∧
      IsLassoEstimator z.1 z.2.2 (Cη * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (ηhat n ω)) :
    let T (n : ℕ) (ω : Ω) :=
      let z := partialLinearArrays Z e V x β γ θ n ω
      Real.sqrt n * (partialLinearRegression z.1 z.2.1 z.2.2 (γhat n ω) (ηhat n ω) - θ)
    let J (n : ℕ) (ω : Ω) :=
      let z := partialLinearArrays Z e V x β γ θ n ω
      let v := z.2.1 - designMap z.1 (γhat n ω)
      (n : ℝ)⁻¹ * ⟪v, v⟫_ℝ
    let D (n : ℕ) (ω : Ω) := if J n ω = 0 then 1 else J n ω
    let U (n : ℕ) (ω : Ω) := D n ω * T n ω
    (∀ n, AEMeasurable (U n) μ) ∧ (∀ n, AEMeasurable (D n) μ) ∧
      TendstoInMeasure μ
        (U - fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V (Z i ω) * e (Z i ω))
        atTop 0 ∧ TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ) := by
  intro T J D U
  obtain ⟨hUm, hDm, hU, hD, -⟩ := pl_full_sample_inputs_with_l1 μ p Z e V x β γ θ c σ2 hσ
    hModel Cγ Cη hCγ hCη hTuneγ hTuneη γhat ηhat hmγ hmη hFit
  exact ⟨hUm, hDm, hU, hD⟩

set_option maxHeartbeats 800000 in
/-- ECON Theorem 29.5. The same-sample post-regularization estimator has the
Gaussian limit with the partially linear score variance over the squared
treatment-residual second moment. -/
theorem theorem_29_5 {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (γhat ηhat : ∀ n, Ω → EuclideanSpace ℝ (Fin (p n)))
    (hmγ : ∀ n, Measurable (γhat n)) (hmη : ∀ n, Measurable (ηhat n))
    (hFit : ∀ n, 0 < n → ∀ᵐ ω ∂μ,
      let z := partialLinearArrays Z e V x β γ θ n ω
      IsLassoEstimator z.1 z.2.1 (Cγ * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (γhat n ω) ∧
      IsLassoEstimator z.1 z.2.2 (Cη * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (ηhat n ω)) :
    TendstoInDistribution (fun n ω =>
      let z := partialLinearArrays Z e V x β γ θ n ω
      Real.sqrt n * (partialLinearRegression z.1 z.2.1 z.2.2 (γhat n ω) (ηhat n ω) - θ))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 (partialLinearLimitVariance μ Z e V)) := by
  let T (n : ℕ) (ω : Ω) :=
    let z := partialLinearArrays Z e V x β γ θ n ω
    Real.sqrt n * (partialLinearRegression z.1 z.2.1 z.2.2 (γhat n ω) (ηhat n ω) - θ)
  let J (n : ℕ) (ω : Ω) :=
    let z := partialLinearArrays Z e V x β γ θ n ω
    let v := z.2.1 - designMap z.1 (γhat n ω)
    (n : ℝ)⁻¹ * ⟪v, v⟫_ℝ
  let D (n : ℕ) (ω : Ω) := if J n ω = 0 then 1 else J n ω
  let U (n : ℕ) (ω : Ω) := D n ω * T n ω
  have hD₀ (n : ℕ) (ω : Ω) : D n ω ≠ 0 := by
    by_cases h : J n ω = 0 <;> simp [D, h]
  have hEq (n : ℕ) (ω : Ω) : U n ω / D n ω = T n ω := by
    change D n ω * T n ω / D n ω = _
    exact mul_div_cancel_left₀ _ (hD₀ n ω)
  suffices hInputs : (∀ n, AEMeasurable (U n) μ) ∧ (∀ n, AEMeasurable (D n) μ) ∧
      TendstoInMeasure μ
        (U - fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V (Z i ω) * e (Z i ω))
        atTop 0 ∧ TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ) by
    have hLimit := partialLinear_ratio_of_oracle hModel (N := id) tendsto_id
      hInputs.1 hInputs.2.1 hInputs.2.2.1 hInputs.2.2.2
    simpa only [hEq, T] using hLimit
  exact pl_full_sample_inputs μ p Z e V x β γ θ c σ2 hσ hModel Cγ Cη hCγ hCη hTuneγ hTuneη
    γhat ηhat hmγ hmη hFit



set_option maxHeartbeats 3000000 in
/-- ECON Theorem 29.5. The usual HC0 estimator from the same residual
regression converges in probability to the stated asymptotic variance. -/
theorem theorem_29_5_variance_consistent {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0)
    (hσ : 0 < σ2) (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2)
    (Cγ Cη : ℝ) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hTuneγ : 32 * (σ2 : ℝ) < Cγ ^ 2)
    (hTuneη : 32 * (1 + θ ^ 2) * (σ2 : ℝ) < Cη ^ 2)
    (γhat ηhat : ∀ n, Ω → EuclideanSpace ℝ (Fin (p n)))
    (hmγ : ∀ n, Measurable (γhat n)) (hmη : ∀ n, Measurable (ηhat n))
    (hFit : ∀ n, 0 < n → ∀ᵐ ω ∂μ,
      let z := partialLinearArrays Z e V x β γ θ n ω
      IsLassoEstimator z.1 z.2.1 (Cγ * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (γhat n ω) ∧
      IsLassoEstimator z.1 z.2.2 (Cη * Real.sqrt ((n : ℝ) * Real.log (p n)) / (2 * n))
        (ηhat n ω)) :
    let z := fun n ω => partialLinearArrays Z e V x β γ θ n ω
    let v := fun n ω => (z n ω).2.1 - designMap (z n ω).1 (γhat n ω)
    let u := fun n ω => (z n ω).2.2 - designMap (z n ω).1 (ηhat n ω)
    let θhat := fun n ω =>
      partialLinearRegression (z n ω).1 (z n ω).2.1 (z n ω).2.2 (γhat n ω) (ηhat n ω)
    TendstoInMeasure μ
      (fun n ω => partialLinearHC0 (v n ω).ofLp (u n ω).ofLp (θhat n ω)) atTop
      (fun _ => (partialLinearLimitVariance μ Z e V : ℝ)) := by
  intro z v u θhat
  let J (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * ⟪v n ω, v n ω⟫_ℝ
  let D (n : ℕ) (ω : Ω) := if J n ω = 0 then 1 else J n ω
  let U (n : ℕ) (ω : Ω) := D n ω * (Real.sqrt n * (θhat n ω - θ))
  obtain ⟨-, -, hU, hD, hL⟩ := pl_full_sample_inputs_with_l1 μ p Z e V x β γ θ c σ2 hσ
    hModel Cγ Cη hCγ hCη hTuneγ hTuneη γhat ηhat hmγ hmη hFit
  have hθ : TendstoInMeasure μ (fun n ω => θhat n ω - θ) atTop (fun _ => 0) := by
    refine partialLinear_parameter_consistent (N := id) hModel tendsto_id (D := D) (U := U) hD hU ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn ω
    have hd : D n ω ≠ 0 := by by_cases hJ : J n ω = 0 <;> simp [D, hJ]
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
    change (Real.sqrt n)⁻¹ * (D n ω * (Real.sqrt n * (θhat n ω - θ))) / D n ω = _
    field_simp [hs, hd]
  let A (n : ℕ) (ω : Ω) := (1 + |θ|) *
    (l1Norm (γhat n ω - γ n) + l1Norm (ηhat n ω - (β n + θ • γ n)))
  have hA : TendstoInMeasure μ A atTop (fun _ => 0) := by
    simpa only [A, mul_zero] using
      tendstoInMeasure_comp_continuousAt_const (h := fun t : ℝ => (1 + |θ|) * t)
        (by fun_prop) hL
  refine partialLinearHC0_of_prediction (N := id) hModel tendsto_id
    (fun n => Equiv.refl (Fin n)) (fun n ω => (v n ω).ofLp) (fun n ω => (u n ω).ofLp)
    θhat A hθ hA ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  filter_upwards [ae_all_iff.mpr fun i : Fin n => pl_covariate_bounded hModel hn i.val]
    with ω hω i
  exact pl_partial_linear_prediction_bounds (z n ω).1 (γ n) (β n) (γhat n ω) (ηhat n ω)
    (euclideanRows (fun j => V ∘ Z j) n ω) (euclideanRows (fun j => e ∘ Z j) n ω)
    θ i (hω i)

end Hansen_METRICS.Ch29
