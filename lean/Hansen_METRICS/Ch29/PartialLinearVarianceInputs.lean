import Hansen_METRICS.Ch29.PartialLinearVariance
import Hansen_METRICS.Ch29.PartialLinearCrossFitEvents

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open Hansen_PSE.Common StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch29

set_option maxHeartbeats 850000 in
private theorem subgaussian_of_mixture {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} [IsProbabilityMeasure ν] {K : Kernel A B} [IsMarkovKernel K]
    {W : B → ℝ} (hW : Measurable W) {c : ℝ≥0}
    (h : ∀ᵐ x ∂ν, HasSubgaussianMGF W c (K x)) :
    HasSubgaussianMGF W c (K ∘ₘ ν) := by
  let F (t : ℝ) (y : B) := Real.exp (t * W y)
  let C (t : ℝ) := Real.exp ((c : ℝ) * t^2 / 2)
  have hm (t : ℝ) : Measurable (F t) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hW)
  have hNon (t : ℝ) (y : B) : 0 ≤ F t y := (Real.exp_pos _).le
  have hL (t : ℝ) : (∫⁻ y, ENNReal.ofReal (F t y) ∂(K ∘ₘ ν)) ≤ ENNReal.ofReal (C t) := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ (hm t).ennreal_ofReal,
      Kernel.const_apply]
    calc
      _ ≤ ∫⁻ _ : A, ENNReal.ofReal (C t) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [h] with x hx
        rw [← ofReal_integral_eq_lintegral_ofReal (hx.integrable_exp_mul t)
          (Eventually.of_forall (hNon t))]
        exact ENNReal.ofReal_le_ofReal (hx.mgf_le t)
      _ = _ := by simp
  have hI (t : ℝ) : Integrable (F t) (K ∘ₘ ν) :=
    ⟨(hm t).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hNon t))).2
        ((hL t).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, fun t => ?_⟩
  change (∫ y, F t y ∂(K ∘ₘ ν)) ≤ C t
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1
  rw [ofReal_integral_eq_lintegral_ofReal (hI t) (Eventually.of_forall (hNon t))]
  exact hL t

private theorem partialLinear_subgaussian_coordinates {Ω Ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ζ] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) :
    HasSubgaussianMGF (e ∘ Z 0) σ2 μ ∧ HasSubgaussianMGF (V ∘ Z 0) σ2 μ := by
  let X (ω : Ω) := Matrix.of fun (i : Fin 1) (j : Fin (p 1)) =>
    (x 1 (Z i.val ω)).ofLp j
  let F (ω : Ω) := (euclideanRows (fun i => e ∘ Z i) 1 ω,
    euclideanRows (fun i => V ∘ Z i) 1 ω)
  have hx : Measurable X := pl_design_measurable hModel.sample_measurable hModel.covariate_measurable 1
  have he := pl_rows_measurable
    (fun i => hModel.outcome_error_measurable.comp (hModel.sample_measurable i)) 1
  have hv := pl_rows_measurable
    (fun i => hModel.treatment_error_measurable.comp (hModel.sample_measurable i)) 1
  have hf : Measurable F := he.prodMk hv
  let gE (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := z.1.ofLp 0
  let gV (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := z.2.ofLp 0
  have h1 : ∀ᵐ A ∂μ.map X, jointlySubgaussianRows (condDistrib F X μ A) σ2 := hModel.error_kernel 1
  have hE : ∀ᵐ A ∂μ.map X, HasSubgaussianMGF gE σ2 (condDistrib F X μ A) := by
    filter_upwards [h1] with A hA
    have hh := hA.2 0 1 0
    have hcoef : NNReal.mk ((1 : ℝ)^2 + 0^2) (by positivity) * σ2 = σ2 := by
      apply NNReal.eq
      change ((1 : ℝ)^2 + 0^2) * (σ2 : ℝ) = (σ2 : ℝ)
      ring
    change HasSubgaussianMGF _ (NNReal.mk ((1 : ℝ)^2 + 0^2) (by positivity) * σ2) _ at hh
    rw [hcoef] at hh
    simpa [gE] using hh
  have hV : ∀ᵐ A ∂μ.map X, HasSubgaussianMGF gV σ2 (condDistrib F X μ A) := by
    filter_upwards [h1] with A hA
    have hh := hA.2 0 0 1
    have hcoef : NNReal.mk ((0 : ℝ)^2 + 1^2) (by positivity) * σ2 = σ2 := by
      apply NNReal.eq
      change ((0 : ℝ)^2 + 1^2) * (σ2 : ℝ) = (σ2 : ℝ)
      ring
    change HasSubgaussianMGF _ (NNReal.mk ((0 : ℝ)^2 + 1^2) (by positivity) * σ2) _ at hh
    rw [hcoef] at hh
    simpa [gV] using hh
  let _ : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  have hMix := condDistrib_comp_map (μ := μ) hx.aemeasurable hf.aemeasurable
  have hmE : Measurable gE :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp measurable_fst
  have hmV : Measurable gV :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp measurable_snd
  have hUE := subgaussian_of_mixture (ν := μ.map X) (K := condDistrib F X μ) hmE hE
  have hUV := subgaussian_of_mixture (ν := μ.map X) (K := condDistrib F X μ) hmV hV
  rw [hMix] at hUE hUV
  have heF := HasSubgaussianMGF.of_map (μ := μ) (Y := F) (X := gE) hf.aemeasurable hUE
  have hvF := HasSubgaussianMGF.of_map (μ := μ) (Y := F) (X := gV) hf.aemeasurable hUV
  exact ⟨heF, hvF⟩

/-- ECON Theorems 29.5 and 29.6. The conditional error kernel implies the
integrable fourth-moment envelope used for residual variance consistency. -/
theorem partialLinear_integrable_variance_envelope {Ω Ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ζ] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) :
    Integrable (fun ω => (1 + |V (Z 0 ω)| + |e (Z 0 ω)|)^4) μ := by
  obtain ⟨he, hv⟩ := partialLinear_subgaussian_coordinates hModel
  have H₀ : MemLp (fun _ : Ω => (1 : ℝ)) (4 : ℝ≥0∞) μ := memLp_const _
  have hV : MemLp (V ∘ Z 0) (4 : ℝ≥0∞) μ := by simpa using hv.memLp 4
  have hE : MemLp (e ∘ Z 0) (4 : ℝ≥0∞) μ := by simpa using he.memLp 4
  have hH := (H₀.add hV.norm).add hE.norm
  refine hH.integrable_norm_pow'.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1 + |V (Z 0 ω)| + |e (Z 0 ω)| by positivity)]

/-- ECON Theorems 29.5 and 29.6. Lasso coefficient ℓ¹ error is controlled by
the usual sparsity rate on the score and restricted-eigenvalue events. -/
theorem pl_lasso_l1_rate {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {β b : EuclideanSpace ℝ (Fin d)} {E : EuclideanSpace ℝ (Fin n)}
    {c C s : ℝ} (hn : 0 < n) (hd : 4 ≤ d) (hc : 0 < c) (hC : 0 < C)
    (hs : ((coefficientSupport β).card : ℝ) ≤ s)
    (hRE : RestrictedEigenvalue X (coefficientSupport β) c 3)
    (hScore : linfNorm (designMap Xᵀ E) ≤ C * Real.sqrt ((n : ℝ) * Real.log d) / 4)
    (hfit : IsLassoEstimator X (designMap X β + E)
      (C * Real.sqrt ((n : ℝ) * Real.log d) / (2 * n)) b) :
    l1Norm (b - β) ≤ (6 * C / c) * (s * Real.log d / Real.sqrt n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 1 ≤ Real.log d := pl_log_ge_one hd
  have hw : 0 < Real.sqrt ((n : ℝ) * Real.log d) := Real.sqrt_pos.2 (by positivity)
  have hs₀ : 0 ≤ s := (Nat.cast_nonneg _).trans hs
  have hS : ∀ i ∉ coefficientSupport β, β.ofLp i = 0 := by
    intro j hj
    simpa [coefficientSupport] using hj
  have hScore' : (2 / (n : ℝ)) * linfNorm (designMap Xᵀ E) ≤
      C * Real.sqrt ((n : ℝ) * Real.log d) / (2 * n) := by
    refine (mul_le_mul_of_nonneg_left hScore (by positivity)).trans_eq ?_
    field_simp
    ring
  have h := (lasso_event_bounds X β b E _ hS hn hc (by positivity) hRE hScore' hfit).2.1
  have hnroot := Real.sqrt_pos.2 hnR
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
  have hlog : Real.sqrt (Real.log d) ≤ Real.log d := by
    have hs := Real.sq_sqrt (show 0 ≤ Real.log d by linarith)
    by_contra hnle
    have hpos := lt_of_not_ge hnle
    nlinarith [mul_pos (sub_pos.mpr hpos) (show 0 < Real.sqrt (Real.log d) + Real.log d by linarith)]
  have hwEq : Real.sqrt ((n : ℝ) * Real.log d) / (n : ℝ) =
      Real.sqrt (Real.log d) / Real.sqrt n := by
    rw [Real.sqrt_mul hnR.le]
    apply (div_eq_div_iff hnR.ne' hnroot.ne').2
    calc
      _ = (Real.sqrt n * Real.sqrt n) * Real.sqrt (Real.log d) := by ring
      _ = _ := by rw [hss, mul_comm]
  calc
    _ ≤ 12 * (C * Real.sqrt ((n : ℝ) * Real.log d) / (2 * n)) *
          ((coefficientSupport β).card : ℝ) / c := h
    _ = (6 * C / c) * (((coefficientSupport β).card : ℝ) * Real.sqrt (Real.log d) / Real.sqrt n) := by
      calc
        _ = (6 * C / c) * (((coefficientSupport β).card : ℝ) *
            (Real.sqrt ((n : ℝ) * Real.log d) / n)) := by ring
        _ = _ := by rw [hwEq]; ring
    _ ≤ _ := by gcongr

/-- ECON Theorems 29.5 and 29.6. A bounded design row turns an ℓ¹
coefficient error bound into a uniform prediction error bound. -/
theorem pl_abs_designMap_le_l1Norm {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin n) (hX : ∀ j, |X i j| ≤ 1) :
    |(designMap X v).ofLp i| ≤ l1Norm v := by
  change |∑ j, X i j * v.ofLp j| ≤ ∑ j, |v.ofLp j|
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hX j))


private theorem pl_const_seq_in_measure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n (_ : Ω) => a n) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.1 ha) ε hε] with n hn
  rw [show {ω : Ω | ε ≤ dist (a n) 0} = ∅ by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false]
    exact iff_false_intro (not_le_of_gt hn), measure_empty]

/-- ECON Theorems 29.5 and 29.6. The same oracle and Jacobian
approximations used for the limit theorem also give coefficient consistency. -/
theorem partialLinear_parameter_consistent {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p N : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) (hN : Tendsto N atTop atTop)
    {D U θhat : ℕ → Ω → ℝ}
    (hD : TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ))
    (hU : TendstoInMeasure μ
      (U - fun n ω => (Real.sqrt (N n))⁻¹ * ∑ i ∈ Finset.range (N n), V (Z i ω) * e (Z i ω))
      atTop 0)
    (hEq : ∀ᶠ n in atTop, ∀ ω, (Real.sqrt (N n))⁻¹ * U n ω / D n ω = θhat n ω - θ) :
    TendstoInMeasure μ (fun n ω => θhat n ω - θ) atTop (fun _ => 0) := by
  let O := fun n ω => (Real.sqrt (N n))⁻¹ * ∑ i ∈ Finset.range (N n), V (Z i ω) * e (Z i ω)
  let a := fun n => (Real.sqrt (N n))⁻¹
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  have hA := pl_const_seq_in_measure (μ := μ) ha
  have hR : TendstoInMeasure μ (fun n ω => a n * (U n ω - O n ω)) atTop (fun _ => 0) := by
    have hDiff : TendstoInMeasure μ (fun n ω => U n ω - O n ω) atTop (fun _ => 0) := hU
    have h := tendstoInMeasure_comp_continuousAt_const (h := fun q : ℝ × ℝ => q.1 * q.2)
      (by fun_prop) (tendstoInMeasure_prodMk_const hA hDiff)
    change TendstoInMeasure μ (fun n ω => a n * (U n ω - O n ω)) atTop (fun _ => (0 : ℝ) * 0) at h
    rwa [mul_zero] at h
  have hScore : Integrable ((V * e) ∘ Z 0) μ := hModel.score_square.integrable one_le_two
  have hAvg := partialLinear_sample_mean hModel.sample_measurable hModel.independent
    hModel.identical hN (fun n => Equiv.refl (Fin (N n)))
    (hModel.treatment_error_measurable.mul hModel.outcome_error_measurable) hScore
  rw [show (∫ ω, (V * e) (Z 0 ω) ∂μ) = 0 from partialLinearMeanZero hModel] at hAvg
  have hO : TendstoInMeasure μ (fun n ω => a n * O n ω) atTop (fun _ => 0) := by
    refine hAvg.congr' ?_ EventuallyEq.rfl
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun ω => ?_
    have hsq : (Real.sqrt (N n))^2 = N n := Real.sq_sqrt (Nat.cast_nonneg _)
    simp only [Fintype.card_fin, Equiv.refl_apply, Pi.mul_apply, a, O]
    rw [← mul_assoc, ← _root_.mul_inv_rev, ← pow_two, hsq]
    exact congrArg ((N n : ℝ)⁻¹ * ·)
      (Fin.sum_univ_eq_sum_range (fun j : ℕ => V (Z j ω) * e (Z j ω)) (N n))
  have hAU : TendstoInMeasure μ (fun n ω => a n * U n ω) atTop (fun _ => 0) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const (h := fun q : ℝ × ℝ => q.1 + q.2)
      (by fun_prop) (tendstoInMeasure_prodMk_const hR hO)
    simpa only [mul_sub, sub_add_cancel, zero_add] using hadd
  have hd := tendstoInMeasure_comp_continuousAt_const (h := fun q : ℝ × ℝ => q.1 / q.2)
    (continuous_fst.continuousAt.div continuous_snd.continuousAt hModel.treatment_nonzero.ne')
    (tendstoInMeasure_prodMk_const hAU hD)
  exact (by simpa only [zero_div] using hd :
    TendstoInMeasure μ (fun n ω => a n * U n ω / D n ω) atTop (fun _ => 0)).congr'
      (hEq.mono fun _ hn => Eventually.of_forall hn) EventuallyEq.rfl

/-- ECON Theorems 29.5 and 29.6. With a vanishing uniform prediction error,
the partially linear sample model gives consistency of the reported sandwich variance. -/
theorem partialLinearHC0_of_prediction {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p N : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) (hN : Tendsto N atTop atTop)
    (index : ∀ n, I n ≃ Fin (N n))
    (vhat uhat : (n : ℕ) → Ω → I n → ℝ) (θhat A : ℕ → Ω → ℝ)
    (hθ : TendstoInMeasure μ (fun n ω => θhat n ω - θ) atTop (fun _ => 0))
    (hA : TendstoInMeasure μ A atTop (fun _ => 0))
    (hFit : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ i,
      |vhat n ω i - V (Z (index n i).val ω)| ≤ A n ω ∧
      |uhat n ω i - θ * vhat n ω i - e (Z (index n i).val ω)| ≤ A n ω) :
    TendstoInMeasure μ (fun n ω => partialLinearHC0 (vhat n ω) (uhat n ω) (θhat n ω))
      atTop (fun _ => (partialLinearLimitVariance μ Z e V : ℝ)) := by
  let R := fun n ω => |A n ω| + |θhat n ω - θ|
  have hR : TendstoInMeasure μ R atTop (fun _ => 0) := by
    simpa only [R, abs_zero, zero_add] using
      (tendstoInMeasure_comp_continuousAt_const (h := fun q : ℝ × ℝ => |q.1| + |q.2|)
        (by fun_prop) (tendstoInMeasure_prodMk_const hA hθ))
  refine partialLinearHC0_tendstoInMeasure (θ := θ) hModel.sample_measurable hModel.independent
    hModel.identical hN index hModel.treatment_error_measurable hModel.outcome_error_measurable
    hModel.treatment_square.integrable_sq hModel.score_square.integrable_sq
    (partialLinear_integrable_variance_envelope hModel) hModel.treatment_nonzero
    vhat uhat θhat R hR ?_
  filter_upwards [hFit] with n hn
  filter_upwards [hn] with ω hω
  have hA' : A n ω ≤ R n ω := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  exact ⟨by dsimp [R]; positivity, le_add_of_nonneg_left (abs_nonneg _), fun i =>
    ⟨(hω i).1.trans hA', (hω i).2.trans hA'⟩⟩


/-- ECON Theorems 29.5 and 29.6. Rowwise prediction error for the
treatment fit and for the outcome residual evaluated at the true coefficient. -/
theorem pl_partial_linear_prediction_bounds {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (γ β g h : EuclideanSpace ℝ (Fin d)) (V e : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (i : Fin n) (hX : ∀ j, |X i j| ≤ 1) :
    let v := (designMap X γ + V) - designMap X g
    let u := (θ • (designMap X γ + V) + designMap X β + e) - designMap X h
    let A := (1 + |θ|) * (l1Norm (g - γ) + l1Norm (h - (β + θ • γ)))
    |v.ofLp i - V.ofLp i| ≤ A ∧ |u.ofLp i - θ * v.ofLp i - e.ofLp i| ≤ A := by
  intro v u A
  obtain ⟨hv, hu, -⟩ := pl_residual_identity X γ β g h V e θ
  have hv' : v = V - designMap X (g - γ) := hv
  have hu' : u = θ • v + (e - designMap X (h - (β + θ • γ)) + θ • designMap X (g - γ)) := by
    rw [hv']; exact hu
  let a := l1Norm (g - γ)
  let b := l1Norm (h - (β + θ • γ))
  have ha : 0 ≤ a := l1Norm_nonneg _
  have hb : 0 ≤ b := l1Norm_nonneg _
  have hab : 0 ≤ a + b := add_nonneg ha hb
  refine ⟨?_, ?_⟩
  · rw [hv']
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    rw [show V.ofLp i - (designMap X (g - γ)).ofLp i - V.ofLp i =
      -(designMap X (g - γ)).ofLp i by ring, abs_neg]
    refine (pl_abs_designMap_le_l1Norm X _ i hX).trans ?_
    change a ≤ (1 + |θ|) * (a + b)
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + |θ| by linarith [abs_nonneg θ]) hab
    linarith
  · rw [hu']
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show θ * v.ofLp i +
        (e.ofLp i - (designMap X (h - (β + θ • γ))).ofLp i +
          θ * (designMap X (g - γ)).ofLp i) - θ * v.ofLp i - e.ofLp i =
        -(designMap X (h - (β + θ • γ))).ofLp i +
          θ * (designMap X (g - γ)).ofLp i by ring]
    calc
      _ ≤ |-(designMap X (h - (β + θ • γ))).ofLp i| +
          |θ * (designMap X (g - γ)).ofLp i| := abs_add_le _ _
      _ ≤ b + |θ| * a := by
        rw [abs_neg, abs_mul]
        exact add_le_add (pl_abs_designMap_le_l1Norm X _ i hX)
          (mul_le_mul_of_nonneg_left (pl_abs_designMap_le_l1Norm X _ i hX) (abs_nonneg _))
      _ ≤ A := by
        change b + |θ| * a ≤ (1 + |θ|) * (a + b)
        nlinarith [mul_nonneg (abs_nonneg θ) hb]

end Hansen_METRICS.Ch29
