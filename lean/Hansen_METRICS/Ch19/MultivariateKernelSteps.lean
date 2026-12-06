import Hansen_METRICS.Ch19.MultivariateKernelBias

/-! The setting of the multivariate kernel regression limit, kernel-sum algebra, the
negligibility of centered remainders, and the Nadaraya-Watson limit. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics
open scoped Topology ENNReal Asymptotics

namespace Hansen_METRICS.Ch19

variable {d : ℕ}

/-! ### Kernel-sum algebra -/

section Algebra

variable {Ω Z : Type*} {Zs : ℕ → Ω → Z} {H : ℕ → ℝ}

theorem nks_add (V W : ℕ → Z → ℝ) (n : ℕ) (ω : Ω) :
    normalizedKernelSum Zs H V n ω + normalizedKernelSum Zs H W n ω =
      normalizedKernelSum Zs H (fun n z => V n z + W n z) n ω := by
  simp only [normalizedKernelSum, Finset.sum_add_distrib, mul_add]

theorem nks_mul_const (V : ℕ → Z → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    normalizedKernelSum Zs H V n ω * c = normalizedKernelSum Zs H (fun n z => V n z * c) n ω := by
  simp only [normalizedKernelSum, Finset.sum_mul, mul_assoc]

theorem nks_congr {V W : ℕ → Z → ℝ} {n : ℕ} (h : ∀ z, V n z = W n z) (ω : Ω) :
    normalizedKernelSum Zs H V n ω = normalizedKernelSum Zs H W n ω := by
  simp only [normalizedKernelSum, h]

theorem nks_linear_comb {ι : Type*} [Fintype ι] (V : ι → ℕ → Z → ℝ) (β : ι → ℝ) (n : ℕ)
    (ω : Ω) : ∑ l, normalizedKernelSum Zs H (V l) n ω * β l =
      normalizedKernelSum Zs H (fun n z => ∑ l, V l n z * β l) n ω := by
  simp only [normalizedKernelSum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem measurable_nks [MeasurableSpace Ω] [MeasurableSpace Z] (hZ : ∀ i, Measurable (Zs i))
    {V : ℕ → Z → ℝ} {n : ℕ} (hV : Measurable (V n)) :
    Measurable (normalizedKernelSum Zs H V n) := by
  unfold normalizedKernelSum
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hV.comp (hZ i))

end Algebra

theorem measurable_matrix_inv_entry {β ι : Type*} [MeasurableSpace β] [Fintype ι]
    [DecidableEq ι] {G : β → Matrix ι ι ℝ} (hG : Measurable G) (k l : ι) :
    Measurable (fun ω => (G ω)⁻¹ k l) := by
  have hdet : Measurable (fun ω => (G ω).det) := (continuous_id.matrix_det).measurable.comp hG
  have hadj : Measurable (fun ω => (G ω).adjugate k l) :=
    ((continuous_id.matrix_adjugate).measurable.comp hG).eval_matrix
  have heq : (fun ω => (G ω)⁻¹ k l) = fun ω => ((G ω).det)⁻¹ * (G ω).adjugate k l := by
    funext ω
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp [Matrix.smul_apply]
  rw [heq]
  exact hdet.inv.mul hadj

/-! ### Design coordinates -/

/-- ECON Proposition 19.1. The local linear design coordinates: intercept and scaled slopes. -/
def mvCoord : Option (Fin d) → (Fin d → ℝ) → ℝ
  | none, _ => 1
  | some j, u => u j

theorem measurable_mvCoord (k : Option (Fin d)) : Measurable (mvCoord k) := by
  cases k with
  | none => exact measurable_const
  | some j => exact measurable_pi_apply j

theorem abs_mvCoord_le {r : ℝ} {u : Fin d → ℝ} (hu : ∀ j, |u j| ≤ r) (k : Option (Fin d)) :
    |mvCoord k u| ≤ |r| + 1 := by
  cases k with
  | none =>
    simp only [mvCoord, abs_one]
    linarith [abs_nonneg r]
  | some j =>
    exact (hu j).trans (by linarith [le_abs_self r])

/-! ### The setting -/

/-- ECON Proposition 19.1. The hypotheses of the multivariate kernel regression limit. -/
structure MvSetting19 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ) (f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (K : ℝ → ℝ) (r B : ℝ)
    (h : ℕ → Fin d → ℝ) : Prop where
  sample : MvSample19 P Z f m σ₂ N
  mem : x ∈ N
  density_pos : 0 < f x
  regression_C2 : ContDiffOn ℝ 2 m N
  density_C1 : ContDiffOn ℝ 1 f N
  variance_cont : ContinuousAt σ₂ x
  moment : ∃ p : ℝ, 2 < p ∧ ∃ C : ℝ, 0 ≤ C ∧
    let R := fun ω => N.indicator (fun _ => |(Z 0 ω).2 - m (Z 0 ω).1| ^ p) (Z 0 ω).1
    Integrable R P ∧ ∀ᵐ ω ∂P, (P[R | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω ≤ C
  kernel : Kernel19 K r B
  bandwidth_pos : ∀ n j, 0 < h n j
  bandwidth_zero : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)
  mass : Tendsto (fun n : ℕ => (n : ℝ) * ∏ j, h n j) atTop atTop
  rate : (fun n : ℕ => (n : ℝ) * (∏ j, h n j) * (∑ j, h n j ^ 2) ^ 2) =O[atTop]
    (fun _ : ℕ => (1 : ℝ))

namespace MvSetting19

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ} {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
  {N : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {K : ℝ → ℝ} {r B : ℝ}
  {h : ℕ → Fin d → ℝ}

omit [IsProbabilityMeasure P] in
theorem fcont (hT : MvSetting19 P Z f m σ₂ N x K r B h) : ContinuousAt f x :=
  (hT.density_C1.contDiffAt (hT.sample.open_set.mem_nhds hT.mem)).continuousAt

omit [IsProbabilityMeasure P] in
theorem mass_pos (hT : MvSetting19 P Z f m σ₂ N x K r B h) (n : ℕ) : 0 < ∏ j, h n j :=
  Finset.prod_pos fun j _ => hT.bandwidth_pos n j

omit [IsProbabilityMeasure P] in
theorem cap_pos (hT : MvSetting19 P Z f m σ₂ N x K r B h) : 0 ≤ B :=
  kernel19_cap_nonneg hT.kernel

omit [IsProbabilityMeasure P] in
theorem radius_pos (hT : MvSetting19 P Z f m σ₂ N x K r B h) : 0 < r :=
  hT.kernel.radius_positive

omit [IsProbabilityMeasure P] in
/-- ECON Proposition 19.1. The root effective sample size times the squared bandwidth sum stays bounded. -/
theorem scale_bound (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    ∃ C, ∀ᶠ n : ℕ in atTop, Real.sqrt ((n : ℝ) * ∏ j, h n j) * ∑ j, h n j ^ 2 ≤ C := by
  obtain ⟨c, hc⟩ := hT.rate.bound
  refine ⟨Real.sqrt c, ?_⟩
  filter_upwards [hc] with n hn
  have hpos : 0 ≤ (n : ℝ) * ∏ j, h n j := mul_nonneg (Nat.cast_nonneg _) (hT.mass_pos n).le
  have hs : 0 ≤ ∑ j, h n j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
    abs_of_nonneg (mul_nonneg hpos (sq_nonneg _))] at hn
  rw [← Real.sqrt_sq hs, ← Real.sqrt_mul hpos]
  exact Real.sqrt_le_sqrt hn

theorem root_nonneg (n : ℕ) : 0 ≤ Real.sqrt ((n : ℝ) * ∏ j, h n j) := Real.sqrt_nonneg _

/-- ECON Proposition 19.1. The residual CLT for a bounded box-supported weight. -/
theorem clt (hT : MvSetting19 P Z f m σ₂ N x K r B h) {G : (Fin d → ℝ) → ℝ}
    (hG : Measurable G) (hGs : BoxSupported r G) {C : ℝ} (hGb : ∀ u, ‖G u‖ ≤ C) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      normalizedKernelSum Z (fun n => ∏ j, h n j)
        (fun n z => G (mvOffset (h n) x z.1) * (z.2 - m z.1)) n ω)
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 ((∫ u, G u ^ 2) * (f x * σ₂ x)).toNNReal) :=
  hT.sample.weighted_residual_clt hT.mem hT.fcont hT.variance_cont hT.bandwidth_pos
    hT.bandwidth_zero hT.mass hG hGs (fun u => (hGb u).trans (le_abs_self C |>.trans
      (le_add_of_nonneg_right zero_le_one))) (by positivity : 0 < |C| + 1) hT.moment

omit [IsProbabilityMeasure P] in
theorem measurable_residual_sum (hT : MvSetting19 P Z f m σ₂ N x K r B h)
    {G : (Fin d → ℝ) → ℝ} (hG : Measurable G) (n : ℕ) :
    Measurable (fun ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      normalizedKernelSum Z (fun n => ∏ j, h n j)
        (fun n z => G (mvOffset (h n) x z.1) * (z.2 - m z.1)) n ω) := by
  refine measurable_const.mul (measurable_nks hT.sample.measurable_pair ?_)
  exact (hG.comp ((measurable_mvOffset _ x).comp measurable_fst)).mul
    (measurable_snd.sub (hT.sample.regression_measurable.comp measurable_fst))

theorem tight (hT : MvSetting19 P Z f m σ₂ N x K r B h) {G : (Fin d → ℝ) → ℝ}
    (hG : Measurable G) (hGs : BoxSupported r G) {C : ℝ} (hGb : ∀ u, ‖G u‖ ≤ C) :
    IsBoundedInProb (fun _ => P) (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      normalizedKernelSum Z (fun n => ∏ j, h n j)
        (fun n z => G (mvOffset (h n) x z.1) * (z.2 - m z.1)) n ω) :=
  isBoundedInProb_of_tendstoInDistribution (hT.clt hG hGs hGb)
    (fun n => hT.measurable_residual_sum hG n)

theorem weak (hT : MvSetting19 P Z f m σ₂ N x K r B h) {Φ : (Fin d → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hs : BoxSupported r Φ) {C : ℝ} (hb : ∀ u, ‖Φ u‖ ≤ C) :
    TendstoInMeasure P (normalizedKernelSum Z (fun n => ∏ j, h n j)
      (fun n z => Φ (mvOffset (h n) x z.1))) atTop (fun _ => (∫ u, Φ u) * f x) :=
  hT.sample.weak_law hT.mem hT.fcont hT.bandwidth_pos hT.bandwidth_zero hT.mass hΦ hs hb

/-- ECON Proposition 19.1. A centered kernel sum whose remainder vanishes uniformly on the
shrinking box is negligible at the root effective sample size. -/
theorem negligible (hT : MvSetting19 P Z f m σ₂ N x K r B h) {Φ : (Fin d → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hs : BoxSupported r Φ) {C : ℝ} (hb : ∀ u, ‖Φ u‖ ≤ C)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ n, Measurable (g n))
    (hV2 : ∀ n, MemLp (fun ω => Φ (mvOffset (h n) x (Z 0 ω).1) * g n (Z 0 ω).1) 2 P)
    (hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : Fin d → ℝ, (∀ j, |u j| ≤ r) →
      |g n (mvPoint (h n) x u)| ≤ ε) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      (normalizedKernelSum Z (fun n => ∏ j, h n j)
        (fun n z => Φ (mvOffset (h n) x z.1) * g n z.1) n ω -
        (∏ j, h n j)⁻¹ * ∫ ω, Φ (mvOffset (h n) x (Z 0 ω).1) * g n (Z 0 ω).1 ∂P))
      atTop (fun _ => 0) := by
  have hS := hT.sample
  have hX : Measurable (fun ω => (Z 0 ω).1) := measurable_fst.comp (hS.measurable_pair 0)
  have hVm : ∀ n, Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
      Φ (mvOffset (h n) x z.1) * g n z.1) := fun n =>
    (hΦ.comp ((measurable_mvOffset _ x).comp measurable_fst)).mul ((hg n).comp measurable_fst)
  refine scaled_centered_negligible hS.independent hS.ident_distrib hT.mass_pos hVm hV2 ?_
  -- the normalized second moment vanishes
  have hΦ2 : Measurable (fun u => Φ u ^ 2) := hΦ.pow_const 2
  have hs2 : BoxSupported r (fun u => Φ u ^ 2) := fun u hu => by simp [hs u hu]
  have hb2 : ∀ u, ‖Φ u ^ 2‖ ≤ C ^ 2 := fun u => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb u) 2
  have hsec := hS.mean_tendsto hT.mem hT.fcont hT.bandwidth_pos hT.bandwidth_zero hΦ2 hs2 hb2
    (measurable_const (a := (1 : ℝ))) continuousAt_const
  simp only [mul_one, one_mul] at hsec
  set M := (∫ u, Φ u ^ 2) * f x + 1
  have hM : ∀ᶠ n in atTop, (∏ j, h n j)⁻¹ * ∫ ω, Φ (mvOffset (h n) x (Z 0 ω).1) ^ 2 ∂P ≤ M :=
    hsec.eventually (eventually_le_nhds (lt_add_one _))
  have hM0 : 0 < M := by
    have h1 : 0 ≤ ∫ u, Φ u ^ 2 := integral_nonneg fun u => sq_nonneg _
    have h2 := hT.density_pos.le
    simp only [M]
    positivity
  have hnonneg : ∀ n, 0 ≤ (∏ j, h n j)⁻¹ *
      ∫ ω, ((fun z : EuclideanSpace ℝ (Fin d) × ℝ => Φ (mvOffset (h n) x z.1) * g n z.1) (Z 0 ω))
        ^ 2 ∂P := fun n =>
    mul_nonneg (inv_nonneg.mpr (hT.mass_pos n).le) (integral_nonneg fun ω => sq_nonneg _)
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hnonneg n), fun a ha => ?_⟩
  set ε := min 1 (a / (2 * M)) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  filter_upwards [hsmall ε hε, hM] with n hn hnM
  have hpos := hT.mass_pos n
  have hbound : ∀ ω, ((fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
      Φ (mvOffset (h n) x z.1) * g n z.1) (Z 0 ω)) ^ 2 ≤
      ε ^ 2 * Φ (mvOffset (h n) x (Z 0 ω).1) ^ 2 := by
    intro ω
    simp only
    by_cases hu : ∃ j, r < |mvOffset (h n) x (Z 0 ω).1 j|
    · rw [hs _ hu]
      simp
    · push Not at hu
      have := hn _ hu
      rw [mvPoint_mvOffset (fun j => (hT.bandwidth_pos n j).ne')] at this
      rw [mul_pow, mul_comm (ε ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs (g n _)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hi2 : Integrable (fun ω => Φ (mvOffset (h n) x (Z 0 ω).1) ^ 2) P :=
    (memLp_top_of_bound ((hΦ2.comp ((measurable_mvOffset _ x).comp hX)).aestronglyMeasurable)
      (C ^ 2) (Eventually.of_forall fun ω => hb2 _)).integrable le_top
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    (hi2.const_mul (ε ^ 2)) (Eventually.of_forall hbound)
  rw [integral_const_mul] at hmono
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ a / (2 * M) := min_le_right _ _
  calc (∏ j, h n j)⁻¹ * ∫ ω, ((fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
        Φ (mvOffset (h n) x z.1) * g n z.1) (Z 0 ω)) ^ 2 ∂P
      ≤ (∏ j, h n j)⁻¹ * (ε ^ 2 * ∫ ω, Φ (mvOffset (h n) x (Z 0 ω).1) ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpos.le)
    _ = ε ^ 2 * ((∏ j, h n j)⁻¹ * ∫ ω, Φ (mvOffset (h n) x (Z 0 ω).1) ^ 2 ∂P) := by ring
    _ ≤ ε * M := by
        have h1 : ε ^ 2 ≤ ε := by nlinarith
        have h2 : 0 ≤ (∏ j, h n j)⁻¹ * ∫ ω, Φ (mvOffset (h n) x (Z 0 ω).1) ^ 2 ∂P :=
          mul_nonneg (inv_nonneg.mpr hpos.le) (integral_nonneg fun ω => sq_nonneg _)
        calc ε ^ 2 * _ ≤ ε * _ := mul_le_mul_of_nonneg_right h1 h2
          _ ≤ ε * M := mul_le_mul_of_nonneg_left hnM hε.le
    _ ≤ a / (2 * M) * M := mul_le_mul_of_nonneg_right hε2 hM0.le
    _ = a / 2 := by field_simp
    _ < a := by linarith

omit [IsProbabilityMeasure P] in
/-- ECON Proposition 19.1. The expectation of a box-supported weight in scaled coordinates, eventually. -/
theorem expectation (hT : MvSetting19 P Z f m σ₂ N x K r B h) {Φ : (Fin d → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hs : BoxSupported r Φ) {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ n, Measurable (g n)) :
    ∀ᶠ n in atTop, (∏ j, h n j)⁻¹ * ∫ ω, Φ (mvOffset (h n) x (Z 0 ω).1) * g n (Z 0 ω).1 ∂P =
      ∫ u, Φ u * g n (mvPoint (h n) x u) * f (mvPoint (h n) x u) := by
  have hS := hT.sample
  have hX : Measurable (Prod.fst ∘ Z 0) := measurable_fst.comp (hS.measurable_pair 0)
  filter_upwards [hS.eventually_supp hT.mem hT.bandwidth_zero hs] with n hn
  have hE := mv_expectation hX hS.density_measurable hS.density_nonnegative hS.density hΦ (hg n)
    (hT.bandwidth_pos n) hn
  change (∏ j, h n j)⁻¹ * ∫ ω, Φ (mvOffset (h n) x ((Prod.fst ∘ Z 0) ω)) *
    g n ((Prod.fst ∘ Z 0) ω) ∂P = _
  rw [hE, ← mul_assoc, inv_mul_cancel₀ (hT.mass_pos n).ne', one_mul]

/-- ECON Proposition 19.1. `Φ(offset) · m(X)` is square integrable for a bounded weight. -/
theorem memLp_weight_mean (hT : MvSetting19 P Z f m σ₂ N x K r B h) {Φ : (Fin d → ℝ) → ℝ}
    (hΦ : Measurable Φ) {C : ℝ} (hb : ∀ u, ‖Φ u‖ ≤ C) (n : ℕ) :
    MemLp (fun ω => Φ (mvOffset (h n) x (Z 0 ω).1) * m (Z 0 ω).1) 2 P := by
  have hX : Measurable (fun ω => (Z 0 ω).1) := measurable_fst.comp (hT.sample.measurable_pair 0)
  have hb' : MemLp (fun ω => Φ (mvOffset (h n) x (Z 0 ω).1)) ⊤ P :=
    memLp_top_of_bound ((hΦ.comp ((measurable_mvOffset _ x).comp hX)).aestronglyMeasurable) C
      (Eventually.of_forall fun ω => hb _)
  have hm2 : MemLp (fun ω => m (Z 0 ω).1) 2 P := MvSample19.mean_memLp hT.sample
  exact MemLp.mul (p := ⊤) (q := 2) hb' hm2

/-- ECON Proposition 19.1. A bounded measurable function of the design is square integrable. -/
theorem memLp_of_abs_le (hT : MvSetting19 P Z f m σ₂ N x K r B h)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ v, |F v| ≤ C) :
    MemLp (fun ω => F (Z 0 ω).1) 2 P := by
  have hX : Measurable (fun ω => (Z 0 ω).1) := measurable_fst.comp (hT.sample.measurable_pair 0)
  exact memLp_of_bounded (a := -C) (b := C) (Eventually.of_forall fun ω => abs_le.mp (hb _))
    (hF.comp hX).aestronglyMeasurable 2

omit [IsProbabilityMeasure P] in
theorem measurable_nwSum (hT : MvSetting19 P Z f m σ₂ N x K r B h)
    {V : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hV : ∀ n, Measurable (V n)) (n : ℕ) :
    Measurable (normalizedKernelSum Z (fun n => ∏ j, h n j) V n) :=
  measurable_nks hT.sample.measurable_pair (hV n)

/-! ### The Nadaraya-Watson limit -/

set_option maxHeartbeats 1600000 in
/-- ECON Proposition 19.1. The Nadaraya-Watson part, written with normalized kernel sums. -/
theorem nw_limit (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      (normalizedKernelSum Z (fun n => ∏ j, h n j)
          (fun n z => piKernel K (mvOffset (h n) x z.1) * z.2) n ω /
        normalizedKernelSum Z (fun n => ∏ j, h n j)
          (fun n z => piKernel K (mvOffset (h n) x z.1)) n ω - m x -
        ∑ j, h n j ^ 2 * (fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.basisFun (Fin d) ℝ j)
          (EuclideanSpace.basisFun (Fin d) ℝ j) / 2 +
          fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) *
            fderiv ℝ m x (EuclideanSpace.basisFun (Fin d) ℝ j) / f x)))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 ((kernelRoughness K) ^ d * σ₂ x / f x).toNNReal) := by
  have hS := hT.sample
  have hK := hT.kernel
  have hfx := hT.density_pos
  have hf0 : f x ≠ 0 := hfx.ne'
  have hBd : ∀ u : Fin d → ℝ, ‖piKernel K u‖ ≤ B ^ d := fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u)]; exact piKernel_le hK u
  have hKm := piKernel_measurable (d := d) hK
  have hKs := piKernel_box (d := d) hK
  set c : Fin d → ℝ := fun j => fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.basisFun (Fin d) ℝ j)
    (EuclideanSpace.basisFun (Fin d) ℝ j) / 2 + fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) *
      fderiv ℝ m x (EuclideanSpace.basisFun (Fin d) ℝ j) / f x with hc
  let H : ℕ → ℝ := fun n => ∏ j, h n j
  let A : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) * ∏ j, h n j)
  let b : ℕ → ℝ := fun n => ∑ j, h n j ^ 2 * c j
  let S0 := normalizedKernelSum Z H (fun n z => piKernel K (mvOffset (h n) x z.1))
  let SY := normalizedKernelSum Z H (fun n z => piKernel K (mvOffset (h n) x z.1) * z.2)
  let SE := normalizedKernelSum Z H (fun n z => piKernel K (mvOffset (h n) x z.1) * (z.2 - m z.1))
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n v => m v - m x - b n
  let Mb := normalizedKernelSum Z H (fun n z => piKernel K (mvOffset (h n) x z.1) * g n z.1)
  let T0 := fun n ω => A n * SE n ω
  -- the base Gaussian limit
  have hBase : TendstoInDistribution (fun n ω => T0 n ω / f x) atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 ((kernelRoughness K) ^ d * σ₂ x / f x).toNNReal) := by
    have hG : Measurable (fun u : Fin d → ℝ => piKernel K u / f x) := hKm.div_const _
    have hGs : BoxSupported r (fun u : Fin d → ℝ => piKernel K u / f x) := fun u hu => by
      simp [hKs u hu]
    have hGb : ∀ u : Fin d → ℝ, ‖piKernel K u / f x‖ ≤ B ^ d / f x := fun u => by
      rw [norm_div, Real.norm_eq_abs (f x), abs_of_pos hfx]
      exact div_le_div_of_nonneg_right (hBd u) hfx.le
    have hC := hT.clt hG hGs hGb
    have hv : (∫ u : Fin d → ℝ, (piKernel K u / f x) ^ 2) * (f x * σ₂ x) =
        (kernelRoughness K) ^ d * σ₂ x / f x := by
      simp_rw [div_pow, integral_div, piKernel_roughness]
      field_simp
    rw [hv] at hC
    refine hC.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [T0, SE, A, H, normalizedKernelSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- the design density estimate
  have hS0 : TendstoInMeasure P S0 atTop (fun _ => f x) := by
    have := hT.weak hKm hKs hBd
    rwa [piKernel_mass hK, one_mul] at this
  -- tightness of the residual sum
  have hT0 : IsBoundedInProb (fun _ => P) T0 := hT.tight hKm hKs hBd
  -- the bias remainder
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (hS.regression_measurable.sub_const _).sub_const _
  have hAM : TendstoInMeasure P (fun n ω => A n * Mb n ω) atTop (fun _ => 0) := by
    have hV2 : ∀ n, MemLp (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) * g n (Z 0 ω).1)
        2 P := by
      intro n
      have h1 := hT.memLp_weight_mean hKm hBd n
      have h2 := hT.memLp_of_abs_le (F := fun v => piKernel K (mvOffset (h n) x v) * (m x + b n))
        ((hKm.comp (measurable_mvOffset _ x)).mul_const _) (C := B ^ d * |m x + b n|)
        (fun v => by
          rw [abs_mul, abs_of_nonneg (piKernel_nonneg hK _)]
          exact mul_le_mul_of_nonneg_right (piKernel_le hK _) (abs_nonneg _))
      have heq : (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) * g n (Z 0 ω).1) =
          (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) * m (Z 0 ω).1) -
          (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) * (m x + b n)) := by
        funext ω
        simp only [g, Pi.sub_apply]
        ring
      rw [heq]
      exact h1.sub h2
    have hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : Fin d → ℝ, (∀ j, |u j| ≤ r) →
        |g n (mvPoint (h n) x u)| ≤ ε := by
      intro ε hε
      have hmc : ContinuousAt m x :=
        hT.regression_C2.continuousOn.continuousAt (hS.open_set.mem_nhds hT.mem)
      obtain ⟨δ, hδ, hb⟩ := locSmall_of_continuousAt hmc (ε / 2) (half_pos hε)
      have hbt : Tendsto b atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset (Fin d))
          (fun j _ => ((hT.bandwidth_zero j).pow 2).mul_const (c j))
        simpa [b] using this
      filter_upwards [near_box hδ hb hT.bandwidth_zero r,
        hbt.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with n hn hbn u hu
      have h1 := hn u hu
      rw [← mvPoint_eq_shift] at h1
      rw [Real.dist_eq, sub_zero] at hbn
      simp only [g]
      calc |m (mvPoint (h n) x u) - m x - b n| ≤ |m (mvPoint (h n) x u) - m x| + |b n| :=
            abs_sub _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add h1 hbn.le
        _ = ε := by ring
    have hneg := hT.negligible hKm hKs hBd hgm hV2 hsmall
    obtain ⟨C, hC⟩ := hT.scale_bound
    have hμ : Tendsto (fun n => A n * ((∏ j, h n j)⁻¹ *
        ∫ ω, piKernel K (mvOffset (h n) x (Z 0 ω).1) * g n (Z 0 ω).1 ∂P)) atTop (𝓝 0) := by
      refine tendsto_scaled_small (fun n => root_nonneg n) hC (fun ε hε => ?_)
      filter_upwards [nw_bias_expansion hS.open_set hT.mem hT.regression_C2 hT.density_C1
        hS.density_measurable hS.regression_measurable hfx hK hT.bandwidth_zero ε hε,
        hT.expectation hKm hKs hgm] with n hb hE
      rw [hE]
      simpa only [g, b, mul_assoc] using hb
    have hsum := inMeasure_add hneg (inMeasure_const (P := P) hμ)
    rw [zero_add] at hsum
    refine inMeasure_congr hsum (Eventually.of_forall fun n ω => ?_)
    simp only [Mb, A, H]
    ring
  -- the remainder after the Slutsky step
  have hV : TendstoInMeasure P (fun n ω => T0 n ω * ((S0 n ω)⁻¹ - (f x)⁻¹) +
      A n * Mb n ω / S0 n ω) atTop (fun _ => 0) := by
    have hc1 : ContinuousAt (fun t : ℝ => t⁻¹ - (f x)⁻¹) (f x) :=
      (continuousAt_id.inv₀ hf0).sub continuousAt_const
    have h1 := tendstoInMeasure_continuousAt (E := ℝ) (F := ℝ) hS0 hc1
    simp only [sub_self] at h1
    have h2 := inMeasure_tight_mul hT0 h1
    have h3 := inMeasure_div hf0 hAM hS0
    rw [zero_div] at h3
    have h4 := inMeasure_add h2 h3
    rw [zero_add] at h4
    exact h4
  -- the Slutsky step
  let F := fun (n : ℕ) ω => A n * (SY n ω / S0 n ω - m x - b n)
  have hFm : ∀ n, AEMeasurable (F n) P := by
    intro n
    have hSY := hT.measurable_nwSum (V := fun n z => piKernel K (mvOffset (h n) x z.1) * z.2)
      (fun n => (hKm.comp ((measurable_mvOffset _ x).comp measurable_fst)).mul measurable_snd) n
    have hS0m := hT.measurable_nwSum (V := fun n z => piKernel K (mvOffset (h n) x z.1))
      (fun n => hKm.comp ((measurable_mvOffset _ x).comp measurable_fst)) n
    exact (measurable_const.mul (((hSY.div hS0m).sub_const _).sub_const _)).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub F id hBase
    (inMeasure_of_eq_off hS0 hf0 hV (Eventually.of_forall fun n ω hS0ne => ?_)) hFm
  -- the algebraic identity off the null-denominator event
  have hlin : SY n ω = SE n ω + Mb n ω + (m x + b n) * S0 n ω := by
    rw [mul_comm, nks_mul_const, nks_add, nks_add]
    refine nks_congr (fun z => ?_) ω
    simp only [g]
    ring
  show F n ω - T0 n ω / f x = _
  simp only [F, T0]
  rw [hlin]
  field_simp
  ring

end MvSetting19

end Hansen_METRICS.Ch19
