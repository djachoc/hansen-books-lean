/-
ECON Theorem 29.5 support: score-event transfer from the conditional error kernel,
the sparse-rate arithmetic for the five remainder terms, and the in-measure
approximation lemma used by the full-sample and cross-fitted estimators.
-/

import Hansen_METRICS.Ch29.PartialLinearLimit

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Hansen_METRICS.Ch29

/-- ECON Theorem 29.5. A sub-Gaussian bound persists under a larger variance proxy. -/
theorem pl_subgaussian_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c c' : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hc : c ≤ c') : HasSubgaussianMGF X c' μ :=
  ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (sq_nonneg t)) two_pos.le))⟩

/-- ECON Theorem 29.5. Helper: a sequence within a vanishing distance of a convergent sequence off asymptotically negligible events converges in measure to the same limit. -/
theorem pl_tendstoInMeasure_of_close {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {h : Ω → ℝ} {G : ℕ → Set Ω} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hG : Tendsto (fun n => μ (G n)ᶜ) atTop (𝓝 0))
    (hfg : ∀ᶠ n in atTop, ∀ ω ∈ G n, |f n ω - g n ω| ≤ r n)
    (hg : TendstoInMeasure μ g atTop h) : TendstoInMeasure μ f atTop h := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsmall : ∀ᶠ n in atTop, r n < ε / 2 := (tendsto_order.1 hr).2 _ hε2
  have hsub : ∀ᶠ n in atTop, {ω | ε ≤ dist (f n ω) (h ω)} ⊆
      (G n)ᶜ ∪ {ω | ε / 2 ≤ dist (g n ω) (h ω)} := by
    filter_upwards [hsmall, hfg] with n hn hn'
    intro ω hω
    by_cases hωG : ω ∈ G n
    · right
      have h1 := hn' ω hωG
      have h2 : dist (f n ω) (h ω) ≤ dist (f n ω) (g n ω) + dist (g n ω) (h ω) :=
        dist_triangle _ _ _
      rw [Real.dist_eq (f n ω) (g n ω)] at h2
      have h3 : ε ≤ dist (f n ω) (h ω) := hω
      change ε / 2 ≤ dist (g n ω) (h ω)
      linarith
    · exact Or.inl hωG
  have hsum : Tendsto (fun n => μ (G n)ᶜ + μ {ω | ε / 2 ≤ dist (g n ω) (h ω)})
      atTop (𝓝 0) := by
    simpa only [add_zero] using hG.add (hg (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsub] with n hn
  exact (measure_mono hn).trans (measure_union_le _ _)

private theorem pair_coord {n : ℕ} (a b : ℝ) (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (a • u + b • v).ofLp i = a * u.ofLp i + b * v.ofLp i := by
  simp

set_option maxHeartbeats 800000 in
/-- ECON Theorem 29.5. Helper: the maximal design score of a linear combination of jointly sub-Gaussian row errors has a Gaussian union-bound tail. -/
theorem pl_pair_score_tail {n d : ℕ} [Nonempty (Fin d)] (X : Matrix (Fin n) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (σ2 : ℝ≥0) (hP : jointlySubgaussianRows P σ2) (a b : ℝ)
    (hnorm : ∀ j : Fin d, ∑ i : Fin n, (X i j) ^ 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    P {z | t < linfNorm (designMap Xᵀ (a • z.1 + b • z.2))} ≤
      ENNReal.ofReal (2 * d * Real.exp (-t ^ 2 / (2 * (n : ℝ) * ((a ^ 2 + b ^ 2) * σ2)))) := by
  let s : ℝ≥0 := ⟨a ^ 2 + b ^ 2, by positivity⟩ * σ2
  let rate := Real.exp (-t ^ 2 / (2 * (n : ℝ) * (s : ℝ)))
  let col := fun (j : Fin d) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
    ∑ i : Fin n, X i j * (a * z.1.ofLp i + b * z.2.ofLp i)
  have hSG (j : Fin d) : HasSubgaussianMGF (col j) (n * s) P := by
    have hind := hP.1.comp (fun (i : Fin n) (w : ℝ × ℝ) => X i j * (a * w.1 + b * w.2))
      (fun _ => by fun_prop)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) (h_indep := hind)
      (fun i _ => (hP.2 i a b).const_mul (X i j))
    let w : Fin n → ℝ≥0 := fun i => ⟨(X i j) ^ 2, sq_nonneg (X i j)⟩
    apply pl_subgaussian_mono hsum
    rw [← NNReal.coe_le_coe]
    push_cast
    change (∑ i : Fin n, (X i j) ^ 2 * (s : ℝ)) ≤ (n : ℝ) * s
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hnorm j) (NNReal.coe_nonneg s)
  have hTail (j : Fin d) : P {z | t < |col j z|} ≤ ENNReal.ofReal (2 * rate) := by
    have hp := (hSG j).measure_ge_le ht
    have hm := (hSG j).neg.measure_ge_le ht
    simp only [NNReal.coe_mul, NNReal.coe_natCast] at hp hm
    have hp' : P {z | t ≤ col j z} ≤ ENNReal.ofReal rate := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [measureReal_def, rate, mul_assoc] using hp
    have hm' : P {z | t ≤ -col j z} ≤ ENNReal.ofReal rate := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [measureReal_def, rate, mul_assoc, Pi.neg_apply] using hm
    have hsubset : {z | t < |col j z|} ⊆ {z | t ≤ col j z} ∪ {z | t ≤ -col j z} := by
      intro z hz
      have hz' : t < |col j z| := hz
      change t ≤ col j z ∨ t ≤ -col j z
      rcases le_or_gt 0 (col j z) with h | h
      · exact Or.inl (by simpa only [abs_of_nonneg h] using hz'.le)
      · exact Or.inr (by simpa only [abs_of_neg h] using hz'.le)
    calc
      _ ≤ P {z | t ≤ col j z} + P {z | t ≤ -col j z} :=
        (measure_mono hsubset).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal rate + ENNReal.ofReal rate := add_le_add hp' hm'
      _ = _ := by
        have hr : 0 ≤ rate := (Real.exp_pos _).le
        rw [← ENNReal.ofReal_add hr hr, ← two_mul rate]
  have heq : {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      t < linfNorm (designMap Xᵀ (a • z.1 + b • z.2))} = ⋃ j : Fin d, {z | t < |col j z|} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, linfNorm]
    rw [lt_ciSup_iff (Set.finite_range _).bddAbove]
    simp only [col, ← pair_coord]
    rfl
  rw [heq]
  calc
    _ ≤ ∑' j : Fin d, P {z | t < |col j z|} := measure_iUnion_le _
    _ ≤ ∑' _j : Fin d, ENNReal.ofReal (2 * rate) := ENNReal.tsum_le_tsum hTail
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hs : (s : ℝ) = (a ^ 2 + b ^ 2) * σ2 := rfl
      congr 1
      dsimp only [rate]
      rw [hs]
      ring

/-- ECON Theorem 29.5. Helper: the maximum norm exceeds a level exactly when some coordinate does. -/
theorem pl_linfNorm_lt_iff {d : ℕ} [Nonempty (Fin d)] (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    t < linfNorm w ↔ ∃ j, t < |w.ofLp j| := by
  unfold linfNorm
  exact lt_ciSup_iff (Set.finite_range _).bddAbove

/-- ECON Theorem 29.5. Helper: the sample design matrix is measurable. -/
theorem pl_design_measurable {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    (hZ : ∀ i, Measurable (Z i)) (hx : ∀ n, Measurable (x n)) (n : ℕ) :
    Measurable (fun ω : Ω => Matrix.of fun (i : Fin n) (j : Fin (p n)) =>
      (x n (Z i.val ω)).ofLp j) :=
  Measurable.of_eval_matrix _ fun i j =>
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp ((hx n).comp (hZ i.val)))

/-- ECON Theorem 29.5. Helper: a vector of scalar observations is measurable. -/
theorem pl_rows_measurable {Ω : Type*} [MeasurableSpace Ω] {r : ℕ → Ω → ℝ}
    (hr : ∀ i, Measurable (r i)) (n : ℕ) : Measurable (euclideanRows r n) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => hr i.val)

/-- ECON Theorem 29.5. Helper: the score exceedance event for a design and an error pair is measurable. -/
theorem pl_pair_score_set_measurable {n d : ℕ} [Nonempty (Fin d)] (a b t : ℝ) :
    MeasurableSet {z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
      t < linfNorm (designMap z.1ᵀ (a • z.2.1 + b • z.2.2))} := by
  have hset : {z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
      t < linfNorm (designMap z.1ᵀ (a • z.2.1 + b • z.2.2))} =
      ⋃ j : Fin d, {z | t < |∑ i : Fin n, z.1 i j * (a * z.2.1.ofLp i + b * z.2.2.ofLp i)|} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, pl_linfNorm_lt_iff]
    simp only [← pair_coord]
    rfl
  rw [hset]
  refine MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_
  refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => ?_)
  have h1 : Measurable fun z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => z.1 i j :=
    Matrix.measurable_apply.comp measurable_fst
  have h2 : Measurable fun z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => z.2.1.ofLp i :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_fst.comp measurable_snd))
  have h3 : Measurable fun z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => z.2.2.ofLp i :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_snd.comp measurable_snd))
  exact h1.mul ((h2.const_mul a).add (h3.const_mul b))

set_option maxHeartbeats 800000 in
/-- ECON Theorem 29.5. Helper: transferred from the conditional error kernel to the sample law, the design score of a linear combination of the outcome and treatment errors exceeds its Lasso threshold with probability tending to zero. -/
theorem pl_score_event_tendsto {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) (hσ : 0 < σ2)
    (a b C : ℝ) (hCpos : 0 < C) (hab : 0 < a ^ 2 + b ^ 2) (hC : 32 * ((a ^ 2 + b ^ 2) * σ2) < C ^ 2) :
    Tendsto (fun n : ℕ => μ {ω | C * Real.sqrt ((n : ℝ) * Real.log (p n)) / 4 <
      linfNorm (designMap (Matrix.of fun (i : Fin n) (j : Fin (p n)) =>
        (x n (Z i.val ω)).ofLp j)ᵀ
        (a • euclideanRows (fun i => e ∘ Z i) n ω + b • euclideanRows (fun i => V ∘ Z i) n ω))})
      atTop (𝓝 0) := by
  set s : ℝ := (a ^ 2 + b ^ 2) * σ2 with hs_def
  have hs : 0 < s := mul_pos hab (by exact_mod_cast hσ)
  set κ := C ^ 2 / (32 * s) with hκ
  have hκ1 : 1 < κ := by rw [hκ, lt_div_iff₀ (by positivity)]; linarith
  have hp : Tendsto (fun n => (p n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hModel.dimension_grows
  have hlog : Tendsto (fun n => Real.log (p n)) atTop atTop := Real.tendsto_log_atTop.comp hp
  have hrate : Tendsto (fun n => 2 * (p n : ℝ) * Real.exp (-κ * Real.log (p n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (1 - κ) * Real.log (p n)) atTop atBot :=
      hlog.const_mul_atTop_of_neg (by linarith)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hp.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    rw [show (1 - κ) * Real.log (p n) = Real.log (p n) + (-κ * Real.log (p n)) by ring,
      Real.exp_add, Real.exp_log hn]
    ring
  have hbound : ∀ n : ℕ, 0 < n → 1 ≤ p n →
      μ {ω | C * Real.sqrt ((n : ℝ) * Real.log (p n)) / 4 <
        linfNorm (designMap (Matrix.of fun (i : Fin n) (j : Fin (p n)) =>
          (x n (Z i.val ω)).ofLp j)ᵀ
          (a • euclideanRows (fun i => e ∘ Z i) n ω + b • euclideanRows (fun i => V ∘ Z i) n ω))} ≤
      ENNReal.ofReal (2 * (p n : ℝ) * Real.exp (-κ * Real.log (p n))) := by
    intro n hn hpn
    have : Nonempty (Fin (p n)) := ⟨⟨0, hpn⟩⟩
    let Xf : Ω → Matrix (Fin n) (Fin (p n)) ℝ := fun ω =>
      Matrix.of fun (i : Fin n) (j : Fin (p n)) => (x n (Z i.val ω)).ofLp j
    let F : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun ω =>
      (euclideanRows (fun i => e ∘ Z i) n ω, euclideanRows (fun i => V ∘ Z i) n ω)
    have hXf : Measurable Xf :=
      pl_design_measurable hModel.sample_measurable hModel.covariate_measurable n
    have hF : Measurable F :=
      (pl_rows_measurable (fun i => hModel.outcome_error_measurable.comp
        (hModel.sample_measurable i)) n).prodMk
      (pl_rows_measurable (fun i => hModel.treatment_error_measurable.comp
        (hModel.sample_measurable i)) n)
    have : IsProbabilityMeasure (μ.map Xf) :=
      (Measure.isProbabilityMeasure_map_iff hXf.aemeasurable).2 inferInstance
    set t := C * Real.sqrt ((n : ℝ) * Real.log (p n)) / 4 with ht_def
    have ht : 0 ≤ t := by
      rw [ht_def]
      positivity
    let S : Set (Matrix (Fin n) (Fin (p n)) ℝ ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
      {z | t < linfNorm (designMap z.1ᵀ (a • z.2.1 + b • z.2.2))}
    have hS : MeasurableSet S := pl_pair_score_set_measurable a b t
    have hpre : {ω | t < linfNorm (designMap (Matrix.of fun (i : Fin n) (j : Fin (p n)) =>
          (x n (Z i.val ω)).ofLp j)ᵀ
          (a • euclideanRows (fun i => e ∘ Z i) n ω + b • euclideanRows (fun i => V ∘ Z i) n ω))} =
        (fun ω => (Xf ω, F ω)) ⁻¹' S := rfl
    have hstd : ∀ᵐ A ∂(μ.map Xf), ∀ j : Fin (p n), ∑ i : Fin n, (A i j) ^ 2 ≤ (n : ℝ) := by
      have hmeas : MeasurableSet {A : Matrix (Fin n) (Fin (p n)) ℝ |
          ∀ j : Fin (p n), ∑ i : Fin n, (A i j) ^ 2 ≤ (n : ℝ)} := by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun j => measurableSet_le
          (Finset.measurable_sum _ fun i _ => (Matrix.measurable_apply).pow_const 2)
          measurable_const
      rw [ae_map_iff hXf.aemeasurable hmeas]
      exact hModel.column_energy n
    have hker := hModel.error_kernel n
    rw [hpre, ← Measure.map_apply (hXf.prodMk hF) hS,
      ← compProd_map_condDistrib hXf.aemeasurable hF.aemeasurable, Measure.compProd_apply hS]
    have hexp : -t ^ 2 / (2 * (n : ℝ) * ((a ^ 2 + b ^ 2) * σ2)) = -κ * Real.log (p n) := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hL : 0 ≤ Real.log (p n) := Real.log_nonneg (by exact_mod_cast hpn)
      rw [ht_def, hκ, ← hs_def, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hnR.le hL)]
      field_simp
      ring
    calc
      _ ≤ ∫⁻ _A, ENNReal.ofReal (2 * (p n : ℝ) * Real.exp (-κ * Real.log (p n))) ∂(μ.map Xf) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hker, hstd] with A hA hAstd
        have h := pl_pair_score_tail A (condDistrib F Xf μ A) σ2 hA a b hAstd ht
        rw [hexp] at h
        exact h
      _ = _ := by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, hModel.dimension_grows.eventually_ge_atTop 1]
    with n hn hpn
  exact hbound n hn hpn

/-- ECON Theorem 29.5. Helper: an event with probability tending to one has complement with measure tending to zero. -/
theorem pl_compl_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n))
    (h : Tendsto (fun n => μ.real (s n)) atTop (𝓝 1)) :
    Tendsto (fun n => μ (s n)ᶜ) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => μ.real (s n)ᶜ) atTop (𝓝 0) := by
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_self] at h3
    refine h3.congr fun n => ?_
    rw [probReal_compl_eq_one_sub (hs n)]
  have h4 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h4
  refine h4.congr fun n => ?_
  exact ofReal_measureReal (measure_ne_top _ _)

/-- ECON Theorem 29.5. Helper: the complements of two asymptotically sure events have a negligible union. -/
theorem pl_inter_compl_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : ℕ → Set Ω} (hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0))
    (hB : Tendsto (fun n => μ (B n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => μ (A n ∩ B n)ᶜ) atTop (𝓝 0) := by
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun n => ?_
  rw [compl_inter]
  exact measure_union_le _ _

/-- ECON Theorem 29.5. Helper: the reduced-form coefficient support is no larger than the two structural supports together. -/
theorem pl_support_add_card {d : ℕ} (b g : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    ((coefficientSupport (b + θ • g)).card : ℝ) ≤
      (((coefficientSupport b).card + (coefficientSupport g).card : ℕ) : ℝ) := by
  have hsub : coefficientSupport (b + θ • g) ⊆ coefficientSupport b ∪ coefficientSupport g := by
    intro i hi
    simp only [coefficientSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    apply hi
    simp [h.1, h.2]
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- ECON Theorem 29.5. Helper: the fitted values of a measurable design and coefficient are measurable. -/
theorem pl_designMap_measurable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) (hg : Measurable g) :
    Measurable fun ω => designMap (X ω) (g ω) := by
  change Measurable (fun ω => WithLp.toLp 2 (fun i => ∑ j, X ω i j * (g ω).ofLp j))
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (Matrix.measurable_apply.comp hX).mul
    ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hg))

/-- ECON Theorem 29.5. Helper: the partially linear regression estimate is measurable in measurable inputs. -/
theorem pl_regression_measurable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {D Y : Ω → EuclideanSpace ℝ (Fin n)}
    {g h : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (hD : Measurable D)
    (hY : Measurable Y) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun ω => partialLinearRegression (X ω) (D ω) (Y ω) (g ω) (h ω) := by
  have hXg : Measurable fun ω => designMap (X ω) (g ω) := pl_designMap_measurable hX hg
  have hXh : Measurable fun ω => designMap (X ω) (h ω) := pl_designMap_measurable hX hh
  have hV : Measurable fun ω => D ω - designMap (X ω) (g ω) := hD.sub hXg
  have hU : Measurable fun ω => Y ω - designMap (X ω) (h ω) := hY.sub hXh
  have hVU : Measurable fun ω =>
      ⟪D ω - designMap (X ω) (g ω), Y ω - designMap (X ω) (h ω)⟫_ℝ :=
    continuous_inner.measurable.comp (hV.prodMk hU)
  have hVV : Measurable fun ω =>
      ⟪D ω - designMap (X ω) (g ω), D ω - designMap (X ω) (g ω)⟫_ℝ :=
    continuous_inner.measurable.comp (hV.prodMk hV)
  exact hVU.div hVV

/-- ECON Theorem 29.5. Helper: the fitted treatment and outcome residuals in terms of the two Lasso coefficient errors. -/
theorem pl_residual_identity {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (γ0 β0 g h : EuclideanSpace ℝ (Fin d)) (Vv ev : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    (designMap X γ0 + Vv) - designMap X g = Vv - designMap X (g - γ0) ∧
    (θ • (designMap X γ0 + Vv) + designMap X β0 + ev) - designMap X h =
      θ • (Vv - designMap X (g - γ0)) +
        (ev - designMap X (h - (β0 + θ • γ0)) + θ • designMap X (g - γ0)) ∧
    θ • (designMap X γ0 + Vv) + designMap X β0 + ev =
      designMap X (β0 + θ • γ0) + (ev + θ • Vv) := by
  simp only [map_sub, map_add, map_smul]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-- ECON Theorem 29.5. Helper: the fitted treatment quadratic form differs from the oracle one by a score term and a prediction term. -/
theorem pl_denominator_remainder {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin d)) :
    |⟪v - designMap X a, v - designMap X a⟫_ℝ - ⟪v, v⟫_ℝ| ≤
      2 * (l1Norm a * linfNorm (designMap Xᵀ v)) + ‖designMap X a‖ ^ 2 := by
  have hexp : ⟪v - designMap X a, v - designMap X a⟫_ℝ - ⟪v, v⟫_ℝ =
      ‖designMap X a‖ ^ 2 - 2 * ⟪designMap X a, v⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm v (designMap X a)]
    ring
  have h1 : |⟪designMap X a, v⟫_ℝ| ≤ l1Norm a * linfNorm (designMap Xᵀ v) := by
    rw [pr_inner_transpose X a v]
    exact abs_inner_le_l1Norm_mul_linfNorm _ _
  rw [hexp]
  calc _ ≤ |‖designMap X a‖ ^ 2| + |2 * ⟪designMap X a, v⟫_ℝ| := abs_sub _ _
    _ = ‖designMap X a‖ ^ 2 + 2 * |⟪designMap X a, v⟫_ℝ| := by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
    _ ≤ _ := by linarith

/-- ECON Theorem 29.5. Helper: the scaled ratio estimator times its denominator, minus the oracle score, as one remainder. -/
theorem pl_ratio_identity {n : ℕ} (hn : 0 < n) {P Q : ℝ} (θ o : ℝ) (hQ : Q ≠ 0) :
    ((n : ℝ)⁻¹ * Q) * (Real.sqrt n * (P / Q - θ)) - o =
      (Real.sqrt n)⁻¹ * (P - θ * Q - Real.sqrt n * o) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
  have hinv : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by rw [← mul_inv, hss]
  rw [hinv]
  field_simp

/-- ECON Theorem 29.5. Helper: the inner product of two observation vectors is the sample sum of products. -/
theorem pl_rows_inner {Ω : Type*} (r q : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ⟪euclideanRows r n ω, euclideanRows q n ω⟫_ℝ = ∑ i ∈ Finset.range n, r i ω * q i ω := by
  simp only [euclideanRows, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Fin.sum_univ_eq_sum_range (fun i => r i ω * q i ω) n]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- ECON Theorem 29.5. Helper: the arithmetic combining the sparse Lasso rates and score bounds into one multiple of the support size times the log dimension. -/
theorem pl_det_bound {n u L sγ sη s Cγ Cη c θ : ℝ} (hn : 0 < n) (hu0 : 0 ≤ u)
    (hu : n * (u * u) = L / 4) (hc : 0 < c) (hCγ : 0 ≤ Cγ) (hCη : 0 ≤ Cη)
    (hsγ : 0 ≤ sγ) (hsγs : sγ ≤ s) (hsη : 0 ≤ sη) (hsηs : sη ≤ s) (hL : 0 ≤ L)
    {l1a l1b nA nB le lv : ℝ} (hle0 : 0 ≤ le) (hlv0 : 0 ≤ lv)
    (ha1 : l1a ≤ 12 * (Cγ * u) * sγ / c ^ 2) (ha2 : 1 / n * nA ^ 2 ≤ 9 * (Cγ * u) ^ 2 * sγ / c ^ 2)
    (hb1 : l1b ≤ 12 * (Cη * u) * sη / c ^ 2) (hb2 : 1 / n * nB ^ 2 ≤ 9 * (Cη * u) ^ 2 * sη / c ^ 2)
    (hle : le ≤ Cη * n * u / 2) (hlv : lv ≤ Cγ * n * u / 2) :
    l1a * le + l1b * lv + |θ| * (l1a * lv) + nA * nB + |θ| * nA ^ 2 ≤
      ((3 * Cγ * Cη + 3 / 2 * |θ| * Cγ ^ 2 + 9 / 8 * (Cγ ^ 2 + Cη ^ 2) +
        9 / 4 * |θ| * Cγ ^ 2) / c ^ 2) * (s * L) ∧
    2 * (l1a * lv) + nA ^ 2 ≤ ((3 * Cγ ^ 2 + 9 / 4 * Cγ ^ 2) / c ^ 2) * (s * L) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hL4 : L = 4 * (n * (u * u)) := by linarith
  have t1 : l1a * le ≤ 3 / 2 * Cγ * Cη * sγ * L / c ^ 2 := by
    calc l1a * le ≤ (12 * (Cγ * u) * sγ / c ^ 2) * (Cη * n * u / 2) :=
          mul_le_mul ha1 hle hle0 (by positivity)
      _ = _ := by rw [hL4]; field_simp; try ring
  have t2 : l1b * lv ≤ 3 / 2 * Cγ * Cη * sη * L / c ^ 2 := by
    calc l1b * lv ≤ (12 * (Cη * u) * sη / c ^ 2) * (Cγ * n * u / 2) :=
          mul_le_mul hb1 hlv hlv0 (by positivity)
      _ = _ := by rw [hL4]; field_simp; try ring
  have t3 : l1a * lv ≤ 3 / 2 * Cγ ^ 2 * sγ * L / c ^ 2 := by
    calc l1a * lv ≤ (12 * (Cγ * u) * sγ / c ^ 2) * (Cγ * n * u / 2) :=
          mul_le_mul ha1 hlv hlv0 (by positivity)
      _ = _ := by rw [hL4]; field_simp; try ring
  have hA : nA ^ 2 ≤ 9 / 4 * Cγ ^ 2 * sγ * L / c ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ha2 hn.le
    calc nA ^ 2 = n * (1 / n * nA ^ 2) := by field_simp
      _ ≤ n * (9 * (Cγ * u) ^ 2 * sγ / c ^ 2) := h
      _ = _ := by rw [hL4]; field_simp; try ring
  have hB : nB ^ 2 ≤ 9 / 4 * Cη ^ 2 * sη * L / c ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hb2 hn.le
    calc nB ^ 2 = n * (1 / n * nB ^ 2) := by field_simp
      _ ≤ n * (9 * (Cη * u) ^ 2 * sη / c ^ 2) := h
      _ = _ := by rw [hL4]; field_simp; try ring
  have t4 : nA * nB ≤ (nA ^ 2 + nB ^ 2) / 2 := by nlinarith [sq_nonneg (nA - nB)]
  have hθ := abs_nonneg θ
  constructor
  · calc _ ≤ 3 / 2 * Cγ * Cη * sγ * L / c ^ 2 + 3 / 2 * Cγ * Cη * sη * L / c ^ 2 +
          |θ| * (3 / 2 * Cγ ^ 2 * sγ * L / c ^ 2) +
          (9 / 4 * Cγ ^ 2 * sγ * L / c ^ 2 + 9 / 4 * Cη ^ 2 * sη * L / c ^ 2) / 2 +
          |θ| * (9 / 4 * Cγ ^ 2 * sγ * L / c ^ 2) := by
          exact add_le_add (add_le_add (add_le_add (add_le_add t1 t2)
            (mul_le_mul_of_nonneg_left t3 hθ)) (t4.trans (by linarith)))
            (mul_le_mul_of_nonneg_left hA hθ)
      _ ≤ 3 / 2 * Cγ * Cη * s * L / c ^ 2 + 3 / 2 * Cγ * Cη * s * L / c ^ 2 +
          |θ| * (3 / 2 * Cγ ^ 2 * s * L / c ^ 2) +
          (9 / 4 * Cγ ^ 2 * s * L / c ^ 2 + 9 / 4 * Cη ^ 2 * s * L / c ^ 2) / 2 +
          |θ| * (9 / 4 * Cγ ^ 2 * s * L / c ^ 2) := by gcongr
      _ = _ := by ring
  · calc _ ≤ 2 * (3 / 2 * Cγ ^ 2 * sγ * L / c ^ 2) + 9 / 4 * Cγ ^ 2 * sγ * L / c ^ 2 := by
          gcongr
      _ ≤ 2 * (3 / 2 * Cγ ^ 2 * s * L / c ^ 2) + 9 / 4 * Cγ ^ 2 * s * L / c ^ 2 := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 29.5. Helper: on the restricted-eigenvalue, score and Lasso events, the fitted denominator and the fitted score are within a multiple of the support size times the log dimension of their oracle values. -/
theorem pl_event_estimates {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (X : Matrix (Fin n) (Fin d) ℝ)
    (γ0 β0 g h : EuclideanSpace ℝ (Fin d)) (Vv ev : EuclideanSpace ℝ (Fin n)) {θ c Cγ Cη s : ℝ}
    (hc : 0 < c) (hCγ : 0 < Cγ) (hCη : 0 < Cη)
    (hsγ : ((coefficientSupport γ0).card : ℝ) ≤ s)
    (hsη : ((coefficientSupport (β0 + θ • γ0)).card : ℝ) ≤ s)
    (hREγ : RestrictedEigenvalue X (coefficientSupport γ0) (c ^ 2) 3)
    (hREη : RestrictedEigenvalue X (coefficientSupport (β0 + θ • γ0)) (c ^ 2) 3)
    (hV : linfNorm (designMap Xᵀ Vv) ≤ Cγ * Real.sqrt ((n : ℝ) * Real.log d) / 4)
    (he : linfNorm (designMap Xᵀ ev) ≤ Cη * Real.sqrt ((n : ℝ) * Real.log d) / 4)
    (heV : linfNorm (designMap Xᵀ (ev + θ • Vv)) ≤ Cη * Real.sqrt ((n : ℝ) * Real.log d) / 4)
    (hg : IsLassoEstimator X (designMap X γ0 + Vv)
      (Cγ * Real.sqrt ((n : ℝ) * Real.log d) / (2 * n)) g)
    (hh : IsLassoEstimator X (θ • (designMap X γ0 + Vv) + designMap X β0 + ev)
      (Cη * Real.sqrt ((n : ℝ) * Real.log d) / (2 * n)) h) :
    |⟪(designMap X γ0 + Vv) - designMap X g, (designMap X γ0 + Vv) - designMap X g⟫_ℝ -
        ⟪Vv, Vv⟫_ℝ| ≤ ((3 * Cγ ^ 2 + 9 / 4 * Cγ ^ 2) / c ^ 2) * (s * Real.log d) ∧
    |⟪(designMap X γ0 + Vv) - designMap X g,
        (θ • (designMap X γ0 + Vv) + designMap X β0 + ev) - designMap X h⟫_ℝ -
        θ * ⟪(designMap X γ0 + Vv) - designMap X g, (designMap X γ0 + Vv) - designMap X g⟫_ℝ -
        ⟪Vv, ev⟫_ℝ| ≤
      ((3 * Cγ * Cη + 3 / 2 * |θ| * Cγ ^ 2 + 9 / 8 * (Cγ ^ 2 + Cη ^ 2) +
        9 / 4 * |θ| * Cγ ^ 2) / c ^ 2) * (s * Real.log d) := by
  obtain ⟨hid1, hid2, hid3⟩ := pl_residual_identity X γ0 β0 g h Vv ev θ
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set w := Real.sqrt ((n : ℝ) * Real.log d) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (mul_pos hnR hL)
  have hww : w * w = n * Real.log d := Real.mul_self_sqrt (mul_pos hnR hL).le
  set u := w / (2 * n) with hu_def
  have hu0 : 0 ≤ u := by positivity
  have hu : (n : ℝ) * (u * u) = Real.log d / 4 := by
    rw [hu_def]
    field_simp
    rw [show w ^ 2 = w * w from sq w, hww]
    ring
  have hlγ : Cγ * w / (2 * n) = Cγ * u := mul_div_assoc _ _ _
  have hlη : Cη * w / (2 * n) = Cη * u := mul_div_assoc _ _ _
  have hlamγ : 0 < Cγ * w / (2 * n) := by positivity
  have hlamη : 0 < Cη * w / (2 * n) := by positivity
  have hSγ : ∀ i ∉ coefficientSupport γ0, γ0.ofLp i = 0 := by
    intro i hi
    simp only [coefficientSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hi
    exact hi
  have hSη : ∀ i ∉ coefficientSupport (β0 + θ • γ0), (β0 + θ • γ0).ofLp i = 0 := by
    intro i hi
    simp only [coefficientSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hi
    exact hi
  have hScoreγ : (2 / (n : ℝ)) * linfNorm (designMap Xᵀ Vv) ≤ Cγ * w / (2 * n) := by
    calc (2 / (n : ℝ)) * linfNorm (designMap Xᵀ Vv) ≤ (2 / (n : ℝ)) * (Cγ * w / 4) :=
          mul_le_mul_of_nonneg_left hV (by positivity)
      _ = _ := by field_simp; ring
  have hScoreη : (2 / (n : ℝ)) * linfNorm (designMap Xᵀ (ev + θ • Vv)) ≤ Cη * w / (2 * n) := by
    calc (2 / (n : ℝ)) * linfNorm (designMap Xᵀ (ev + θ • Vv)) ≤ (2 / (n : ℝ)) * (Cη * w / 4) :=
          mul_le_mul_of_nonneg_left heV (by positivity)
      _ = _ := by field_simp; ring
  have hc2 : 0 < c ^ 2 := by positivity
  obtain ⟨hγ1, hγ2, -⟩ := lasso_event_bounds X γ0 g Vv _ hSγ hn hc2 hlamγ hREγ hScoreγ hg
  rw [hid3] at hh
  obtain ⟨hη1, hη2, -⟩ := lasso_event_bounds X (β0 + θ • γ0) h (ev + θ • Vv) _ hSη hn hc2
    hlamη hREη hScoreη hh
  rw [hlγ] at hγ1 hγ2
  rw [hlη] at hη1 hη2
  have hle : linfNorm (designMap Xᵀ ev) ≤ Cη * n * u / 2 :=
    he.trans_eq (by rw [hu_def]; field_simp; ring)
  have hlv : linfNorm (designMap Xᵀ Vv) ≤ Cγ * n * u / 2 :=
    hV.trans_eq (by rw [hu_def]; field_simp; ring)
  obtain ⟨hK1, hK2⟩ := pl_det_bound hnR hu0 hu hc hCγ.le hCη.le (Nat.cast_nonneg _) hsγ
    (Nat.cast_nonneg _) hsη hL.le (linfNorm_nonneg _) (linfNorm_nonneg _) hγ2 hγ1 hη2 hη1 hle hlv
  constructor
  · rw [hid1]
    exact (pl_denominator_remainder X Vv (g - γ0)).trans hK2
  · rw [hid2, hid1]
    have hsplit : ⟪Vv - designMap X (g - γ0), θ • (Vv - designMap X (g - γ0)) +
        (ev - designMap X (h - (β0 + θ • γ0)) + θ • designMap X (g - γ0))⟫_ℝ -
        θ * ⟪Vv - designMap X (g - γ0), Vv - designMap X (g - γ0)⟫_ℝ - ⟪Vv, ev⟫_ℝ =
        ⟪Vv - designMap X (g - γ0),
          ev - designMap X (h - (β0 + θ • γ0)) + θ • designMap X (g - γ0)⟫_ℝ - ⟪Vv, ev⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
      ring
    rw [hsplit]
    exact (pr_score_remainder X ev Vv (g - γ0) (h - (β0 + θ • γ0)) θ).trans hK1

end Hansen_METRICS.Ch29
