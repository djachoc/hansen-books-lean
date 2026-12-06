/-
ECON Theorem 29.6 support: sub-sample score events transferred from the
conditional error kernel, the restricted-eigenvalue transfer from the full to
the training Gram matrix, and the per-fold sparse-rate estimates.
-/
import Hansen_METRICS.Ch29.PartialLinearRates
import Hansen_METRICS.Ch29.PartialLinearGram

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Hansen_METRICS.Ch29

private theorem sub_pair_coord {n q : ℕ} (idx : Fin q → Fin n) (a b : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (r : Fin q) :
    (a • WithLp.toLp 2 (fun r => u.ofLp (idx r)) +
      b • WithLp.toLp 2 (fun r => v.ofLp (idx r)) : EuclideanSpace ℝ (Fin q)).ofLp r =
      a * u.ofLp (idx r) + b * v.ofLp (idx r) := by
  simp

set_option maxHeartbeats 800000 in
/-- ECON Theorem 29.6. Helper: the score tail for the rows of a sub-sample, with the column sums of squares bounded by the sub-sample size. -/
theorem pl_sub_pair_score_tail {n d q : ℕ} [Nonempty (Fin d)] (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin q → Fin n) (hidx : Function.Injective idx)
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (σ2 : ℝ≥0) (hP : jointlySubgaussianRows P σ2) (a b : ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ j : Fin d, ∑ r : Fin q, (A (idx r) j) ^ 2 ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    P {z | t < linfNorm (designMap (A.submatrix idx id)ᵀ
        (a • WithLp.toLp 2 (fun r => z.1.ofLp (idx r)) +
          b • WithLp.toLp 2 (fun r => z.2.ofLp (idx r))))} ≤
      ENNReal.ofReal (2 * d * Real.exp (-t ^ 2 / (2 * M * ((a ^ 2 + b ^ 2) * σ2)))) := by
  let s : ℝ≥0 := ⟨a ^ 2 + b ^ 2, by positivity⟩ * σ2
  let MM : ℝ≥0 := ⟨M, hM⟩
  let rate := Real.exp (-t ^ 2 / (2 * (MM : ℝ) * (s : ℝ)))
  let col := fun (j : Fin d) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
    ∑ r : Fin q, A (idx r) j * (a * z.1.ofLp (idx r) + b * z.2.ofLp (idx r))
  have hSG (j : Fin d) : HasSubgaussianMGF (col j) (MM * s) P := by
    have hind0 := hP.1.precomp hidx
    have hind := hind0.comp
      (fun (r : Fin q) (w : ℝ × ℝ) => A (idx r) j * (a * w.1 + b * w.2)) (fun _ => by fun_prop)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) (h_indep := hind)
      (fun r _ => (hP.2 (idx r) a b).const_mul (A (idx r) j))
    refine pl_subgaussian_mono hsum ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    change ∑ i : Fin q, A (idx i) j ^ 2 * ((a ^ 2 + b ^ 2) * (σ2 : ℝ)) ≤
      M * ((a ^ 2 + b ^ 2) * σ2)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hnorm j) (by positivity)
  have hTail (j : Fin d) : P {z | t < |col j z|} ≤ ENNReal.ofReal (2 * rate) := by
    have hp := (hSG j).measure_ge_le ht
    have hm := (hSG j).neg.measure_ge_le ht
    simp only [NNReal.coe_mul] at hp hm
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
      t < linfNorm (designMap (A.submatrix idx id)ᵀ
        (a • WithLp.toLp 2 (fun r => z.1.ofLp (idx r)) +
          b • WithLp.toLp 2 (fun r => z.2.ofLp (idx r))))} =
      ⋃ j : Fin d, {z | t < |col j z|} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, pl_linfNorm_lt_iff]
    simp only [col, ← sub_pair_coord idx a b]
    rfl
  rw [heq]
  calc
    _ ≤ ∑' j : Fin d, P {z | t < |col j z|} := measure_iUnion_le _
    _ ≤ ∑' _j : Fin d, ENNReal.ofReal (2 * rate) := ENNReal.tsum_le_tsum hTail
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hs : (s : ℝ) = (a ^ 2 + b ^ 2) * σ2 := rfl
      have hMM : (MM : ℝ) = M := rfl
      congr 1
      dsimp only [rate]
      rw [hs, hMM]
      ring

/-- ECON Theorem 29.6. Helper: the squared fitted norm as a quadratic form in the unnormalized Gram matrix. -/
theorem pl_quad_expand {q d : ℕ} (X : Matrix (Fin q) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖designMap X v‖ ^ 2 = ∑ j : Fin d, ∑ l : Fin d,
      v.ofLp j * v.ofLp l * ∑ r : Fin q, X r j * X r l := by
  rw [EuclideanSpace.norm_sq_eq]
  have hc (r : Fin q) : (designMap X v).ofLp r = ∑ j, X r j * v.ofLp j := rfl
  have hsq (r : Fin q) : ‖(designMap X v).ofLp r‖ ^ 2 =
      ∑ j : Fin d, ∑ l : Fin d, v.ofLp j * v.ofLp l * (X r j * X r l) := by
    rw [hc, Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

/-- ECON Theorem 29.6. Helper: an entrywise Gram deviation bound controls the quadratic form through the squared ℓ¹ norm. -/
theorem pl_quad_deviation {q d : ℕ} (X : Matrix (Fin q) (Fin d) ℝ) (G : Fin d → Fin d → ℝ)
    {t : ℝ} (hG : ∀ j l, |(q : ℝ)⁻¹ * ∑ r : Fin q, X r j * X r l - G j l| ≤ t)
    (v : EuclideanSpace ℝ (Fin d)) :
    |(q : ℝ)⁻¹ * ‖designMap X v‖ ^ 2 - ∑ j, ∑ l, v.ofLp j * v.ofLp l * G j l| ≤
      t * l1Norm v ^ 2 := by
  rw [pl_quad_expand, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : ∀ j, (q : ℝ)⁻¹ * ∑ l, v.ofLp j * v.ofLp l * ∑ r : Fin q, X r j * X r l -
      ∑ l, v.ofLp j * v.ofLp l * G j l =
      ∑ l, v.ofLp j * v.ofLp l * ((q : ℝ)⁻¹ * ∑ r : Fin q, X r j * X r l - G j l) := by
    intro j
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [h1]
  calc _ ≤ ∑ j, |∑ l, v.ofLp j * v.ofLp l * ((q : ℝ)⁻¹ * ∑ r : Fin q, X r j * X r l - G j l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ l, |v.ofLp j| * |v.ofLp l| * t := by
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hG j l) (by positivity)
    _ = t * l1Norm v ^ 2 := by
        unfold l1Norm
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring

/-- ECON Theorem 29.6. Helper: the cone ℓ¹-to-ℓ² estimate on the restricted cone. -/
theorem pl_cone_l1_sq {d : ℕ} {S : Finset (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ reCone S 3) : l1Norm v ^ 2 ≤ 16 * S.card * ‖v‖ ^ 2 := by
  have hsplit := l1Norm_split S v
  have hc : l1Norm (restrict Sᶜ v) ≤ 3 * l1Norm (restrict S v) := hv
  have hr := l1Norm_restrict_le_sqrt_card_mul_norm S v
  have h0 : 0 ≤ l1Norm (restrict S v) := l1Norm_nonneg _
  have h4 : l1Norm v ≤ 4 * (Real.sqrt S.card * ‖v‖) := by linarith
  have hl0 : 0 ≤ l1Norm v := l1Norm_nonneg _
  calc l1Norm v ^ 2 ≤ (4 * (Real.sqrt S.card * ‖v‖)) ^ 2 := pow_le_pow_left₀ hl0 h4 2
    _ = 16 * (Real.sqrt S.card) ^ 2 * ‖v‖ ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- ECON Theorem 29.6. Helper: the restricted-eigenvalue bound passes from the full sample to a training sample whose Gram matrix is entrywise close, at half the constant. -/
theorem pl_re_transfer {q N d : ℕ} (Xs : Matrix (Fin q) (Fin d) ℝ) (Xf : Matrix (Fin N) (Fin d) ℝ)
    (G : Fin d → Fin d → ℝ) {t c : ℝ} (S : Finset (Fin d)) (ht : 0 ≤ t)
    (hs : ∀ j l, |(q : ℝ)⁻¹ * ∑ r : Fin q, Xs r j * Xs r l - G j l| ≤ t)
    (hf : ∀ j l, |(N : ℝ)⁻¹ * ∑ r : Fin N, Xf r j * Xf r l - G j l| ≤ t)
    (hsmall : 32 * S.card * t ≤ c ^ 2 / 2)
    (hRE : RestrictedEigenvalue Xf S (c ^ 2) 3) : RestrictedEigenvalue Xs S (c ^ 2 / 2) 3 := by
  intro v hv
  have h1 := pl_quad_deviation Xs G hs v
  have h2 := pl_quad_deviation Xf G hf v
  have h3 := hRE v hv
  have h4 := pl_cone_l1_sq hv
  rw [one_div] at h3 ⊢
  have h5 := abs_le.1 h1
  have h6 := abs_le.1 h2
  have h7 : t * l1Norm v ^ 2 ≤ t * (16 * S.card * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h4 ht
  have h8 : 32 * S.card * t * ‖v‖ ^ 2 ≤ c ^ 2 / 2 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  change c ^ 2 / 2 * ‖v‖ ^ 2 ≤ (q : ℝ)⁻¹ * ‖designMap Xs v‖ ^ 2
  change c ^ 2 * ‖v‖ ^ 2 ≤ (N : ℝ)⁻¹ * ‖designMap Xf v‖ ^ 2 at h3
  nlinarith

/-- ECON Theorem 29.6. Helper: the held-out prediction norm is bounded by the training prediction norm plus a Gram-deviation term. -/
theorem pl_heldout_prediction {q m d : ℕ} (Xs : Matrix (Fin q) (Fin d) ℝ)
    (Xk : Matrix (Fin m) (Fin d) ℝ) (G : Fin d → Fin d → ℝ) {t : ℝ}
    (hs : ∀ j l, |(q : ℝ)⁻¹ * ∑ r : Fin q, Xs r j * Xs r l - G j l| ≤ t)
    (hk : ∀ j l, |(m : ℝ)⁻¹ * ∑ r : Fin m, Xk r j * Xk r l - G j l| ≤ t)
    (v : EuclideanSpace ℝ (Fin d)) :
    (m : ℝ)⁻¹ * ‖designMap Xk v‖ ^ 2 ≤
      (q : ℝ)⁻¹ * ‖designMap Xs v‖ ^ 2 + 2 * t * l1Norm v ^ 2 := by
  have h1 := abs_le.1 (pl_quad_deviation Xs G hs v)
  have h2 := abs_le.1 (pl_quad_deviation Xk G hk v)
  linarith [h1.1, h2.2]

/-- ECON Theorem 29.6. Helper: finitely many asymptotically sure events are jointly asymptotically sure. -/
theorem pl_iInter_compl_tendsto {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {A : ι → ℕ → Set Ω} (h : ∀ i, Tendsto (fun n => μ (A i n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => μ (⋂ i, A i n)ᶜ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ i, μ (A i n)ᶜ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun n => ?_
  rw [compl_iInter]
  exact measure_iUnion_fintype_le _ _

/-- ECON Theorem 29.6. Helper: summing over the equal folds is summing over the full sample. -/
theorem pl_fold_sum (f : ℕ → ℝ) (K m : ℕ) :
    ∑ k : Fin K, ∑ i : Fin m, f (k.val * m + i.val) = ∑ i ∈ Finset.range (K * m), f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => f (K * m + i)) m

/-- ECON Theorem 29.6. Helper: the inner product of two coordinate vectors. -/
theorem pl_toLp_inner {q : ℕ} (u w : Fin q → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q)), WithLp.toLp 2 w⟫_ℝ = ∑ i, u i * w i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- ECON Theorem 29.6. Helper: the sub-sample score exceedance event is measurable. -/
theorem pl_sub_pair_score_set_measurable {n d q : ℕ} [Nonempty (Fin d)] (idx : Fin q → Fin n)
    (a b t : ℝ) :
    MeasurableSet {z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
      t < linfNorm (designMap (z.1.submatrix idx id)ᵀ
        (a • WithLp.toLp 2 (fun r => z.2.1.ofLp (idx r)) +
          b • WithLp.toLp 2 (fun r => z.2.2.ofLp (idx r))))} := by
  have hset : {z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
      t < linfNorm (designMap (z.1.submatrix idx id)ᵀ
        (a • WithLp.toLp 2 (fun r => z.2.1.ofLp (idx r)) +
          b • WithLp.toLp 2 (fun r => z.2.2.ofLp (idx r))))} =
      ⋃ j : Fin d, {z | t < |∑ r : Fin q,
        z.1 (idx r) j * (a * z.2.1.ofLp (idx r) + b * z.2.2.ofLp (idx r))|} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, pl_linfNorm_lt_iff]
    simp only [← sub_pair_coord idx a b]
    rfl
  rw [hset]
  refine MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_
  refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun r _ => ?_)
  have h1 : Measurable fun z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => z.1 (idx r) j :=
    Matrix.measurable_apply.comp measurable_fst
  have h2 : Measurable fun z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => z.2.1.ofLp (idx r) :=
    (measurable_pi_apply _).comp ((WithLp.measurable_ofLp 2 _).comp
      (measurable_fst.comp measurable_snd))
  have h3 : Measurable fun z : Matrix (Fin n) (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => z.2.2.ofLp (idx r) :=
    (measurable_pi_apply _).comp ((WithLp.measurable_ofLp 2 _).comp
      (measurable_snd.comp measurable_snd))
  exact h1.mul ((h2.const_mul a).add (h3.const_mul b))

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 29.6. Helper: transferred from the conditional error kernel, a sub-sample design score exceeds its threshold with probability at most a negative power of the dimension. -/
theorem pl_sub_score_event_bound {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) (hσ : 0 < σ2) {N : ℕ}
    (hp : 1 ≤ p N)
    (hbd : ∀ᵐ ω ∂μ, ∀ i : Fin N, ∀ j : Fin (p N), |(x N (Z i.val ω)).ofLp j| ≤ 1)
    {q : ℕ} (hq : 0 < q) (idx : Fin q → Fin N) (hidx : Function.Injective idx)
    (a b C : ℝ) (hCpos : 0 < C) (hab : 0 < a ^ 2 + b ^ 2) :
    μ {ω | C * Real.sqrt ((q : ℝ) * Real.log (p N)) / 4 <
      linfNorm (designMap (Matrix.of fun (r : Fin q) (j : Fin (p N)) =>
          (x N (Z (idx r).val ω)).ofLp j)ᵀ
        (a • WithLp.toLp 2 (fun r : Fin q => e (Z (idx r).val ω)) +
          b • WithLp.toLp 2 (fun r : Fin q => V (Z (idx r).val ω))))} ≤
      ENNReal.ofReal (2 * (p N : ℝ) *
        Real.exp (-(C ^ 2 / (32 * ((a ^ 2 + b ^ 2) * σ2))) * Real.log (p N))) := by
  have : Nonempty (Fin (p N)) := ⟨⟨0, hp⟩⟩
  have hs : 0 < (a ^ 2 + b ^ 2) * (σ2 : ℝ) := mul_pos hab (by exact_mod_cast hσ)
  let Xf : Ω → Matrix (Fin N) (Fin (p N)) ℝ := fun ω =>
    Matrix.of fun (i : Fin N) (j : Fin (p N)) => (x N (Z i.val ω)).ofLp j
  let F : Ω → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) := fun ω =>
    (euclideanRows (fun i => e ∘ Z i) N ω, euclideanRows (fun i => V ∘ Z i) N ω)
  have hXf : Measurable Xf :=
    pl_design_measurable hModel.sample_measurable hModel.covariate_measurable N
  have hF : Measurable F :=
    (pl_rows_measurable (fun i => hModel.outcome_error_measurable.comp
      (hModel.sample_measurable i)) N).prodMk
    (pl_rows_measurable (fun i => hModel.treatment_error_measurable.comp
      (hModel.sample_measurable i)) N)
  have : IsProbabilityMeasure (μ.map Xf) :=
    (Measure.isProbabilityMeasure_map_iff hXf.aemeasurable).2 inferInstance
  set t := C * Real.sqrt ((q : ℝ) * Real.log (p N)) / 4 with ht_def
  have ht : 0 ≤ t := by rw [ht_def]; positivity
  let S : Set (Matrix (Fin N) (Fin (p N)) ℝ ×
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :=
    {z | t < linfNorm (designMap (z.1.submatrix idx id)ᵀ
        (a • WithLp.toLp 2 (fun r => z.2.1.ofLp (idx r)) +
          b • WithLp.toLp 2 (fun r => z.2.2.ofLp (idx r))))}
  have hS : MeasurableSet S := pl_sub_pair_score_set_measurable idx a b t
  have hpre : {ω | t < linfNorm (designMap (Matrix.of fun (r : Fin q) (j : Fin (p N)) =>
          (x N (Z (idx r).val ω)).ofLp j)ᵀ
        (a • WithLp.toLp 2 (fun r : Fin q => e (Z (idx r).val ω)) +
          b • WithLp.toLp 2 (fun r : Fin q => V (Z (idx r).val ω))))} =
      (fun ω => (Xf ω, F ω)) ⁻¹' S := rfl
  have hbdA : ∀ᵐ A ∂(μ.map Xf), ∀ i : Fin N, ∀ j : Fin (p N), |A i j| ≤ 1 := by
    have hmeas : MeasurableSet {A : Matrix (Fin N) (Fin (p N)) ℝ |
        ∀ i : Fin N, ∀ j : Fin (p N), |A i j| ≤ 1} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le (continuous_abs.measurable.comp Matrix.measurable_apply) measurable_const
    rw [ae_map_iff hXf.aemeasurable hmeas]
    exact hbd
  have hker := hModel.error_kernel N
  rw [hpre, ← Measure.map_apply (hXf.prodMk hF) hS,
    ← compProd_map_condDistrib hXf.aemeasurable hF.aemeasurable, Measure.compProd_apply hS]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hexp : -t ^ 2 / (2 * (q : ℝ) * ((a ^ 2 + b ^ 2) * σ2)) =
      -(C ^ 2 / (32 * ((a ^ 2 + b ^ 2) * σ2))) * Real.log (p N) := by
    have hL : 0 ≤ Real.log (p N) := Real.log_nonneg (by exact_mod_cast hp)
    rw [ht_def, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hqR.le hL)]
    field_simp
    ring
  calc
    _ ≤ ∫⁻ _A, ENNReal.ofReal (2 * (p N : ℝ) *
        Real.exp (-(C ^ 2 / (32 * ((a ^ 2 + b ^ 2) * σ2))) * Real.log (p N))) ∂(μ.map Xf) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hker, hbdA] with A hA hAbd
      have hnorm : ∀ j : Fin (p N), ∑ r : Fin q, (A (idx r) j) ^ 2 ≤ (q : ℝ) := by
        intro j
        calc ∑ r : Fin q, (A (idx r) j) ^ 2 ≤ ∑ _r : Fin q, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ => (sq_le_one_iff_abs_le_one _).2 (hAbd _ _)
          _ = q := by simp
      have h := pl_sub_pair_score_tail A idx hidx (condDistrib F Xf μ A) σ2 hA a b
        hqR.le hnorm ht
      rw [hexp] at h
      exact h
    _ = _ := by simp

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 29.6. Helper: on the training and held-out events of one fold, the held-out fitted denominator and score are within the sparse rate of their oracle values. -/
theorem pl_cf_event_estimates {n₀ m d : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m) (hmn : m ≤ n₀)
    (hd : 2 ≤ d) (Xtr : Matrix (Fin n₀) (Fin d) ℝ) (Xte : Matrix (Fin m) (Fin d) ℝ)
    (γ0 β0 g h : EuclideanSpace ℝ (Fin d)) (Vtr etr : EuclideanSpace ℝ (Fin n₀))
    (Vte ete : EuclideanSpace ℝ (Fin m)) {θ c Cγ Cη s τ : ℝ}
    (hc : 0 < c) (hCγ : 0 < Cγ) (hCη : 0 < Cη) (hτ : 0 ≤ τ)
    (hsγ : ((coefficientSupport γ0).card : ℝ) ≤ s)
    (hsη : ((coefficientSupport (β0 + θ • γ0)).card : ℝ) ≤ s)
    (hREγ : RestrictedEigenvalue Xtr (coefficientSupport γ0) (c ^ 2 / 2) 3)
    (hREη : RestrictedEigenvalue Xtr (coefficientSupport (β0 + θ • γ0)) (c ^ 2 / 2) 3)
    (hV : linfNorm (designMap Xtrᵀ Vtr) ≤ Cγ * Real.sqrt ((n₀ : ℝ) * Real.log d) / 4)
    (heV : linfNorm (designMap Xtrᵀ (etr + θ • Vtr)) ≤
      Cη * Real.sqrt ((n₀ : ℝ) * Real.log d) / 4)
    (hVte : linfNorm (designMap Xteᵀ Vte) ≤ Cγ * Real.sqrt ((m : ℝ) * Real.log d) / 4)
    (hete : linfNorm (designMap Xteᵀ ete) ≤ Cη * Real.sqrt ((m : ℝ) * Real.log d) / 4)
    (hpred : ∀ v, (m : ℝ)⁻¹ * ‖designMap Xte v‖ ^ 2 ≤
      (n₀ : ℝ)⁻¹ * ‖designMap Xtr v‖ ^ 2 + 2 * τ * l1Norm v ^ 2)
    (hg : IsLassoEstimator Xtr (designMap Xtr γ0 + Vtr)
      (Cγ * Real.sqrt ((n₀ : ℝ) * Real.log d) / (2 * n₀)) g)
    (hh : IsLassoEstimator Xtr (θ • (designMap Xtr γ0 + Vtr) + designMap Xtr β0 + etr)
      (Cη * Real.sqrt ((n₀ : ℝ) * Real.log d) / (2 * n₀)) h) :
    |⟪(designMap Xte γ0 + Vte) - designMap Xte g,
        (designMap Xte γ0 + Vte) - designMap Xte g⟫_ℝ - ⟪Vte, Vte⟫_ℝ| ≤
      ((3 * Cγ ^ 2 + 9 / 4 * Cγ ^ 2) / (c ^ 2 / 2)) * (s * Real.log d) +
        (72 * Cγ ^ 2 / (c ^ 2 / 2) ^ 2) * (τ * s ^ 2 * Real.log d) ∧
    |⟪(designMap Xte γ0 + Vte) - designMap Xte g,
        (θ • (designMap Xte γ0 + Vte) + designMap Xte β0 + ete) - designMap Xte h⟫_ℝ -
        θ * ⟪(designMap Xte γ0 + Vte) - designMap Xte g,
          (designMap Xte γ0 + Vte) - designMap Xte g⟫_ℝ - ⟪Vte, ete⟫_ℝ| ≤
      ((3 * Cγ * Cη + 3 / 2 * |θ| * Cγ ^ 2 + 9 / 8 * (Cγ ^ 2 + Cη ^ 2) +
        9 / 4 * |θ| * Cγ ^ 2) / (c ^ 2 / 2)) * (s * Real.log d) +
        ((36 * (Cγ ^ 2 + Cη ^ 2) + 72 * |θ| * Cγ ^ 2) / (c ^ 2 / 2) ^ 2) *
          (τ * s ^ 2 * Real.log d) := by
  obtain ⟨hid1, hid2, -⟩ := pl_residual_identity Xte γ0 β0 g h Vte ete θ
  have hid3 := (pl_residual_identity Xtr γ0 β0 g h Vtr etr θ).2.2
  have hnR : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmn' : (m : ℝ) ≤ n₀ := by exact_mod_cast hmn
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hsqm : Real.sqrt ((m : ℝ) * Real.log d) ≤ Real.sqrt ((n₀ : ℝ) * Real.log d) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmn' hL.le)
  set w := Real.sqrt ((n₀ : ℝ) * Real.log d) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (mul_pos hnR hL)
  have hww : w * w = n₀ * Real.log d := Real.mul_self_sqrt (mul_pos hnR hL).le
  set u := w / (2 * n₀) with hu_def
  have hu0 : 0 ≤ u := by positivity
  have hu : (n₀ : ℝ) * (u * u) = Real.log d / 4 := by
    rw [hu_def]
    field_simp
    rw [show w ^ 2 = w * w from sq w, hww]
    ring
  have hmu : (m : ℝ) * (u * u) ≤ Real.log d / 4 := by
    rw [← hu]; exact mul_le_mul_of_nonneg_right hmn' (mul_self_nonneg u)
  have hlγ : Cγ * w / (2 * n₀) = Cγ * u := mul_div_assoc _ _ _
  have hlη : Cη * w / (2 * n₀) = Cη * u := mul_div_assoc _ _ _
  have hlamγ : 0 < Cγ * w / (2 * n₀) := by positivity
  have hlamη : 0 < Cη * w / (2 * n₀) := by positivity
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
  have hScoreγ : (2 / (n₀ : ℝ)) * linfNorm (designMap Xtrᵀ Vtr) ≤ Cγ * w / (2 * n₀) := by
    calc (2 / (n₀ : ℝ)) * linfNorm (designMap Xtrᵀ Vtr) ≤ (2 / (n₀ : ℝ)) * (Cγ * w / 4) :=
          mul_le_mul_of_nonneg_left hV (by positivity)
      _ = _ := by field_simp; ring
  have hScoreη : (2 / (n₀ : ℝ)) * linfNorm (designMap Xtrᵀ (etr + θ • Vtr)) ≤
      Cη * w / (2 * n₀) := by
    calc (2 / (n₀ : ℝ)) * linfNorm (designMap Xtrᵀ (etr + θ • Vtr)) ≤
          (2 / (n₀ : ℝ)) * (Cη * w / 4) := mul_le_mul_of_nonneg_left heV (by positivity)
      _ = _ := by field_simp; ring
  have hκ0 : 0 < c ^ 2 / 2 := by positivity
  obtain ⟨hγ1, hγ2, -⟩ := lasso_event_bounds Xtr γ0 g Vtr _ hSγ hn₀ hκ0 hlamγ hREγ hScoreγ hg
  rw [hid3] at hh
  obtain ⟨hη1, hη2, -⟩ := lasso_event_bounds Xtr (β0 + θ • γ0) h (etr + θ • Vtr) _ hSη hn₀ hκ0
    hlamη hREη hScoreη hh
  rw [hlγ] at hγ1 hγ2
  rw [hlη] at hη1 hη2
  have hle : linfNorm (designMap Xteᵀ ete) ≤ Cη * n₀ * u / 2 := by
    calc _ ≤ Cη * w / 4 := hete.trans (by gcongr)
      _ = Cη * n₀ * u / 2 := by rw [hu_def]; field_simp; ring
  have hlv : linfNorm (designMap Xteᵀ Vte) ≤ Cγ * n₀ * u / 2 := by
    calc _ ≤ Cγ * w / 4 := hVte.trans (by gcongr)
      _ = Cγ * n₀ * u / 2 := by rw [hu_def]; field_simp; ring
  have hle0 : 0 ≤ linfNorm (designMap Xteᵀ ete) := linfNorm_nonneg _
  have hlv0 : 0 ≤ linfNorm (designMap Xteᵀ Vte) := linfNorm_nonneg _
  have hl1a0 : 0 ≤ l1Norm (g - γ0) := l1Norm_nonneg _
  have hl1b0 : 0 ≤ l1Norm (h - (β0 + θ • γ0)) := l1Norm_nonneg _
  have hθ := abs_nonneg θ
  have t1 : l1Norm (g - γ0) * linfNorm (designMap Xteᵀ ete) ≤ 3 / 2 * Cγ * Cη * s * Real.log d / (c ^ 2 / 2) := by
    calc l1Norm (g - γ0) * linfNorm (designMap Xteᵀ ete) ≤ (12 * (Cγ * u) * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2)) * (Cη * n₀ * u / 2) :=
          mul_le_mul hγ2 hle hle0 (by positivity)
      _ = 3 / 2 * Cγ * Cη * ((coefficientSupport γ0).card : ℝ) * Real.log d / (c ^ 2 / 2) := by rw [show Real.log (d : ℝ) = 4 * ((n₀ : ℝ) * (u * u)) by linarith [hu]]; field_simp; ring
      _ ≤ _ := by gcongr
  have t2 : l1Norm (h - (β0 + θ • γ0)) * linfNorm (designMap Xteᵀ Vte) ≤ 3 / 2 * Cγ * Cη * s * Real.log d / (c ^ 2 / 2) := by
    calc l1Norm (h - (β0 + θ • γ0)) * linfNorm (designMap Xteᵀ Vte) ≤ (12 * (Cη * u) * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2)) * (Cγ * n₀ * u / 2) :=
          mul_le_mul hη2 hlv hlv0 (by positivity)
      _ = 3 / 2 * Cγ * Cη * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) * Real.log d / (c ^ 2 / 2) := by rw [show Real.log (d : ℝ) = 4 * ((n₀ : ℝ) * (u * u)) by linarith [hu]]; field_simp; ring
      _ ≤ _ := by gcongr
  have t3 : l1Norm (g - γ0) * linfNorm (designMap Xteᵀ Vte) ≤ 3 / 2 * Cγ ^ 2 * s * Real.log d / (c ^ 2 / 2) := by
    calc l1Norm (g - γ0) * linfNorm (designMap Xteᵀ Vte) ≤ (12 * (Cγ * u) * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2)) * (Cγ * n₀ * u / 2) :=
          mul_le_mul hγ2 hlv hlv0 (by positivity)
      _ = 3 / 2 * Cγ ^ 2 * ((coefficientSupport γ0).card : ℝ) * Real.log d / (c ^ 2 / 2) := by rw [show Real.log (d : ℝ) = 4 * ((n₀ : ℝ) * (u * u)) by linarith [hu]]; field_simp; ring
      _ ≤ _ := by gcongr
  have hA : ‖designMap Xte (g - γ0)‖ ^ 2 ≤ 9 / 4 * Cγ ^ 2 * s * Real.log d / (c ^ 2 / 2) +
      72 * τ * Cγ ^ 2 * s ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2 := by
    have hp := hpred (g - γ0)
    have h1 : (n₀ : ℝ)⁻¹ * ‖designMap Xtr (g - γ0)‖ ^ 2 ≤ 9 * (Cγ * u) ^ 2 * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2) := by
      rw [← one_div]; exact hγ1
    have h2 : l1Norm (g - γ0) ^ 2 ≤ (12 * (Cγ * u) * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ hl1a0 hγ2 2
    have h3 : (m : ℝ)⁻¹ * ‖designMap Xte (g - γ0)‖ ^ 2 ≤ 9 * (Cγ * u) ^ 2 * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2) +
        2 * τ * (12 * (Cγ * u) * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2)) ^ 2 :=
      hp.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
    calc ‖designMap Xte (g - γ0)‖ ^ 2 = m * ((m : ℝ)⁻¹ * ‖designMap Xte (g - γ0)‖ ^ 2) := by field_simp
      _ ≤ m * (9 * (Cγ * u) ^ 2 * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2) + 2 * τ * (12 * (Cγ * u) * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hmR.le
      _ = (9 * Cγ ^ 2 * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2) + 288 * τ * Cγ ^ 2 * ((coefficientSupport γ0).card : ℝ) ^ 2 / (c ^ 2 / 2) ^ 2) * (m * (u * u)) := by ring
      _ ≤ (9 * Cγ ^ 2 * ((coefficientSupport γ0).card : ℝ) / (c ^ 2 / 2) + 288 * τ * Cγ ^ 2 * ((coefficientSupport γ0).card : ℝ) ^ 2 / (c ^ 2 / 2) ^ 2) * (Real.log d / 4) :=
          mul_le_mul_of_nonneg_left hmu (by positivity)
      _ = 9 / 4 * Cγ ^ 2 * ((coefficientSupport γ0).card : ℝ) * Real.log d / (c ^ 2 / 2) +
          72 * τ * Cγ ^ 2 * ((coefficientSupport γ0).card : ℝ) ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hB : ‖designMap Xte (h - (β0 + θ • γ0))‖ ^ 2 ≤ 9 / 4 * Cη ^ 2 * s * Real.log d / (c ^ 2 / 2) +
      72 * τ * Cη ^ 2 * s ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2 := by
    have hp := hpred (h - (β0 + θ • γ0))
    have h1 : (n₀ : ℝ)⁻¹ * ‖designMap Xtr (h - (β0 + θ • γ0))‖ ^ 2 ≤
        9 * (Cη * u) ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2) := by
      rw [← one_div]; exact hη1
    have h2 : l1Norm (h - (β0 + θ • γ0)) ^ 2 ≤ (12 * (Cη * u) * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ hl1b0 hη2 2
    have h3 : (m : ℝ)⁻¹ * ‖designMap Xte (h - (β0 + θ • γ0))‖ ^ 2 ≤ 9 * (Cη * u) ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2) +
        2 * τ * (12 * (Cη * u) * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2)) ^ 2 :=
      hp.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
    calc ‖designMap Xte (h - (β0 + θ • γ0))‖ ^ 2 = m * ((m : ℝ)⁻¹ * ‖designMap Xte (h - (β0 + θ • γ0))‖ ^ 2) := by field_simp
      _ ≤ m * (9 * (Cη * u) ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2) + 2 * τ * (12 * (Cη * u) * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hmR.le
      _ = (9 * Cη ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2) + 288 * τ * Cη ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) ^ 2 / (c ^ 2 / 2) ^ 2) * (m * (u * u)) := by ring
      _ ≤ (9 * Cη ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) / (c ^ 2 / 2) + 288 * τ * Cη ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) ^ 2 / (c ^ 2 / 2) ^ 2) * (Real.log d / 4) :=
          mul_le_mul_of_nonneg_left hmu (by positivity)
      _ = 9 / 4 * Cη ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) * Real.log d / (c ^ 2 / 2) +
          72 * τ * Cη ^ 2 * ((coefficientSupport (β0 + θ • γ0)).card : ℝ) ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t4 : ‖designMap Xte (g - γ0)‖ * ‖designMap Xte (h - (β0 + θ • γ0))‖ ≤ (‖designMap Xte (g - γ0)‖ ^ 2 + ‖designMap Xte (h - (β0 + θ • γ0))‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖designMap Xte (g - γ0)‖ - ‖designMap Xte (h - (β0 + θ • γ0))‖)]
  constructor
  · rw [hid1]
    refine (pl_denominator_remainder Xte Vte (g - γ0)).trans ?_
    calc 2 * (l1Norm (g - γ0) * linfNorm (designMap Xteᵀ Vte)) + ‖designMap Xte (g - γ0)‖ ^ 2 ≤ 2 * (3 / 2 * Cγ ^ 2 * s * Real.log d / (c ^ 2 / 2)) +
          (9 / 4 * Cγ ^ 2 * s * Real.log d / (c ^ 2 / 2) +
            72 * τ * Cγ ^ 2 * s ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left t3 two_pos.le) hA
      _ = _ := by ring
  · rw [hid2, hid1]
    have hsplit : ⟪Vte - designMap Xte (g - γ0), θ • (Vte - designMap Xte (g - γ0)) +
        (ete - designMap Xte (h - (β0 + θ • γ0)) + θ • designMap Xte (g - γ0))⟫_ℝ -
        θ * ⟪Vte - designMap Xte (g - γ0), Vte - designMap Xte (g - γ0)⟫_ℝ - ⟪Vte, ete⟫_ℝ =
        ⟪Vte - designMap Xte (g - γ0),
          ete - designMap Xte (h - (β0 + θ • γ0)) + θ • designMap Xte (g - γ0)⟫_ℝ -
          ⟪Vte, ete⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
      ring
    rw [hsplit]
    refine (pr_score_remainder Xte ete Vte (g - γ0) (h - (β0 + θ • γ0)) θ).trans ?_
    calc l1Norm (g - γ0) * linfNorm (designMap Xteᵀ ete) + l1Norm (h - (β0 + θ • γ0)) * linfNorm (designMap Xteᵀ Vte) + |θ| * (l1Norm (g - γ0) * linfNorm (designMap Xteᵀ Vte)) + ‖designMap Xte (g - γ0)‖ * ‖designMap Xte (h - (β0 + θ • γ0))‖ + |θ| * ‖designMap Xte (g - γ0)‖ ^ 2 ≤
        3 / 2 * Cγ * Cη * s * Real.log d / (c ^ 2 / 2) + 3 / 2 * Cγ * Cη * s * Real.log d / (c ^ 2 / 2) +
          |θ| * (3 / 2 * Cγ ^ 2 * s * Real.log d / (c ^ 2 / 2)) +
          ((9 / 4 * Cγ ^ 2 * s * Real.log d / (c ^ 2 / 2) +
              72 * τ * Cγ ^ 2 * s ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2) +
            (9 / 4 * Cη ^ 2 * s * Real.log d / (c ^ 2 / 2) +
              72 * τ * Cη ^ 2 * s ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2)) / 2 +
          |θ| * (9 / 4 * Cγ ^ 2 * s * Real.log d / (c ^ 2 / 2) +
              72 * τ * Cγ ^ 2 * s ^ 2 * Real.log d / (c ^ 2 / 2) ^ 2) :=
          add_le_add (add_le_add (add_le_add (add_le_add t1 t2)
            (mul_le_mul_of_nonneg_left t3 hθ)) (t4.trans (by linarith)))
            (mul_le_mul_of_nonneg_left hA hθ)
      _ = _ := by ring

end Hansen_METRICS.Ch29
