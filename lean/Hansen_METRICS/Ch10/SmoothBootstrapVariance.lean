import Hansen_METRICS.Ch10.BootstrapEfronMoments

noncomputable section

open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix

namespace Hansen_METRICS.Ch10

/-- ECON Theorem 10.10. The empirical average of the squared Euclidean norm. -/
def empiricalNormSq {Ω : Type*} {m : ℕ} (W : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (ω : Ω) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖W i ω‖ ^ 2

set_option maxHeartbeats 450000 in
/-- ECON Theorem 10.10. The empirical second moment converges in probability
under precisely a second moment of the original Euclidean observations. -/
theorem empiricalNormSq_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {W : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : ∀ i, Measurable (W i)) (hi : iIndepFun W P)
    (hd : ∀ i, IdentDistrib (W i) (W 0) P P) (h₂ : MemLp (W 0) 2 P) :
    TendstoInMeasure P (empiricalNormSq W) atTop (fun _ => ∫ ω, ‖W 0 ω‖ ^ 2 ∂P) := by
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun z => ‖z‖ ^ 2
  have hf : Measurable f := measurable_norm.pow_const 2
  have hf₂ : Integrable (fun ω => f (W 0 ω)) P := by
    simpa only [f, ENNReal.toReal_ofNat, Real.rpow_two] using h₂.integrable_norm_rpow'
  exact ch10c_tendstoInMeasure_mean_real (X := fun i ω => f (W i ω)) (fun i => hf.comp (hW i))
    (hi.comp (fun _ => f) (fun _ => hf)) (fun i => (hd i).comp hf) hf₂

/-- ECON Theorem 10.10. The Rosenthal bound for the order-two-s bootstrap moment. -/
def efronEvenMomentBound (m s : ℕ) (B : ℝ) : ℝ :=
  (m : ℝ) ^ s * ((m : ℝ) * (AppB.rosenthalConst (2 * s : ℕ) *
    (B ^ (((2 * s : ℕ) : ℝ) / 2) + B ^ (2 * s - 2) * B)))

private theorem smooth_root_fourth_bound {Ω : Type*} [MeasurableSpace Ω] {m k p n : ℕ}
    (hn : 0 < n) (hp : 1 ≤ p)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) (μ : EuclideanSpace ℝ (Fin m))
    {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B)
    (hBnd : ∀ x y (a : ℝ), ‖x - μ‖ ≤ 1 → 1 ≤ a →
      ‖a • (g y - g x)‖ ^ 4 ≤ D * (‖a • (y - x)‖ ^ 4 + ‖a • (y - x)‖ ^ (4 * p)))
    (hclose : ‖ch10c_sampleMean W n ω - μ‖ ≤ 1) (hT : empiricalNormSq W n ω ≤ B) :
    ∫ ι, ‖Real.sqrt n • (g (ch10c_bootMean W n ω ι) - g (ch10c_sampleMean W n ω))‖ ^ 4
      ∂(ch10c_efronKernel Ω n ω) ≤
    D * (efronEvenMomentBound m 2 B + efronEvenMomentBound m (2 * p) B) := by
  let U := ch10c_bootMeanRoot W n ω
  let κ := ch10c_efronKernel Ω n ω
  let f := fun ι : Fin n → Fin n => ‖U ι‖ ^ 4
  let t := fun ι : Fin n → Fin n => ‖U ι‖ ^ (4 * p)
  have hSqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    have ho : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_of_lt hn)
    simpa using Real.sqrt_le_sqrt ho
  have hM2 := efron_vector_moment_le hn (show 0 < (2 : ℕ) by decide) W ω hB hT
  have hMp := efron_vector_moment_le hn (show 0 < 2 * p by omega) W ω hB hT
  have hf : Integrable f κ := Integrable.of_finite
  have ht : Integrable t κ := Integrable.of_finite
  calc
    _ ≤ ∫ ι, D * (f ι + t ι) ∂κ :=
      integral_mono Integrable.of_finite Integrable.of_finite fun ι => hBnd _ _ _ hclose hSqrt
    _ = D * ((∫ ι, f ι ∂κ) + ∫ ι, t ι ∂κ) := by rw [integral_const_mul, integral_add hf ht]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hD
      exact add_le_add hM2 (by simpa only [efronEvenMomentBound, t, U, κ, ← Nat.mul_assoc] using hMp)

set_option maxHeartbeats 400000 in
/-- ECON Theorem 10.10. With a globally bounded highest derivative, the
smooth bootstrap root has tight conditional fourth moments and its conditional
covariance converges to the delta-method sandwich. -/
theorem theorem_10_10 {Ω : Type*} [MeasurableSpace Ω] {𝓨 : Type*} [MeasurableSpace 𝓨]
    {m k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → 𝓨} {h : 𝓨 → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {μ : EuclideanSpace ℝ (Fin m)} {V : Matrix (Fin m) (Fin m) ℝ}
    (hYmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hh : Measurable h) (hL2 : MemLp (fun ω => h (Y 0 ω)) 2 P)
    (hμ : μ = ∫ ω, h (Y 0 ω) ∂P)
    (hV : ∀ i j, V i j = cov[fun ω => WithLp.ofLp (h (Y 0 ω)) i,
      fun ω => WithLp.ofLp (h (Y 0 ω)) j; P])
    {p : ℕ} (hp : 1 ≤ p) (hgCp : ContDiff ℝ p g)
    (hbd : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C) :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      P {ω | C < ∫ ι, ‖Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
          g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω))‖ ^ 4 ∂(ch10c_efronKernel Ω n ω)}
        ≤ ENNReal.ofReal δ) ∧
    (∀ i j : Fin k, TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω _ => ch10c_bootCov (ch10c_efronKernel Ω)
        (fun n ω ι => Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
          g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω))) n ω i j)
      (fun _ => ((ch10c_jacobian g μ).transpose * V * ch10c_jacobian g μ) i j)) := by
  let W := fun i ω => h (Y i ω)
  let Z := fun (n : ℕ) ω ι => Real.sqrt n • (g (ch10c_bootMean W n ω ι) - g (ch10c_sampleMean W n ω))
  let J := ch10c_jacobian g μ
  have hW (i : ℕ) : Measurable (W i) := hh.comp (hYmeas i)
  have hWi : iIndepFun W P := hindep.comp (fun _ => h) (fun _ => hh)
  have hWd (i : ℕ) : IdentDistrib (W i) (W 0) P P := (hident i).comp hh
  obtain ⟨D, hD, hBnd⟩ := smooth_scaled_increment_fourth_le hp hgCp hbd μ
  have hμt := ch10c_sampleMean_tendstoInMeasure hW hWi hWd (hL2.integrable one_le_two)
  rw [← hμ] at hμt
  let q := ∫ ω, ‖W 0 ω‖ ^ 2 ∂P
  let B := |q| + 1
  have hB : 1 ≤ B := by dsimp only [B]; linarith [abs_nonneg q]
  have hq := empiricalNormSq_tendsto hW hWi hWd hL2
  let K := fun s : ℕ => efronEvenMomentBound m s B
  have hFour : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ n in atTop,
      P {ω | C < ∫ ι, ‖Z n ω ι‖ ^ 4 ∂(ch10c_efronKernel Ω n ω)}
        ≤ ENNReal.ofReal δ := by
    intro δ hδ
    refine ⟨D * (K 2 + K (2 * p)), ?_⟩
    have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    have hme := ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_dist.mp hμt 1 one_pos) _ hδ2
    have hqe := ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_dist.mp hq 1 one_pos) _ hδ2
    filter_upwards [eventually_gt_atTop (0 : ℕ), hme, hqe] with n hn hm hq
    let A := {ω | 1 ≤ dist (ch10c_sampleMean W n ω) μ}
    let T := {ω | 1 ≤ dist (empiricalNormSq W n ω) q}
    calc
      _ ≤ P (A ∪ T) := by
        refine measure_mono fun ω hω => ?_
        by_contra hnBad
        have hb1 := not_or.mp (show ¬(ω ∈ A ∨ ω ∈ T) from hnBad)
        have hclose : ‖ch10c_sampleMean W n ω - μ‖ ≤ 1 := by
          rw [← dist_eq_norm]
          exact (lt_of_not_ge hb1.1).le
        have hT : empiricalNormSq W n ω ≤ B := by
          have hh' : dist (empiricalNormSq W n ω) q < 1 := lt_of_not_ge hb1.2
          rw [Real.dist_eq, abs_lt] at hh'
          exact le_of_lt (by dsimp only [B]; linarith [hh'.2, le_abs_self q])
        have hInt : (∫ ι, ‖Z n ω ι‖ ^ 4 ∂(ch10c_efronKernel Ω n ω)) ≤ D * (K 2 + K (2 * p)) :=
          smooth_root_fourth_bound hn hp W ω g μ hD hB hBnd hclose hT
        exact (not_lt_of_ge hInt) hω
      _ ≤ P A + P T := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hm hq
      _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hVpsd := ch10c_posSemidef_cov (W := W 0) hL2 hV
  have hJ : (J.transpose * V * J).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hVpsd.conjTranspose_mul_mul_same J
  have hgC1 : ContDiffAt ℝ 1 g μ := (hgCp.of_le (by exact_mod_cast hp)).contDiffAt
  have hCLT := theorem_10_7 hYmeas hindep hident hh hL2 hμ hV hgCp.continuous.measurable hgC1
  exact ⟨hFour, efron_covariance_of_fourth_tight hJ hCLT hFour⟩

/-- ECON Theorem 10.10. The fixed-`n`, `B → ∞` half of "consistent as in
Theorem 10.9": at every sample size `n` and sample point `ω`, the
`B`-replication bootstrap variance of the smooth root
`Z_n* = √n (g(h̄*) − g(h̄))` converges in bootstrap probability, as `B → ∞`,
to the ideal conditional covariance `var*[Z_n*]` that `theorem_10_10` sends to
the delta-method sandwich. No moment or smoothness condition is needed,
because the Efron resampling law is finitely supported. -/
theorem theorem_10_10_replications {Ω : Type*} [MeasurableSpace Ω] {𝓨 : Type*}
    {m k : ℕ} (Y : ℕ → Ω → 𝓨) (h : 𝓨 → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (ω : Ω) (i j : Fin k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun B : ℕ => (Measure.pi fun _ : Fin B => ch10c_efronKernel Ω n ω)
      {x | ε < |ch10c_bootVarB
          (fun ι => Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
            g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω))) B x i j -
        ch10c_bootCov (ch10c_efronKernel Ω)
          (fun n ω ι => Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
            g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω))) n ω i j|}) atTop (𝓝 0) := by
  let Z := fun ι : Fin n → Fin n => Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
    g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω))
  have hZ : Measurable Z := measurable_of_finite _
  have hZ2 : MemLp Z 2 (ch10c_efronKernel Ω n ω) :=
    MemLp.of_bound hZ.aestronglyMeasurable (∑ ι, ‖Z ι‖)
      (Eventually.of_forall fun ι =>
        Finset.single_le_sum (f := fun ι => ‖Z ι‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ ι))
  exact ch10c_bootVarB_tendsto (ch10c_efronKernel Ω n ω) hZ hZ2 hε i j

end Hansen_METRICS.Ch10
