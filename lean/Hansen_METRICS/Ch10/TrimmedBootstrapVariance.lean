import Hansen_METRICS.Ch06.AsymptoticReview
import Hansen_METRICS.Ch10.SmoothBootstrapVariance

noncomputable section

open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix

namespace Hansen_METRICS.Ch10

private theorem trim_tendstoInDistStarBC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Z : ∀ n, Ω → (Fin n → Fin n) → EuclideanSpace ℝ (Fin k)}
    {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν] {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop atTop)
    (hCLT : TendstoInDistStarBC P (ch10c_efronKernel Ω) Z ν) :
    TendstoInDistStarBC P (ch10c_efronKernel Ω) (fun n ω ι => ch10c_trim (τ n) (Z n ω ι)) ν := by
  apply ch10c_tendstoInDistStarBC_of_sub (fun _ _ => measurable_of_finite _)
    (fun _ _ => measurable_of_finite _) hCLT
  intro ε hε
  rw [tendstoInMeasure_iff_norm]
  intro ζ hζ
  obtain ⟨R, hR⟩ := ch10c_tight_of_tendstoInDistStarBC
    (fun _ _ => measurable_of_finite _) hCLT (half_pos hζ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hR R le_rfl)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hτ.eventually_ge_atTop R] with n hn
  refine measure_mono fun ω hω => ?_
  have hsub :
      {ι | ε < dist (ch10c_trim (τ n) (Z n ω ι) - Z n ω ι) 0} ⊆
        {ι | R ≤ ‖Z n ω ι‖} := by
    intro ι hι
    simp only [mem_ofPred_eq] at hι ⊢
    by_contra hnR
    have hle : ‖Z n ω ι‖ ≤ τ n := (lt_of_not_ge hnR).le.trans hn
    simp [ch10c_trim, hle, not_lt_of_ge hε.le] at hι
  have hl := measureReal_mono (μ := ch10c_efronKernel Ω n ω) hsub
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at hω ⊢
  exact (half_lt_self hζ).trans_le (hω.trans hl)

private def maxNormalized {Ω : Type*} {m : ℕ}
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ((Finset.sup (Finset.range n) fun i => ‖W i ω‖₊ : ℝ≥0) : ℝ)

private theorem maxNormalized_tendsto {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, IdentDistrib (W i) (W 0) P P) (h₂ : MemLp (W 0) 2 P) :
    TendstoInMeasure P (maxNormalized W) atTop (fun _ => 0) := by
  have hnorm : ∀ i, IdentDistrib (fun ω => ‖W i ω‖) (fun ω => ‖W 0 ω‖) P P :=
    fun i => (hd i).comp measurable_norm
  have hInt : Integrable (fun ω => |‖W 0 ω‖| ^ (2 : ℝ)) P := by
    simpa only [abs_norm, ENNReal.toReal_ofNat] using h₂.integrable_norm_rpow'
  have hUI : UniformIntegrable (fun i ω => |‖W i ω‖| ^ (2 : ℝ)) 1 P :=
    MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hInt) (fun i => (hnorm i).comp
        (measurable_abs.pow_const _))
  convert Ch06.theorem_6_15_uniformIntegrable (by norm_num : (0 : ℝ) < 2) hUI using 3
  simp only [maxNormalized]
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _), one_div]
  congr 3
  funext i
  exact NNReal.eq (by simp only [coe_nnnorm, Real.norm_eq_abs, abs_norm])

private theorem raw_efron_deviation_le {m n : ℕ} (hn : 0 < n) (hm : 0 < m)
    (z : Fin n → EuclideanSpace ℝ (Fin m)) {B b η K : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hK : 0 < K)
    (hz : (n : ℝ)⁻¹ * ∑ j, ‖z j‖ ^ 2 ≤ B)
    (hmax : ∀ j, ‖z j‖ ≤ b * Real.sqrt n)
    (hnlarge : 4 * (m : ℝ) ^ 2 * B / Real.sqrt n + 8 * (m : ℝ) * b * η ≤ η ^ 2 / K) :
    ch10j_efronIndexMeasure n {ι | η < ‖ch10_bootstrapMean z ι - ch10_sampleMean z‖} ≤
      ENNReal.ofReal (2 * (m : ℝ) * Real.exp (-K * Real.sqrt n)) := by
  let μ := ch10j_efronIndexMeasure n
  let s := Real.sqrt (n : ℝ)
  let c := ch10_sampleMean z
  let X := fun (i : Fin n) (ι : Fin n → Fin n) => z (ι i) - c
  let M := 2 * b * s
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < s := Real.sqrt_pos.mpr hnR
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hNonempty : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hInd : iIndepFun X μ := by
    have := ch10j_isProbabilityMeasure_uniformFin hn
    exact iIndepFun_pi (μ := fun _ : Fin n => ch10j_uniformFin n)
      (X := fun _ j => z j - c) (fun _ => (measurable_of_finite _).aemeasurable)
  have hmeas (i : Fin n) : AEMeasurable (X i) μ := (measurable_of_finite _).aemeasurable
  have hc : ‖c‖ ≤ b * s := by
    simp only [c, ch10_sampleMean, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    calc
      _ ≤ (n : ℝ)⁻¹ * ∑ j, ‖z j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hnR.le)
      _ ≤ (n : ℝ)⁻¹ * (↑n * (b * s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnR.le)
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hmax j)
      _ = _ := by field_simp [hnR.ne']
  have hMean (i : Fin n) : (∫ ι, X i ι ∂μ) = 0 := by
    change (∫ ι, z (ι i) - c ∂(ch10j_efronIndexMeasure n)) = 0
    rw [ch10_integral_efron_coord i (fun j => z j - c), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hnR.ne', one_smul]
    exact sub_self c
  have hBound (i : Fin n) (j : Fin m) : ∀ᵐ ι ∂μ, |X i ι j| ≤ M := by
    exact Eventually.of_forall fun ι =>
      (ch10c_abs_coord_le _ j).trans ((norm_sub_le _ _).trans (by dsimp [X, M]; linarith [hmax (ι i)]))
  have hSq (j : Fin m) (i : Fin n) : (∫ ι, (X i ι j) ^ 2 ∂μ) ≤ B := by
    let zj := fun u : Fin n => z u j
    have hcoord : c j = ch10_sampleMean zj := by
      simp [c, zj, ch10_sampleMean, Finset.sum_apply]
    change (∫ ι, ((z (ι i) - c) j) ^ 2 ∂(ch10j_efronIndexMeasure n)) ≤ B
    rw [ch10_integral_efron_coord i (fun u => ((z u - c) j) ^ 2)]
    simp only [PiLp.sub_apply, hcoord]
    change ch10_sampleCentralMoment zj 2 ≤ B
    rw [ch10c_centralMoment_two hn zj]
    have hu (u : Fin n) : (z u j) ^ 2 ≤ ‖z u‖ ^ 2 := by
      rw [← sq_abs (z u j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ch10c_abs_coord_le (z u) j) _
    have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun u _ => hu u))
      (inv_nonneg.mpr hnR.le)
    dsimp [zj]
    linarith [h.trans hz, sq_nonneg ((n : ℝ)⁻¹ * ∑ u, zj u)]
  let S : ℝ := ⨆ j : Fin m, ∑ i : Fin n, ∫ ι, (X i ι j) ^ 2 ∂μ
  have hS0 : 0 ≤ S := le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hm⟩
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ι => sq_nonneg _)
  have hSB : S ≤ (n : ℝ) * B := by
    apply ciSup_le
    intro j
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hSq j i)
  have hε : 0 < (n : ℝ) * η := mul_pos hnR hη
  have hBern := AppB.result_bernstein_s_inequality_vectors hInd hmeas hMean hBound hε
  have hEq (ι : Fin n → Fin n) :
      (∑ i, X i ι) = (n : ℝ) • (ch10_bootstrapMean z ι - c) := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ch10_bootstrapMean, ch10_sampleMean, ch10_resample,
      smul_sub, ← mul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  have hsub : {ι | η < ‖ch10_bootstrapMean z ι - ch10_sampleMean z‖} ⊆
      {ι | (n : ℝ) * η < ‖∑ i, X i ι‖} := by
    intro ι hι
    simp only [mem_ofPred_eq, hEq, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
    exact mul_lt_mul_of_pos_left hι hnR
  refine (measure_mono hsub).trans (hBern.trans (ENNReal.ofReal_le_ofReal ?_))
  gcongr
  let d := 4 * (m : ℝ) ^ 2 * S + 4 * m * M * ((n : ℝ) * η)
  have hd : 0 < d := by dsimp [d, M]; positivity
  change -((n : ℝ) * η) ^ 2 / d ≤ -K * s
  have hdle : d ≤ (n : ℝ) * s * (η ^ 2 / K) := by
    calc
      _ ≤ 4 * (m : ℝ) ^ 2 * (n * B) + 4 * m * M * ((n : ℝ) * η) := by dsimp only [d]; gcongr
      _ = (n : ℝ) * s * (4 * (m : ℝ) ^ 2 * B / s + 8 * m * b * η) := by
        dsimp [M]
        field_simp [hs.ne']
        ring
      _ ≤ _ := by gcongr
  apply (div_le_iff₀ hd).mpr
  have hscale := mul_le_mul_of_nonneg_left hdle (mul_nonneg hK.le hs.le)
  calc
    _ = -((K * s) * ((n : ℝ) * s * (η ^ 2 / K))) := by
      have hprod : (K * s) * ((n : ℝ) * s * (η ^ 2 / K)) = s ^ 2 * ((n : ℝ) * η ^ 2) := by
        field_simp [hK.ne']
      rw [hprod, hs2]
      ring
    _ ≤ _ := by linarith

private theorem local_lipschitz_ball {m k : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {μ : EuclideanSpace ℝ (Fin m)} (hg : ContDiffAt ℝ 1 g μ) :
    ∃ η : ℝ, 0 < η ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ x y,
      ‖x - μ‖ ≤ η → ‖y - x‖ ≤ η → ‖g y - g x‖ ≤ L * ‖y - x‖ := by
  have hdiff : ∀ᶠ z in 𝓝 μ, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have hc := hg.continuousAt_fderiv (by simp)
  let L := ‖fderiv ℝ g μ‖ + 1
  have hB : ∀ᶠ z in 𝓝 μ, ‖fderiv ℝ g z‖ < L :=
    hc.norm.eventually (Iio_mem_nhds (by dsimp [L]; linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and hB)
  refine ⟨ρ / 3, by positivity, L, by positivity, fun x y hx hy => ?_⟩
  have hx' : x ∈ Metric.ball μ ρ := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hy' : y ∈ Metric.ball μ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : ‖y - μ‖ ≤ ‖y - x‖ + ‖x - μ‖ := by
      simpa only [sub_add_sub_cancel] using (norm_add_le (y - x) (x - μ))
    linarith
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
    (fun z hz => (hball z hz).1) (fun z hz => (hball z hz).2.le) (convex_ball μ ρ) hx' hy'

set_option maxHeartbeats 500000 in
/-- ECON Theorem 10.12. Trimming a smooth bootstrap root at a diverging
level bounded by an exponential in the square root of the sample size
gives consistent conditional variance under second moments. -/
theorem trimmed_bootstrap_covariance {Ω : Type*} [MeasurableSpace Ω] {𝓨 : Type*} [MeasurableSpace 𝓨]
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
    (hg : Measurable g) (hgC1 : ContDiffAt ℝ 1 g μ)
    {τ : ℕ → ℝ} (hτpos : ∀ᶠ n in atTop, 0 < τ n) (hτ : Tendsto τ atTop atTop)
    (hτrate : ∃ c C : ℝ, ∀ᶠ n : ℕ in atTop, τ n ≤ C * Real.exp (c * Real.sqrt n)) (i j : Fin k) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω _ => ch10c_bootCov (ch10c_efronKernel Ω)
        (fun n ω ι => ch10c_trim (τ n)
          (Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
            g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω)))) n ω i j)
      (fun _ => ((ch10c_jacobian g μ).transpose * V * ch10c_jacobian g μ) i j) := by
  let W := fun i ω => h (Y i ω)
  let Z := fun (n : ℕ) ω ι => Real.sqrt n • (g (ch10c_bootMean W n ω ι) - g (ch10c_sampleMean W n ω))
  let T := fun n ω ι => ch10c_trim (τ n) (Z n ω ι)
  let J := ch10c_jacobian g μ
  let S := J.transpose * V * J
  have hPSD : S.PosSemidef := by
    have hd := ch10c_posSemidef_cov (W := W 0) hL2 hV
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using hd.conjTranspose_mul_mul_same J
  have hCLT := trim_tendstoInDistStarBC (Z := Z) hτ
    (theorem_10_7 hYmeas hindep hident hh hL2 hμ hV hg hgC1)
  suffices hFour : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ n in atTop,
      P {ω | C < ∫ ι, ‖T n ω ι‖ ^ 4 ∂(ch10c_efronKernel Ω n ω)} ≤ ENNReal.ofReal δ by
    exact efron_covariance_of_fourth_tight hPSD hCLT hFour i j
  intro δ hδ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, Eventually.of_forall fun n => ?_⟩
    have hz (x : EuclideanSpace ℝ (Fin 0)) : x = 0 := Subsingleton.elim _ _
    have ht (ω : Ω) (ι : Fin n → Fin n) : T n ω ι = 0 := by
      simp [T, Z, hz (ch10c_bootMean W n ω ι), hz (ch10c_sampleMean W n ω), ch10c_trim]
    simp [ht]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨c, C, hτc⟩ := hτrate
  obtain ⟨η, hη, L, hL, hgLip⟩ := local_lipschitz_ball hgC1
  have hW (i : ℕ) : Measurable (W i) := hh.comp (hYmeas i)
  have hWi : iIndepFun W P := hindep.comp (fun _ => h) (fun _ => hh)
  have hWd (i : ℕ) : IdentDistrib (W i) (W 0) P P := (hident i).comp hh
  have hMean := ch10c_sampleMean_tendstoInMeasure hW hWi hWd (hL2.integrable one_le_two)
  rw [← hμ] at hMean
  let q := ∫ ω, ‖W 0 ω‖ ^ 2 ∂P
  let B := |q| + 1
  have hB : 1 ≤ B := by dsimp only [B]; linarith [abs_nonneg q]
  let K := 1 + 4 * |c|
  have hK : 0 < K := by positivity
  have hKc : 4 * c ≤ K := by dsimp only [K]; linarith [le_abs_self c]
  let b := η / (16 * (m : ℝ) * K)
  have hb : 0 < b := by positivity
  have hKrel : 8 * (m : ℝ) * b * η = η ^ 2 / (2 * K) := by
    dsimp only [b]
    field_simp [hmR.ne', hK.ne']
    ring
  have hq := empiricalNormSq_tendsto hW hWi hWd hL2
  have hMax := maxNormalized_tendsto hWd hL2
  have hδ3 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 3) := ENNReal.ofReal_pos.mpr (by positivity)
  have hMeanE := ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_norm.mp hMean η hη) _ hδ3
  have hqE := ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_dist.mp hq 1 one_pos) _ hδ3
  have hMaxE := ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_norm.mp hMax b hb) _ hδ3
  have hsInf : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hnlarge : ∀ᶠ n : ℕ in atTop,
      4 * (m : ℝ) ^ 2 * B / Real.sqrt n + 8 * (m : ℝ) * b * η ≤ η ^ 2 / K := by
    have hv : 0 < η ^ 2 / (2 * K) := by positivity
    have ht : Tendsto (fun n : ℕ => 4 * (m : ℝ) ^ 2 * B / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsInf
    filter_upwards [ht.eventually (Iio_mem_nhds hv)] with n hn
    rw [hKrel]
    have hh : η ^ 2 / K = 2 * (η ^ 2 / (2 * K)) := by field_simp [hK.ne']
    rw [hh]
    exact le_of_lt (by linarith [show 4 * (m : ℝ) ^ 2 * B / Real.sqrt n < _ from hn])
  let D := efronEvenMomentBound m 2 B
  refine ⟨L ^ 4 * D + |C| ^ 4 * (2 * m), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hMeanE, hqE, hMaxE, hnlarge, hτpos, hτc]
    with n hn hmE hqE hmaxE hnlarge hτposN hτcN
  let A := {ω | η ≤ ‖ch10c_sampleMean W n ω - μ‖}
  let Q := {ω | 1 ≤ dist (empiricalNormSq W n ω) q}
  let F := {ω | b ≤ ‖maxNormalized W n ω - 0‖}
  calc
    _ ≤ P ((A ∪ Q) ∪ F) := by
      apply measure_mono
      intro ω hω
      by_contra hGood
      simp only [mem_union, mem_ofPred_eq, not_or, not_le, A, Q, F] at hGood
      obtain ⟨⟨hclose, hqNear⟩, hmaxNear⟩ := hGood
      have hqω : empiricalNormSq W n ω ≤ B := by
        rw [Real.dist_eq, abs_lt] at hqNear
        dsimp only [B]
        linarith [hqNear.2, le_abs_self q]
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hmaxω (j : Fin n) : ‖W j ω‖ ≤ b * Real.sqrt n := by
        have hsup := Finset.le_sup (f := fun i => ‖W i ω‖₊) (Finset.mem_range.mpr j.isLt)
        rw [sub_zero, Real.norm_eq_abs, maxNormalized, abs_of_nonneg (by positivity)] at hmaxNear
        refine (show ‖W j ω‖ ≤ ((Finset.sup (Finset.range n) fun i => ‖W i ω‖₊ : ℝ≥0) : ℝ)
          from hsup).trans ?_
        have hsc := mul_lt_mul_of_pos_left hmaxNear hs
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_comm (Real.sqrt (n : ℝ)) b] at hsc
        exact hsc.le
      let M := ch10c_efronKernel Ω n ω
      let E := {ι | η < ‖ch10c_bootMean W n ω ι - ch10c_sampleMean W n ω‖}
      let U := ch10c_bootMeanRoot W n ω
      have hEmeas : MeasurableSet E := MeasurableSet.of_discrete
      have hE : M E ≤ ENNReal.ofReal (2 * (m : ℝ) * Real.exp (-K * Real.sqrt n)) :=
        raw_efron_deviation_le hn hm (fun j : Fin n => W j ω) hb hη hK hqω hmaxω hnlarge
      have hPt (ι : Fin n → Fin n) :
          ‖T n ω ι‖ ^ 4 ≤ L ^ 4 * ‖U ι‖ ^ 4 + E.indicator (fun _ => τ n ^ 4) ι := by
        by_cases hι : ι ∈ E
        · rw [indicator_of_mem hι]
          exact (pow_le_pow_left₀ (norm_nonneg _) (ch10c_norm_trim_le hτposN.le _) _).trans
            (le_add_of_nonneg_left (by positivity))
        · rw [indicator_of_notMem hι, add_zero, ← mul_pow]
          have hstep : ‖ch10c_bootMean W n ω ι - ch10c_sampleMean W n ω‖ ≤ η :=
            le_of_not_gt hι
          have hZ : ‖Z n ω ι‖ ≤ L * ‖U ι‖ := by
            simp only [Z, U, ch10c_bootMeanRoot, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.le]
            calc
              _ ≤ Real.sqrt (n : ℝ) * (L * ‖ch10c_bootMean W n ω ι - ch10c_sampleMean W n ω‖) :=
                mul_le_mul_of_nonneg_left (hgLip _ _ hclose.le hstep) hs.le
              _ = _ := by ring
          have hTZ : ‖T n ω ι‖ ≤ ‖Z n ω ι‖ := by
            by_cases ht : ‖Z n ω ι‖ ≤ τ n <;> simp [T, ch10c_trim, ht]
          exact pow_le_pow_left₀ (norm_nonneg _) (hTZ.trans hZ) _
      have hL4 : Integrable (fun ι => L ^ 4 * ‖U ι‖ ^ 4) M := Integrable.of_finite
      have hI4 : Integrable (E.indicator fun _ => τ n ^ 4) M := Integrable.of_finite
      have hEst : (∫ ι, ‖T n ω ι‖ ^ 4 ∂M) ≤ (∫ ι, L ^ 4 * ‖U ι‖ ^ 4 ∂M) +
          ∫ ι, E.indicator (fun _ => τ n ^ 4) ι ∂M :=
        (integral_mono (μ := M) Integrable.of_finite (hL4.add hI4) hPt).trans_eq (integral_add hL4 hI4)
      rw [integral_const_mul, integral_indicator_const _ hEmeas, smul_eq_mul] at hEst
      have hMoment : (∫ ι, ‖U ι‖ ^ 4 ∂M) ≤ D :=
        efron_vector_moment_le hn (show 0 < (2 : ℕ) by decide) W ω hB hqω
      have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hτposN.le.trans hτcN) (Real.exp_pos _)
      have hτ4 : τ n ^ 4 ≤ |C| ^ 4 * Real.exp (4 * c * Real.sqrt n) := by
        have h := pow_le_pow_left₀ hτposN.le hτcN 4
        rw [mul_pow, ← Real.exp_nat_mul] at h
        simpa only [Nat.cast_ofNat, abs_of_nonneg hC, mul_assoc] using h
      have hE' : M.real E ≤ 2 * (m : ℝ) * Real.exp (-K * Real.sqrt n) := by
        have hx : 0 ≤ 2 * (m : ℝ) * Real.exp (-K * Real.sqrt n) := by positivity
        simpa only [measureReal_def, ENNReal.toReal_ofReal hx] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      have hTail : M.real E * τ n ^ 4 ≤ |C| ^ 4 * (2 * m) := by
        calc
          _ ≤ (2 * (m : ℝ) * Real.exp (-K * Real.sqrt n)) *
              (|C| ^ 4 * Real.exp (4 * c * Real.sqrt n)) :=
            mul_le_mul hE' hτ4 (by positivity) (by positivity)
          _ = |C| ^ 4 * (2 * m) * Real.exp ((4 * c - K) * Real.sqrt n) := by
            rw [show (4 * c - K) * Real.sqrt (n : ℝ) =
              -K * Real.sqrt n + 4 * c * Real.sqrt n by ring, Real.exp_add]
            ring
          _ ≤ _ := by
            have hh : Real.exp ((4 * c - K) * Real.sqrt n) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hKc) hs.le)
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity :
              0 ≤ |C| ^ 4 * (2 * (m : ℝ)))
      exact (not_lt_of_ge (hEst.trans (add_le_add
        (mul_le_mul_of_nonneg_left hMoment (pow_nonneg hL _)) hTail))) hω
    _ ≤ (P A + P Q) + P F := (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) + ENNReal.ofReal (δ / 3) :=
      add_le_add (add_le_add hmE hqE) hmaxE
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- ECON Theorem 10.12. With positive trimming levels and the stated
exponential bound, the ideal trimmed bootstrap covariance is consistent. -/
theorem theorem_10_12 {Ω : Type*} [MeasurableSpace Ω] {𝓨 : Type*} [MeasurableSpace 𝓨]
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
    (hg : Measurable g) (hgC1 : ContDiffAt ℝ 1 g μ)
    {τ : ℕ → ℝ} (hτpos : ∀ n, 0 < τ n) (hτ : Tendsto τ atTop atTop)
    (hτrate : ∃ c C : ℝ, ∀ n : ℕ, τ n ≤ C * Real.exp (c * Real.sqrt n)) (i j : Fin k) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω _ => ch10c_bootCov (ch10c_efronKernel Ω)
        (fun n ω ι => ch10c_trim (τ n)
          (Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
            g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω)))) n ω i j)
      (fun _ => ((ch10c_jacobian g μ).transpose * V * ch10c_jacobian g μ) i j) := by
  obtain ⟨c, C, hC⟩ := hτrate
  exact trimmed_bootstrap_covariance hYmeas hindep hident hh hL2 hμ hV hg hgC1
    (Eventually.of_forall hτpos) hτ ⟨c, C, Eventually.of_forall hC⟩ i j

end Hansen_METRICS.Ch10

