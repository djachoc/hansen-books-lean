import Hansen_METRICS.Ch16.ADFLagCross

/-! # ECON Theorem 16.14: lag sample moments of any stable solution

The lag sample moments of a solution of the stable differenced autoregression have the same
limits and bounds as those of the stationary causal solution, because the two solutions differ
by a geometrically decaying homogeneous part. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set StatLean.TimeSeries Hansen_METRICS.Ch14
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

variable {Ω : Type*}

private theorem adf_geom_partial_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r^i ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)

private theorem adf_prod_perturb (x xc y yc d₁ d₂ : ℝ) (h₁ : |x - xc| ≤ d₁) (h₂ : |y - yc| ≤ d₂) :
    |x * y - xc * yc| ≤ d₁ * |yc| + |xc| * d₂ + d₁ * d₂ := by
  have e : x * y - xc * yc = (x - xc) * yc + xc * (y - yc) + (x - xc) * (y - yc) := by ring
  rw [e]
  have hd₁ : 0 ≤ d₁ := (abs_nonneg _).trans h₁
  calc _ ≤ |(x - xc) * yc| + |xc * (y - yc)| + |(x - xc) * (y - yc)| := abs_add_three _ _ _
    _ = |x - xc| * |yc| + |xc| * |y - yc| + |x - xc| * |y - yc| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ d₁ * |yc| + |xc| * d₂ + d₁ * d₂ := by
        gcongr

private theorem adf_level_split {n : ℕ} (f g h : Fin n → ℝ) (c w : ℝ) :
    (w * w) * ∑ i, f i * (g i + c) =
      (w * w) * ∑ i, h i * g i + ((w * w) * ∑ i, (f i - h i) * g i +
        c * ((w * ∑ i, f i) * w)) := by
  have e1 : ∑ i, f i * (g i + c) = ∑ i, f i * g i + c * ∑ i, f i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (f i - h i) * g i = ∑ i, f i * g i - ∑ i, h i * g i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  ring

/-- ECON Theorem 16.14. A fixed random factor times a statistic converging to zero. -/
theorem adf_tendstoInMeasure_fixed_mul [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K : Ω → ℝ} (hK : Measurable K) {Z : ℕ → Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => K ω * Z n ω) atTop (fun _ => 0) :=
  adf_tendstoInMeasure_zero_mul (adf_boundedInProb_fixed hK) hZ

/-- ECON Theorem 16.14. The lag sample moments of any solution of the stable differenced
autoregression: the lag Gram converges to a nonsingular matrix, the lag score converges to
zero, and the cross moments with the corrected level, the intercept and the trend are
bounded in probability. Only second moments of the innovations are used. -/
theorem adf_lag_statistics [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e) :
    ∃ Q : Matrix (Fin q) (Fin q) ℝ, Q.det ≠ 0 ∧
      (∀ j k, TendstoInMeasure P (fun n ω => adfLagGram q n (fun t => Y t ω) j k)
        atTop (fun _ => Q j k)) ∧
      (∀ j, TendstoInMeasure P
        (fun n ω => adfLagScore q n (fun t => Y t ω) (fun t => e t ω) j) atTop (fun _ => 0)) ∧
      (∀ j, ADFBoundedInProb P (fun n ω => adfLagLevel q n (fun t => Y t ω)
        (fun t => (1 - ∑ l, β l) * Y t ω + adfLevelCorrection β Y t ω) j)) ∧
      (∀ j, ADFBoundedInProb P (fun n ω => adfLagSum q n (fun t => Y t ω) j)) ∧
      (∀ j, ADFBoundedInProb P (fun n ω => adfLagTrend q n (fun t => Y t ω) j)) := by
  let Yc := adfCausalLevel β e
  obtain ⟨hYcm, hDc, hCc, r, hr0, hr1, K, hKm, hK0, hgeo⟩ := adf_causal_solution hM hY hD
  obtain ⟨hQ, hGram, hScore⟩ := adf_causal_lag_gram_score hM hVar hYcm hDc hCc
  have hCross := adf_causal_lag_cross_bounded hM hYcm hDc hCc
  obtain ⟨hEm, hErg, he₂⟩ := adf_scalar_innovations hM
  have hRoot : NoRootClosedDisc β := by
    intro z hz
    simpa [arPoly] using hD.1 z hz
  let Dc := adfCausalDifference β e
  have hDcm (t : ℤ) : Measurable (Dc t) :=
    Measurable.tsum fun j => measurable_const.mul (hEm _)
  have hDcStat : StrictlyStationary P Dc :=
    (theorem_14_6 hEm hErg ((he₂ 0).integrable (by norm_num))
      (summable_abs_armaPsi (0 : Fin 0 → ℝ) hRoot)).2.1
  have hCov := (adf_causal_difference_properties hM hYcm hDc hCc hVar).1
  have hDc₂ (t : ℤ) : MemLp (Dc t) 2 P := by
    have h := hCov.memLp t
    refine h.ae_eq (Eventually.of_forall fun ω => ?_)
    exact adfCausalLevel_sub β e t ω
  have hDcabs (t : ℤ) : ∫ ω, |Dc t ω| ∂P = ∫ ω, |Dc 0 ω| ∂P :=
    ((strictlyStationary_identDistrib hDcm hDcStat t).comp measurable_id.abs).integral_eq
  have hDcsq (t : ℤ) : ∫ ω, (Dc t ω)^2 ∂P = ∫ ω, (Dc 0 ω)^2 ∂P :=
    ((strictlyStationary_identDistrib hDcm hDcStat t).comp
      (measurable_id.pow_const (2 : ℕ))).integral_eq
  have heabs (t : ℤ) : ∫ ω, |e t ω| ∂P = ∫ ω, |e 0 ω| ∂P :=
    ((strictlyStationary_identDistrib hEm hErg.toMeasurePreserving t).comp
      measurable_id.abs).integral_eq
  -- index form of lag entries
  have hm (n : ℕ) (i : Fin n) (j : Fin q) :
      (i.val : ℤ) + q + 1 - ((j.val + 1 : ℕ) : ℤ) = ((i.val + q - j.val : ℕ) : ℤ) := by
    have := j.isLt
    omega
  have hXc (n : ℕ) (ω : Ω) (i : Fin n) (j : Fin q) :
      adfLagMatrix q n (fun t => Yc t ω) i j = Dc ((i.val + q - j.val : ℕ) : ℤ) ω := by
    simp only [adfLagMatrix, hm]
    exact adfCausalLevel_sub β e _ ω
  have hδ : ∀ᵐ ω ∂P, ∀ (n : ℕ) (i : Fin n) (j : Fin q),
      |adfLagMatrix q n (fun t => Y t ω) i j - adfLagMatrix q n (fun t => Yc t ω) i j| ≤
        K ω * r ^ i.val := by
    filter_upwards [hgeo] with ω hω n i j
    simp only [adfLagMatrix, hm]
    have hle : r ^ (i.val + q - j.val) ≤ r ^ i.val :=
      pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    exact (hω (i.val + q - j.val)).trans (mul_le_mul_of_nonneg_left hle (hK0 ω))
  -- geometric averages of lag entries and innovations
  have hGk (k : Fin q) : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, r^i * |Dc ((i + q - k.val : ℕ) : ℤ) ω|) atTop (fun _ => 0) :=
    adf_geometric_average_tendsto_zero (Z := fun i => Dc ((i + q - k.val : ℕ) : ℤ))
      (fun i => (hDc₂ _).integrable (by norm_num)) (L := ∫ ω, |Dc 0 ω| ∂P)
      (integral_nonneg fun _ => abs_nonneg _) hr0.le hr1 (fun i => by
        rw [hDcabs]
        have h0 : 0 ≤ ∫ ω, |Dc 0 ω| ∂P := integral_nonneg fun _ => abs_nonneg _
        nlinarith [(Nat.cast_nonneg (α := ℝ) i)])
  have hG1 : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, r^i * |(fun (_ : ℕ) (_ : Ω) => (1 : ℝ)) i ω|) atTop (fun _ => 0) :=
    adf_geometric_average_tendsto_zero (fun i => integrable_const 1) (L := 1) zero_le_one
      hr0.le hr1 (fun i => by simp)
  have hGe : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, r^i * |e ((i : ℤ) + q + 1) ω|) atTop (fun _ => 0) :=
    adf_geometric_average_tendsto_zero (Z := fun i => e ((i : ℤ) + q + 1))
      (fun i => (he₂ _).integrable (by norm_num)) (L := ∫ ω, |e 0 ω| ∂P)
      (integral_nonneg fun _ => abs_nonneg _) hr0.le hr1 (fun i => by
        rw [heabs]
        have h0 : 0 ≤ ∫ ω, |e 0 ω| ∂P := integral_nonneg fun _ => abs_nonneg _
        nlinarith [(Nat.cast_nonneg (α := ℝ) i)])
  have hinvsq (n : ℕ) : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hsqrt0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact h
  -- sums of transient lag entries
  have hδsum : ∀ᵐ ω ∂P, ∀ (n : ℕ) (j : Fin q),
      ∑ i : Fin n, |adfLagMatrix q n (fun t => Y t ω) i j -
        adfLagMatrix q n (fun t => Yc t ω) i j| ≤ K ω * (1 - r)⁻¹ := by
    filter_upwards [hδ] with ω hω n j
    calc ∑ i : Fin n, |adfLagMatrix q n (fun t => Y t ω) i j -
          adfLagMatrix q n (fun t => Yc t ω) i j| ≤ ∑ i : Fin n, K ω * r ^ i.val :=
          Finset.sum_le_sum fun i _ => hω n i j
      _ = K ω * ∑ i ∈ Finset.range n, r ^ i := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r ^ i)]
      _ ≤ K ω * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (adf_geom_partial_le hr0.le hr1 n) (hK0 ω)
  have hsmall : TendstoInMeasure P (fun (n : ℕ) ω => K ω * (1 - r)⁻¹ * (Real.sqrt n)⁻¹)
      atTop (fun _ => 0) :=
    adf_tendstoInMeasure_fixed_mul (hKm.mul_const _) (adf_tendstoInMeasure_seq_zero hsqrt0)
  have hsmall0 (ω : Ω) (n : ℕ) : 0 ≤ K ω * (1 - r)⁻¹ * (Real.sqrt n)⁻¹ := by
    have := hK0 ω
    have : 0 < 1 - r := by linarith
    positivity
  have hSumDiff (j : Fin q) : TendstoInMeasure P (fun (n : ℕ) ω =>
      adfLagSum q n (fun t => Y t ω) j - adfLagSum q n (fun t => Yc t ω) j)
      atTop (fun _ => 0) := by
    refine adf_tendstoInMeasure_zero_of_abs_le hsmall (Eventually.of_forall fun n => ?_)
    filter_upwards [hδsum] with ω hω
    rw [abs_of_nonneg (hsmall0 ω n)]
    simp only [adfLagSum]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (hinvsq n),
      mul_comm (K ω * (1 - r)⁻¹)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (hω n j)) (hinvsq n)
  have hSumB (j : Fin q) : ADFBoundedInProb P
      (fun n ω => adfLagSum q n (fun t => Y t ω) j) := by
    refine ((hCross j).1.add (adf_boundedInProb_of_zero (hSumDiff j))).mono
      (Eventually.of_forall fun n => Eventually.of_forall fun ω => le_of_eq ?_)
    congr 1
    ring
  refine ⟨fun j k => ∫ ω, differenceLags q Yc 0 ω j * differenceLags q Yc 0 ω k ∂P, hQ,
    fun j k => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · -- the lag Gram
    have hW := adf_tendstoInMeasure_zero_add (adf_tendstoInMeasure_zero_add
      (adf_tendstoInMeasure_fixed_mul hKm (hGk k)) (adf_tendstoInMeasure_fixed_mul hKm (hGk j)))
      (adf_tendstoInMeasure_fixed_mul (hKm.pow_const 2) hG1)
    have hdiff := adf_tendstoInMeasure_zero_of_abs_le (Z := fun (n : ℕ) ω =>
      adfLagGram q n (fun t => Y t ω) j k - adfLagGram q n (fun t => Yc t ω) j k) hW (by
        refine Eventually.of_forall fun n => ?_
        filter_upwards [hδ] with ω hω
        have hrhs : 0 ≤ K ω * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            r^i * |Dc ((i + q - k.val : ℕ) : ℤ) ω|) +
          K ω * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r^i * |Dc ((i + q - j.val : ℕ) : ℤ) ω|) +
          K ω ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            r^i * |(fun (_ : ℕ) (_ : Ω) => (1 : ℝ)) i ω|) := by
          have := hK0 ω
          positivity
        rw [abs_of_nonneg hrhs]
        simp only [adfLagGram]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
        have hterm (i : Fin n) : |adfLagMatrix q n (fun t => Y t ω) i j *
            adfLagMatrix q n (fun t => Y t ω) i k - adfLagMatrix q n (fun t => Yc t ω) i j *
            adfLagMatrix q n (fun t => Yc t ω) i k| ≤
            K ω * (r ^ i.val * |Dc ((i.val + q - k.val : ℕ) : ℤ) ω|) +
            K ω * (r ^ i.val * |Dc ((i.val + q - j.val : ℕ) : ℤ) ω|) +
            K ω ^ 2 * (r ^ i.val * |(1 : ℝ)|) := by
          have h := adf_prod_perturb _ _ _ _ _ _ (hω n i j) (hω n i k)
          rw [hXc, hXc] at h
          rw [hXc, hXc]
          refine h.trans ?_
          have hr2 : r ^ i.val * r ^ i.val ≤ r ^ i.val :=
            mul_le_of_le_one_left (pow_nonneg hr0.le _) (pow_le_one₀ hr0.le hr1.le)
          have := hK0 ω
          rw [abs_one, mul_one]
          nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg (K ω))]
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, _| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              (K ω * (r ^ i.val * |Dc ((i.val + q - k.val : ℕ) : ℤ) ω|) +
              K ω * (r ^ i.val * |Dc ((i.val + q - j.val : ℕ) : ℤ) ω|) +
              K ω ^ 2 * (r ^ i.val * |(1 : ℝ)|)) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ => hterm i)) (inv_nonneg.2 (Nat.cast_nonneg _))
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [Fin.sum_univ_eq_sum_range (fun i => r ^ i * |Dc ((i + q - k.val : ℕ) : ℤ) ω|),
                Fin.sum_univ_eq_sum_range (fun i => r ^ i * |Dc ((i + q - j.val : ℕ) : ℤ) ω|),
                Fin.sum_univ_eq_sum_range (fun i => r ^ i * |(1 : ℝ)|)]
              ring)
    refine (adf_tendstoInMeasure_add_zero_right (hGram j k) hdiff).congr
      (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    ring
  · -- the lag score
    have hdiff : TendstoInMeasure P (fun (n : ℕ) ω =>
        adfLagScore q n (fun t => Y t ω) (fun t => e t ω) j -
        adfLagScore q n (fun t => Yc t ω) (fun t => e t ω) j) atTop (fun _ => 0) := by
      refine adf_tendstoInMeasure_zero_of_abs_le (adf_tendstoInMeasure_fixed_mul hKm hGe)
        (Eventually.of_forall fun n => ?_)
      filter_upwards [hδ] with ω hω
      have hrhs : 0 ≤ K ω * ((n : ℝ)⁻¹ *
          ∑ i ∈ Finset.range n, r^i * |e ((i : ℤ) + q + 1) ω|) := by
        have := hK0 ω
        positivity
      rw [abs_of_nonneg hrhs]
      simp only [adfLagScore]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      rw [Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun i => K ω * (r^i * |e ((i : ℤ) + q + 1) ω|))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← sub_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hω n i j) (abs_nonneg _)
    refine (adf_tendstoInMeasure_zero_add (hScore j) hdiff).congr
      (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    ring
  · -- the corrected level cross moment
    have ha : 0 < 1 - ∑ l, β l := adf_long_run_denominator_pos hD
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 1 - ∑ l, β l := ⟨_, rfl⟩
    rw [← ha_def] at ha ⊢
    have hTc := (adf_levelCorrection_moments hM hYcm hDc hCc).1
    have hTYm (t : ℤ) : Measurable (adfLevelCorrection β Y t) :=
      Finset.measurable_sum _ fun l _ =>
        (Finset.measurable_sum _ fun i _ => (hY _).sub (hY _)).const_mul _
    let Jc : ℤ → Ω → ℝ := fun t ω => a * Yc t ω + adfLevelCorrection β Yc t ω
    let C : Ω → ℝ := fun ω => (a * Y 0 ω + adfLevelCorrection β Y 0 ω) - Jc 0 ω
    have hCm : Measurable C :=
      (((hY 0).const_mul a).add (hTYm 0)).sub (((hYcm 0).const_mul a).add (hTc 0).1)
    have hconst : ∀ᵐ ω ∂P, ∀ t : ℤ,
        a * Y t ω + adfLevelCorrection β Y t ω = Jc t ω + C ω := by
      filter_upwards [adf_correctedLevel_difference_const hD hDc] with ω hω t
      have := hω t
      rw [← ha_def] at this
      simp only [Jc, C]
      linarith
    -- first moments of the causal corrected level
    have hYcabs (m : ℕ) : Integrable (Yc (m : ℤ)) P ∧
        ∫ ω, |Yc (m : ℤ) ω| ∂P ≤ m * ∫ ω, |Dc 0 ω| ∂P := by
      have heq : Yc (m : ℤ) = fun ω => ∑ k ∈ Finset.range m, Dc ((k : ℤ) + 1) ω := by
        funext ω
        have h1 : ((m : ℤ)).toNat = m := by omega
        have h2 : (-(m : ℤ)).toNat = 0 := by omega
        simp only [Yc, adfCausalLevel, adfCumLevel, h1, h2, Finset.range_zero,
          Finset.sum_empty, sub_zero]
        rfl
      have hI (k : ℕ) : Integrable (Dc ((k : ℤ) + 1)) P := (hDc₂ _).integrable (by norm_num)
      rw [heq]
      refine ⟨integrable_finsetSum _ fun k _ => hI k, ?_⟩
      calc ∫ ω, |∑ k ∈ Finset.range m, Dc ((k : ℤ) + 1) ω| ∂P ≤
            ∫ ω, ∑ k ∈ Finset.range m, |Dc ((k : ℤ) + 1) ω| ∂P :=
            integral_mono (integrable_finsetSum _ fun k _ => hI k).abs
              (integrable_finsetSum _ fun k _ => (hI k).abs)
              (fun ω => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ k ∈ Finset.range m, ∫ ω, |Dc ((k : ℤ) + 1) ω| ∂P :=
            integral_finsetSum _ fun k _ => (hI k).abs
        _ = m * ∫ ω, |Dc 0 ω| ∂P := by
            rw [Finset.sum_congr rfl fun k _ => hDcabs _, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
    have hTcabs (t : ℤ) : ∫ ω, |adfLevelCorrection β Yc t ω| ∂P =
        ∫ ω, |adfLevelCorrection β Yc 0 ω| ∂P :=
      ((hTc t).2.2.comp measurable_id.abs).integral_eq
    have hJcI (i : ℕ) : Integrable (Jc ((i : ℤ) + q)) P := by
      have hidx : (i : ℤ) + q = ((i + q : ℕ) : ℤ) := by push_cast; ring
      rw [hidx]
      exact ((hYcabs _).1.const_mul a).add ((hTc _).2.1.integrable (by norm_num))
    set L₀ := ∫ ω, |Dc 0 ω| ∂P with hL₀
    set L₁ := ∫ ω, |adfLevelCorrection β Yc 0 ω| ∂P with hL₁
    have hL₀0 : 0 ≤ L₀ := integral_nonneg fun _ => abs_nonneg _
    have hL₁0 : 0 ≤ L₁ := integral_nonneg fun _ => abs_nonneg _
    have hJcL (i : ℕ) : ∫ ω, |Jc ((i : ℤ) + q) ω| ∂P ≤
        (a * (q + 1) * L₀ + L₁) * ((i : ℝ) + 1) := by
      have hidx : (i : ℤ) + q = ((i + q : ℕ) : ℤ) := by push_cast; ring
      rw [hidx]
      have hY1 := hYcabs (i + q)
      have hT1 : Integrable (adfLevelCorrection β Yc ((i + q : ℕ) : ℤ)) P :=
        (hTc _).2.1.integrable (by norm_num)
      calc ∫ ω, |Jc ((i + q : ℕ) : ℤ) ω| ∂P ≤
            ∫ ω, (a * |Yc ((i + q : ℕ) : ℤ) ω| +
              |adfLevelCorrection β Yc ((i + q : ℕ) : ℤ) ω|) ∂P := by
            refine integral_mono ((hY1.1.const_mul a).add hT1).abs
              ((hY1.1.abs.const_mul a).add hT1.abs) fun ω => ?_
            simp only [Jc]
            calc |a * Yc _ ω + adfLevelCorrection β Yc _ ω| ≤
                  |a * Yc _ ω| + |adfLevelCorrection β Yc _ ω| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_of_pos ha]
        _ = a * ∫ ω, |Yc ((i + q : ℕ) : ℤ) ω| ∂P + L₁ := by
            rw [integral_add (hY1.1.abs.const_mul a) hT1.abs, integral_const_mul, hTcabs]
        _ ≤ a * (((i + q : ℕ) : ℝ) * L₀) + L₁ := by
            gcongr
            exact hY1.2
        _ ≤ (a * (q + 1) * L₀ + L₁) * ((i : ℝ) + 1) := by
            push_cast
            have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
            have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
            have h1 : ((i : ℝ) + q) * L₀ ≤ ((q : ℝ) + 1) * L₀ * ((i : ℝ) + 1) := by
              nlinarith [mul_nonneg hi hq, mul_nonneg (mul_nonneg hi hq) hL₀0,
                mul_nonneg hi hL₀0, mul_nonneg hq hL₀0]
            nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_nonneg hi hL₁0]
    have hGJ := adf_geometric_average_tendsto_zero (Z := fun i => Jc ((i : ℤ) + q)) hJcI
      (L := a * (q + 1) * L₀ + L₁) (by positivity) hr0.le hr1 hJcL
    have hR1 : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n,
        (adfLagMatrix q n (fun t => Y t ω) i j - adfLagMatrix q n (fun t => Yc t ω) i j) *
          Jc ((i.val : ℤ) + q) ω) atTop (fun _ => 0) := by
      refine adf_tendstoInMeasure_zero_of_abs_le (adf_tendstoInMeasure_fixed_mul hKm hGJ)
        (Eventually.of_forall fun n => ?_)
      filter_upwards [hδ] with ω hω
      have hrhs : 0 ≤ K ω * ((n : ℝ)⁻¹ *
          ∑ i ∈ Finset.range n, r^i * |Jc ((i : ℤ) + q) ω|) := by
        have := hK0 ω
        positivity
      rw [abs_of_nonneg hrhs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
        mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      rw [Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun i => K ω * (r^i * |Jc ((i : ℤ) + q) ω|))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hω n i j) (abs_nonneg _)
    have hR2 : TendstoInMeasure P (fun (n : ℕ) ω => C ω *
        (adfLagSum q n (fun t => Y t ω) j * (Real.sqrt n)⁻¹)) atTop (fun _ => 0) :=
      adf_tendstoInMeasure_fixed_mul hCm
        (adf_tendstoInMeasure_zero_mul (hSumB j) (adf_tendstoInMeasure_seq_zero hsqrt0))
    have hLc := (hCross j).2.2
    rw [← ha_def] at hLc
    refine (hLc.add (adf_boundedInProb_of_zero (adf_tendstoInMeasure_zero_add hR1 hR2))).mono
      (Eventually.of_forall fun n => ?_)
    filter_upwards [hconst] with ω hω
    apply le_of_eq
    congr 1
    have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [adfLagLevel, adfLagSum, hω]
    rw [← hsq]
    exact adf_level_split _ _ _ _ _
  · exact hSumB j
  · -- the trend cross moment
    have hdiff : TendstoInMeasure P (fun (n : ℕ) ω =>
        adfLagTrend q n (fun t => Y t ω) j - adfLagTrend q n (fun t => Yc t ω) j)
        atTop (fun _ => 0) := by
      refine adf_tendstoInMeasure_zero_of_abs_le hsmall (Eventually.of_forall fun n => ?_)
      filter_upwards [hδsum] with ω hω
      rw [abs_of_nonneg (hsmall0 ω n)]
      simp only [adfLagTrend]
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (hinvsq n),
        mul_comm (K ω * (1 - r)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (hinvsq n)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      have hterm : |∑ i : Fin n, (((i.val : ℝ) + 1) * adfLagMatrix q n (fun t => Y t ω) i j -
          ((i.val : ℝ) + 1) * adfLagMatrix q n (fun t => Yc t ω) i j)| ≤
          (n : ℝ) * ∑ i : Fin n, |adfLagMatrix q n (fun t => Y t ω) i j -
            adfLagMatrix q n (fun t => Yc t ω) i j| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      have hnn : (n : ℝ)⁻¹ * n ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · rw [inv_mul_cancel₀ (by exact_mod_cast h.ne')]
      refine (mul_le_mul_of_nonneg_left hterm (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
      rw [← mul_assoc]
      have hK1 : 0 ≤ K ω * (1 - r)⁻¹ := by
        have := hK0 ω
        have : 0 < 1 - r := by linarith
        positivity
      calc (n : ℝ)⁻¹ * n * ∑ i : Fin n, |adfLagMatrix q n (fun t => Y t ω) i j -
            adfLagMatrix q n (fun t => Yc t ω) i j| ≤ 1 * (K ω * (1 - r)⁻¹) :=
            mul_le_mul hnn (hω n j) (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = K ω * (1 - r)⁻¹ := one_mul _
    refine ((hCross j).2.1.add (adf_boundedInProb_of_zero hdiff)).mono
      (Eventually.of_forall fun n => Eventually.of_forall fun ω => le_of_eq ?_)
    congr 1
    ring

end Hansen_METRICS.Ch16
