import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassUniform

/-!
Removing the threshold-score truncation.

Squared-envelope moments bound the outer expectation of the error
between the original and bounded score processes.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Replace scores above the absolute row cutoff by zero. -/
def thresholdTruncate (K r : ℝ) : ℝ := if |r| ≤ K then r else 0

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Truncation never increases the absolute score. -/
theorem thresholdTruncate_abs_le (K r : ℝ) : |thresholdTruncate K r| ≤ |r| := by
  unfold thresholdTruncate
  split <;> simp

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The truncated absolute score is bounded by the truncation level. -/
theorem thresholdTruncate_abs_le_bound {K : ℝ} (hK : 0 ≤ K) (r : ℝ) :
    |thresholdTruncate K r| ≤ K := by
  unfold thresholdTruncate
  split
  · assumption
  · simpa only [abs_zero] using hK

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The score truncation map is measurable. -/
theorem measurable_thresholdTruncate (K : ℝ) : Measurable (thresholdTruncate K) :=
  measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A quadratic envelope controls the truncation error. -/
theorem thresholdTruncate_error_bound {K : ℝ} (hK : 0 < K) (r : ℝ) :
    |r - thresholdTruncate K r| ≤ K⁻¹ * r^2 := by
  unfold thresholdTruncate
  split
  · simp only [sub_self, abs_zero]
    positivity
  · rename_i hr
    rw [sub_zero, ← div_eq_inv_mul, le_div_iff₀ hK, ← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hr) (abs_nonneg r)

private theorem threshold_empirical_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (X : Fin n → Ω) {f H : Ω → ℝ}
    (hf : Integrable f P) (hH : Integrable H P) (hdom : ∀ x, |f x| ≤ H x) :
    |empiricalProcess P n X f| ≤ Real.sqrt n *
      (empiricalAvg H n X + ∫ x, H x ∂P) := by
  have hA : |empiricalAvg f n X| ≤ empiricalAvg H n X := by
    unfold empiricalAvg
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hdom (X i))
  have hB : |∫ x, f x ∂P| ≤ ∫ x, H x ∂P := by
    have hnorm : |∫ x, f x ∂P| ≤ ∫ x, |f x| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    exact hnorm.trans (integral_mono hf.abs hH hdom)
  rw [empiricalProcess, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hA hB)) (Real.sqrt_nonneg _)

private theorem threshold_integral_empirical_avg {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ξ} {P : Measure Ω}
    (X : ℕ → Ξ → Ω) (hLaw : ∀ i, HasLaw (X i) P μ)
    {H : Ω → ℝ} (hH : Integrable H P) (n : ℕ) (hn : n ≠ 0) :
    (∫ ξ, empiricalAvg H n (fun i : Fin n => X i.val ξ) ∂μ) = ∫ x, H x ∂P := by
  unfold empiricalAvg
  rw [integral_const_mul, integral_finsetSum]
  · have hEq (i : Fin n) : (∫ ξ, H (X i.val ξ) ∂μ) = ∫ x, H x ∂P :=
      (hLaw i.val).integral_comp hH.aestronglyMeasurable
    simp_rw [hEq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0), one_mul]
  · intro i _
    exact (hLaw i.val).integrable_comp hH

private theorem threshold_sqrt_div_succ_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt n * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have hRate := (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.sqrt n * ((n : ℝ) + 1)⁻¹ ≤ (Real.sqrt n)⁻¹
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  apply (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hnR)).2
  rw [Real.mul_self_sqrt hnR.le]
  linarith

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A pair of triangular classes whose difference is bounded by the row's
squared envelope divided by n+1 share the vanishing local-oscillation bound. -/
theorem threshold_local_oscillation_transfer {Ω T Ξ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] [MeasurableSpace Ξ] {P : Measure Ω}
    {μ : Measure Ξ} [IsProbabilityMeasure μ] (X : ℕ → Ξ → Ω)
    (hLaw : ∀ i, HasLaw (X i) P μ) (hX : ∀ i, Measurable (X i))
    (f g : ℕ → T → Ω → ℝ) (hfi : ∀ n t, Integrable (f n t) P)
    (hgi : ∀ n t, Integrable (g n t) P)
    (Φ : ℕ → Ω → ℝ) (hΦ : ∀ n, Measurable (Φ n))
    (hSq : ∀ n, Integrable (fun x => (Φ n x)^2) P)
    {C : ℝ} (hC : ∀ n, (∫ x, (Φ n x)^2 ∂P) ≤ C)
    (hClose : ∀ n t x, |f n t x - g n t x| ≤ ((n : ℝ) + 1)⁻¹ * (Φ n x)^2)
    (δ : ℕ → ℝ)
    (hOsc : Tendsto (fun n => outerExpectation μ (fun ξ =>
      supNormOver (changingLocalDifferenceClass g n (δ n))
        (empiricalProcess P n (fun i : Fin n => X i.val ξ)))) atTop (𝓝 0)) :
    Tendsto (fun n => outerExpectation μ (fun ξ =>
      supNormOver (changingLocalDifferenceClass f n (δ n))
        (empiricalProcess P n (fun i : Fin n => X i.val ξ)))) atTop (𝓝 0) := by
  let H (n : ℕ) (x : Ω) := ((n : ℝ) + 1)⁻¹ * (Φ n x)^2
  let obs (n : ℕ) (ξ : Ξ) (i : Fin n) := X i.val ξ
  let D (n : ℕ) (ξ : Ξ) := 2 * (Real.sqrt n *
    (empiricalAvg (H n) n (obs n ξ) + ∫ x, H n x ∂P))
  let G (n : ℕ) (ξ : Ξ) := supNormOver (changingLocalDifferenceClass g n (δ n))
    (empiricalProcess P n (obs n ξ))
  let F (n : ℕ) (ξ : Ξ) := supNormOver (changingLocalDifferenceClass f n (δ n))
    (empiricalProcess P n (obs n ξ))
  have hH₀ n x : 0 ≤ H n x := by dsimp only [H]; positivity
  have hHi n : Integrable (H n) P := (hSq n).const_mul _
  have hHm n : Measurable (H n) := ((hΦ n).pow_const _).const_mul _
  have hD₀ n ξ : 0 ≤ D n ξ := by
    have hAvg : 0 ≤ empiricalAvg (H n) n (obs n ξ) := by
      unfold empiricalAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hH₀ _ _))
    dsimp only [D]
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg hAvg (integral_nonneg (hH₀ n))))
  have hPoint (n : ℕ) (ξ : Ξ) : F n ξ ≤ G n ξ + ENNReal.ofReal (D n ξ) := by
    unfold F supNormOver
    refine iSup_le fun v => iSup_le fun hv => ?_
    obtain ⟨s, t, hst, rfl⟩ := hv
    let p := empiricalProcess P n (obs n ξ)
    have hmem : (fun x => g n s x - g n t x) ∈ changingLocalDifferenceClass g n (δ n) :=
      ⟨s, t, hst, rfl⟩
    have hEq : p (fun x => f n s x - f n t x) =
        p (fun x => g n s x - g n t x) +
          (p (fun x => f n s x - g n s x) - p (fun x => f n t x - g n t x)) := by
      dsimp only [p]
      rw [empiricalProcess_sub _ _ _ _ _ (hfi n s) (hfi n t),
        empiricalProcess_sub _ _ _ _ _ (hgi n s) (hgi n t),
        empiricalProcess_sub _ _ _ _ _ (hfi n s) (hgi n s),
        empiricalProcess_sub _ _ _ _ _ (hfi n t) (hgi n t)]
      ring
    change ENNReal.ofReal |p (fun x => f n s x - f n t x)| ≤ _
    rw [hEq]
    have hb (u : T) : |p (fun x => f n u x - g n u x)| ≤
        Real.sqrt n * (empiricalAvg (H n) n (obs n ξ) + ∫ x, H n x ∂P) :=
      threshold_empirical_abs_le P n (obs n ξ) ((hfi n u).sub (hgi n u)) (hHi n) (hClose n u)
    have hB : |p (fun x => f n s x - g n s x) - p (fun x => f n t x - g n t x)| ≤ D n ξ := by
      calc
        _ ≤ |p (fun x => f n s x - g n s x)| + |p (fun x => f n t x - g n t x)| := abs_sub _ _
        _ ≤ _ := by dsimp only [D]; linarith [hb s, hb t]
    calc
      _ ≤ ENNReal.ofReal (|p (fun x => g n s x - g n t x)| + D n ξ) :=
        ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add le_rfl hB))
      _ = ENNReal.ofReal |p (fun x => g n s x - g n t x)| + ENNReal.ofReal (D n ξ) :=
        ENNReal.ofReal_add (abs_nonneg _) (hD₀ n ξ)
      _ ≤ _ := add_le_add (le_supNormOver (z := p) hmem) le_rfl
  have hE : Tendsto (fun n => outerExpectation μ (fun ξ => ENNReal.ofReal (D n ξ)))
      atTop (𝓝 0) := by
    have hUpperReal : Tendsto (fun n : ℕ => (4*C) * (Real.sqrt n * ((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using threshold_sqrt_div_succ_tendsto.const_mul (4*C)
    have hUpper : Tendsto (ENNReal.ofReal ∘
        (fun n : ℕ => (4*C) * (Real.sqrt n * ((n : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hUpperReal)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hMeas : Measurable (D n) := by
      unfold D empiricalAvg
      exact ((((Finset.measurable_sum _ fun i _ => (hHm n).comp (hX i.val)).const_mul _).add_const
        _).const_mul _).const_mul _
    have hAint : Integrable (fun ξ => empiricalAvg (H n) n (obs n ξ)) μ := by
      unfold empiricalAvg
      exact (integrable_finsetSum _ (fun i _ => (hLaw i.val).integrable_comp (hHi n))).const_mul _
    have hDint : Integrable (D n) μ := ((hAint.add (integrable_const _)).const_mul _).const_mul _
    rw [outerExpectation_eq_lintegral hMeas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hDint (Eventually.of_forall (hD₀ n))]
    apply ENNReal.ofReal_le_ofReal
    have hMean : (∫ ξ, empiricalAvg (H n) n (obs n ξ) ∂μ) = ∫ x, H n x ∂P :=
      threshold_integral_empirical_avg X hLaw (hHi n) n hn.ne'
    change (∫ ξ, 2 * (Real.sqrt n *
      (empiricalAvg (H n) n (obs n ξ) + ∫ x, H n x ∂P)) ∂μ) ≤ _
    rw [integral_const_mul, integral_const_mul, integral_add hAint (integrable_const _), hMean,
      integral_const, probReal_univ, one_smul]
    have hHmean : (∫ x, H n x ∂P) ≤ ((n : ℝ) + 1)⁻¹ * C := by
      unfold H
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC n) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hHmean (Real.sqrt_nonneg (n : ℝ))]
  have hSum : Tendsto (fun n => outerExpectation μ (G n) +
      outerExpectation μ (fun ξ => ENNReal.ofReal (D n ξ))) atTop (𝓝 0) := by
    simpa only [zero_add] using hOsc.add hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  exact (outerExpectation_mono (hPoint n)).trans (outerExpectation_add_le _ _)

end Hansen_METRICS.Ch23
