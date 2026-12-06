import Hansen_METRICS.Ch23.ThresholdScoreMaximal
import Hansen_METRICS.Ch23.ThresholdScoreTruncation

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Topology

namespace Hansen_METRICS.Ch23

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

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The marked threshold-bin maximal inequality for a square-integrable
mark, with an explicit vanishing truncation error. -/
theorem threshold_unbounded_score_maximal_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
        (X : ℕ → Ξ → Ω) (_ : ∀ i, Measurable (X i))
        (_ : iIndepFun X μ) (_ : ∀ i, IdentDistrib (X i) (X 0) μ μ)
        (_ : μ.map (X 0) = P) {q w : Ω → ℝ} (_ : Measurable q) (_ : Measurable w)
        (_ : MemLp w 2 P) (γ h : ℝ) {lo hi : ℝ} (_ : lo ≤ hi) (n : ℕ),
      outerExpectation μ (fun ξ =>
        supNormOver (range (fun t : Icc lo hi => (thresholdLocalBin q γ h lo t.val).indicator w))
          (empiricalProcess P n (fun i : Fin n => X i.val ξ))) ≤
      K * eLpNorm ((thresholdLocalBin q γ h lo hi).indicator (fun x => |w x|)) 2 P +
        ENNReal.ofReal (2 * (Real.sqrt n * ((n : ℝ)+1)⁻¹) *
          (∫ x in thresholdLocalBin q γ h lo hi, (w x)^2 ∂P)) := by
  obtain ⟨K, hK, hBound⟩ := threshold_bounded_score_maximal_bound
  refine ⟨K, hK, ?_⟩
  intro Ω Ξ mΩ mΞ P hP μ hμ X hX hind hid hLaw q w hq hw hw₂ γ h lo hi hRange n
  let S := Icc lo hi
  let A (t : S) := thresholdLocalBin q γ h lo t.val
  let B := thresholdLocalBin q γ h lo hi
  let wb (x : Ω) := thresholdTruncate ((n : ℝ)+1) (w x)
  let f (t : S) := (A t).indicator w
  let g (t : S) := (A t).indicator wb
  let H := fun x : Ω => ((n : ℝ)+1)⁻¹ * B.indicator (fun y => (w y)^2) x
  let obs (ξ : Ξ) (i : Fin n) := X i.val ξ
  let Pn (ξ : Ξ) := empiricalProcess P n (obs ξ)
  let D (ξ : Ξ) := Real.sqrt n * (empiricalAvg H n (obs ξ) + ∫ x, H x ∂P)
  have hφ (t : S) : MeasurableSet (A t) := thresholdLocalBin_measurableSet hq _ _ _ _
  have hB : MeasurableSet B := thresholdLocalBin_measurableSet hq _ _ _ _
  have hAB (t : S) : A t ⊆ B := fun _ hx => ⟨hx.1, hx.2.trans_le t.prop.2⟩
  have hwb : Measurable wb := (measurable_thresholdTruncate _).comp hw
  have hwb₂ : MemLp wb 2 P := MemLp.of_bound hwb.aestronglyMeasurable ((n : ℝ)+1)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact thresholdTruncate_abs_le_bound (by positivity) _)
  have hfm (t : S) : Integrable (f t) P := (hw₂.integrable (by norm_num)).indicator (hφ t)
  have hgm (t : S) : Integrable (g t) P := (hwb₂.integrable (by norm_num)).indicator (hφ t)
  have hHi : Integrable H P := (hw₂.integrable_sq.indicator hB).const_mul _
  have hHm : Measurable H := ((hw.pow_const _).indicator hB).const_mul _
  have hH₀ (x : Ω) : 0 ≤ H x := by
    refine mul_nonneg (by positivity) ?_
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hD₀ (ξ : Ξ) : 0 ≤ D ξ := by
    have hA : 0 ≤ empiricalAvg H n (obs ξ) := by
      unfold empiricalAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hH₀ _))
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hA (integral_nonneg hH₀))
  have hClose (t : S) (x : Ω) : |f t x - g t x| ≤ H x := by
    by_cases hx : x ∈ A t
    · simp only [f, g, H, indicator_of_mem hx, indicator_of_mem (hAB t hx)]
      exact thresholdTruncate_error_bound (by positivity) _
    · simp only [f, g, indicator_of_notMem hx, sub_self, abs_zero]
      exact hH₀ x
  have hPoint (ξ : Ξ) :
      supNormOver (range f) (Pn ξ) ≤ supNormOver (range g) (Pn ξ) + ENNReal.ofReal (D ξ) := by
    unfold supNormOver
    refine iSup_le fun v => iSup_le fun hv => ?_
    obtain ⟨t, rfl⟩ := hv
    have hSub : Pn ξ (f t - g t) = Pn ξ (f t) - Pn ξ (g t) :=
      empiricalProcess_sub _ _ _ _ _ (hfm t) (hgm t)
    have hD := threshold_empirical_abs_le P n (obs ξ) ((hfm t).sub (hgm t)) hHi (hClose t)
    change |Pn ξ (f t - g t)| ≤ D ξ at hD
    rw [hSub] at hD
    change ENNReal.ofReal |Pn ξ (f t)| ≤ supNormOver (range g) (Pn ξ) + ENNReal.ofReal (D ξ)
    calc
      _ ≤ ENNReal.ofReal (|Pn ξ (g t)| + D ξ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [show Pn ξ (f t) = Pn ξ (g t) + (Pn ξ (f t) - Pn ξ (g t)) by ring]
        exact (abs_add_le _ _).trans (add_le_add_right hD _)
      _ = ENNReal.ofReal |Pn ξ (g t)| + ENNReal.ofReal (D ξ) :=
        ENNReal.ofReal_add (abs_nonneg _) (hD₀ ξ)
      _ ≤ _ := add_le_add (le_supNormOver (z := Pn ξ) (mem_range_self t)) le_rfl
  have hE : outerExpectation μ (fun ξ => ENNReal.ofReal (D ξ)) =
      ENNReal.ofReal (2 * (Real.sqrt n * ((n : ℝ)+1)⁻¹) * (∫ x in B, (w x)^2 ∂P)) := by
    by_cases hn : n = 0
    · subst n
      have hZero (ξ : Ξ) : D ξ = 0 := by norm_num [D]
      simp [hZero, outerExpectation_eq_lintegral (measurable_const (a := (0 : ℝ≥0∞)))]
    have hLaws (i : ℕ) : HasLaw (X i) P μ := ⟨(hX i).aemeasurable, (hid i).map_eq.trans hLaw⟩
    have hAint : Integrable (fun ξ => empiricalAvg H n (obs ξ)) μ := by
      unfold empiricalAvg
      exact (integrable_finsetSum _ (fun i _ => (hLaws i.val).integrable_comp hHi)).const_mul _
    have hDint : Integrable D μ := (hAint.add (integrable_const _)).const_mul _
    have hDmeas : Measurable D := by
      unfold D empiricalAvg
      exact (((Finset.measurable_sum _ fun i _ => hHm.comp (hX i.val)).const_mul _).add_const _).const_mul _
    rw [outerExpectation_eq_lintegral hDmeas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ hD₀)]
    congr 1
    unfold D
    rw [integral_const_mul, integral_add hAint (integrable_const _),
      threshold_integral_empirical_avg X hLaws hHi n hn, integral_const, probReal_univ, one_smul]
    unfold H
    rw [integral_const_mul, integral_indicator hB]
    ring
  refine (outerExpectation_mono hPoint).trans ((outerExpectation_add_le _ _).trans ?_)
  rw [hE]
  gcongr
  refine (hBound P μ X hX hind hid hLaw hq hwb
    (fun x => thresholdTruncate_abs_le_bound (by positivity) _) γ h hRange n).trans ?_
  gcongr
  apply eLpNorm_mono (((continuous_abs.measurable.comp hwb).indicator hB).aestronglyMeasurable)
  intro x
  change ‖B.indicator (fun y => |wb y|) x‖ ≤ ‖B.indicator (fun y => |w y|) x‖
  by_cases hx : x ∈ B
  · simp only [indicator_of_mem hx, Real.norm_eq_abs, abs_abs]
    exact thresholdTruncate_abs_le _ _
  · simp [hx]

end Hansen_METRICS.Ch23
