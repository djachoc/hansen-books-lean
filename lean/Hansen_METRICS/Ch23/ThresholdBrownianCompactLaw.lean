import Hansen_METRICS.Ch23.ThresholdBrownianPassage
import StatLean.AsymptoticStatistics.ForMathlib.Contiguity
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

private def thresholdBrownianPayoff {Ω : Type*} (W₁ W₂ : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (max (2*W₁ t ω - (t : ℝ)) (2*W₂ t ω - (t : ℝ)))

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The nonnegative drifted maximum of two Brownian paths on a compact
time interval. The countable grid agrees with the full interval on
continuous paths. -/
def thresholdBrownianCompactMax {Ω : Type*} (W₁ W₂ : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  (⨆ j : ℕ, thresholdBrownianPayoff W₁ W₂ ω (min T (denseSeq ℝ≥0 j))).toReal

private theorem threshold_dense_iSup_le_iff {f : ℝ≥0 → ℝ≥0∞}
    (hf : Continuous f) {b : ℝ≥0∞} :
    (⨆ j : ℕ, f (denseSeq ℝ≥0 j)) ≤ b ↔ ∀ t, f t ≤ b := by
  constructor
  · intro h t
    let A := {u : ℝ≥0 | f u ≤ b}
    have hA : IsClosed A := isClosed_le hf continuous_const
    have hRange : range (denseSeq ℝ≥0) ⊆ A := by
      rintro u ⟨j,hj⟩
      subst u
      exact (le_iSup (fun j => f (denseSeq ℝ≥0 j)) j).trans h
    have hSub : closure (range (denseSeq ℝ≥0)) ⊆ A := hA.closure_subset_iff.2 hRange
    rw [(denseRange_denseSeq ℝ≥0).closure_range] at hSub
    exact hSub (mem_univ t)
  · intro h
    exact iSup_le (fun j => h _)

private theorem threshold_clipped_dense_iSup_le_iff {f : ℝ≥0 → ℝ≥0∞}
    (hf : Continuous f) (T : ℝ≥0) {b : ℝ≥0∞} :
    (⨆ j : ℕ, f (min T (denseSeq ℝ≥0 j))) ≤ b ↔ ∀ t ≤ T, f t ≤ b := by
  have hc : Continuous (fun t : ℝ≥0 => f (min T t)) := hf.comp (continuous_const.min continuous_id)
  rw [threshold_dense_iSup_le_iff hc]
  refine ⟨fun h t ht => ?_, fun h t => h _ (min_le_left _ _)⟩
  simpa only [min_eq_right ht] using h t

private theorem threshold_brownian_payoff_continuous {Ω : Type*}
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h₁ : Continuous (W₁ · ω)) (h₂ : Continuous (W₂ · ω)) :
    Continuous (thresholdBrownianPayoff W₁ W₂ ω) :=
  ENNReal.continuous_ofReal.comp (((continuous_const.mul h₁).sub NNReal.continuous_coe).max
    ((continuous_const.mul h₂).sub NNReal.continuous_coe))

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The compact two-sided Brownian maxima tend to the full maximum law
as their deterministic time horizons grow. -/
theorem threshold_brownian_compact_max_weakLimit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianReal W₁ P) (h₂ : IsBrownianReal W₂ P)
    (hind : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P)
    (T : ℕ → ℝ≥0) (hT : Monotone T) (hTop : Tendsto T atTop atTop) :
    WeakConverges (fun n => P.map (thresholdBrownianCompactMax W₁ W₂ (T n)))
      thresholdMaxExponentialLaw := by
  let G := thresholdBrownianPayoff W₁ W₂
  let X (ω : Ω) := ⨆ j : ℕ, G ω (denseSeq ℝ≥0 j)
  let Y (T : ℝ≥0) (ω : Ω) := ⨆ j : ℕ, G ω (min T (denseSeq ℝ≥0 j))
  have hG (t : ℝ≥0) : AEMeasurable (fun ω => G ω t) P :=
    ((((h₁.aemeasurable t).const_mul 2).sub_const _).max
      (((h₂.aemeasurable t).const_mul 2).sub_const _)).ennreal_ofReal
  have hX : AEMeasurable X P := AEMeasurable.iSup (fun j => hG _)
  have hY (T : ℝ≥0) : AEMeasurable (Y T) P := AEMeasurable.iSup (fun j => hG _)
  have hCDF (x : ℝ) (hx : 0 ≤ x) :
      P.real {ω | X ω ≤ ENNReal.ofReal x} = (1 - Real.exp (-x/2))^2 := by
    have hEq : {ω | X ω ≤ ENNReal.ofReal x} =ᵐ[P]
        thresholdDriftStaysBelow W₁ x ∩ thresholdDriftStaysBelow W₂ x := by
      filter_upwards [h₁.cont,h₂.cont] with ω hω₁ hω₂
      apply propext
      change X ω ≤ ENNReal.ofReal x ↔
        (∀ t : ℝ≥0, 2*W₁ t ω - (t : ℝ) ≤ x) ∧ (∀ t : ℝ≥0, 2*W₂ t ω - (t : ℝ) ≤ x)
      rw [show X ω ≤ ENNReal.ofReal x ↔ ∀ t, G ω t ≤ ENNReal.ofReal x from
        threshold_dense_iSup_le_iff (threshold_brownian_payoff_continuous hω₁ hω₂)]
      constructor
      · intro h
        have hMax (t : ℝ≥0) :
            max (2*W₁ t ω - (t : ℝ)) (2*W₂ t ω - (t : ℝ)) ≤ x :=
          (ENNReal.ofReal_le_ofReal_iff hx).1 (h t)
        exact ⟨fun t => (le_max_left _ _).trans (hMax t),
          fun t => (le_max_right _ _).trans (hMax t)⟩
      · rintro ⟨h,h'⟩ t
        exact ENNReal.ofReal_le_ofReal (max_le (h t) (h' t))
    rw [measureReal_def, measure_congr hEq, ← measureReal_def]
    exact (thresholdBrownian_maximum_probabilities h₁ h₂ hind x hx).2
  have hFinite : ∀ᵐ ω ∂P, X ω ≠ ∞ := by
    let A (n : ℕ) := {ω | X ω ≤ ENNReal.ofReal (n : ℝ)}
    have hA (n : ℕ) : NullMeasurableSet (A n) P := hX.nullMeasurable measurableSet_Iic
    have hBound (n : ℕ) : P.real {ω | X ω = ∞} ≤ 1 - (1 - Real.exp (-(n : ℝ)/2))^2 := by
      calc
        _ ≤ P.real (A n)ᶜ := measureReal_mono (fun ω h h' => by
          change X ω = ∞ at h
          change X ω ≤ ENNReal.ofReal (n : ℝ) at h'
          rw [h] at h'
          exact ENNReal.ofReal_ne_top (top_le_iff.mp h'))
        _ = _ := by rw [measureReal_compl₀ (hA n), probReal_univ, hCDF _ (Nat.cast_nonneg _)]
    have hExp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)/2)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      refine tendsto_atBot.mpr fun y => ?_
      filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop (-2*y)] with n hn
      linarith only [hn]
    have hLim : Tendsto (fun n : ℕ => 1 - (1 - Real.exp (-(n : ℝ)/2))^2) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hExp).pow 2)
      simpa only [sub_zero, one_pow, sub_self] using h
    have hZero : P.real {ω | X ω = ∞} = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall hBound))
        measureReal_nonneg
    apply ae_iff.mpr
    apply (measureReal_eq_zero_iff (measure_ne_top P _)).1
    simpa only [not_ne_iff] using hZero
  have hLaw : P.map (fun ω => (X ω).toReal) = thresholdMaxExponentialLaw := by
    let : IsProbabilityMeasure (P.map (fun ω => (X ω).toReal)) :=
      (Measure.isProbabilityMeasure_map_iff hX.ennreal_toReal).2 inferInstance
    refine Measure.ext_of_Iic _ _ fun x => ?_
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    change (P.map (fun ω => (X ω).toReal)).real (Iic x) =
      thresholdMaxExponentialLaw.real (Iic x)
    rw [thresholdMaxExponentialLaw_cdf, measureReal_def,
      Measure.map_apply_of_aemeasurable hX.ennreal_toReal measurableSet_Iic]
    by_cases hx : x < 0
    · have hEmpty : (fun ω => (X ω).toReal) ⁻¹' Iic x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun ω h => not_le_of_gt hx (ENNReal.toReal_nonneg.trans h)
      simp [hx,hEmpty]
    · have hEq : (fun ω => (X ω).toReal) ⁻¹' Iic x =ᵐ[P]
          {ω | X ω ≤ ENNReal.ofReal x} := by
        filter_upwards [hFinite] with ω hω
        apply propext
        change (X ω).toReal ≤ x ↔ X ω ≤ ENNReal.ofReal x
        simpa only [ENNReal.toReal_ofReal (le_of_not_gt hx)] using
          (ENNReal.toReal_le_toReal hω (ENNReal.ofReal_ne_top (r := x)))
      rw [measure_congr hEq, ← measureReal_def, hCDF x (le_of_not_gt hx), ite_eq_right hx]
  have hConv : ∀ᵐ ω ∂P,
      Tendsto (fun n => (Y (T n) ω).toReal) atTop (𝓝 (X ω).toReal) := by
    filter_upwards [h₁.cont,h₂.cont,hFinite] with ω hc₁ hc₂ hF
    have hc := threshold_brownian_payoff_continuous hc₁ hc₂
    have hMon : Monotone (fun n => Y (T n) ω) := by
      intro s t hst
      refine (threshold_clipped_dense_iSup_le_iff hc (T s)).2 fun u hu => ?_
      exact (threshold_clipped_dense_iSup_le_iff hc (T t)).1 le_rfl u (hu.trans (hT hst))
    have hEq : (⨆ n, Y (T n) ω) = X ω := by
      apply le_antisymm
      · apply iSup_le
        intro n
        exact (threshold_clipped_dense_iSup_le_iff hc (T n)).2 fun u _ =>
          (threshold_dense_iSup_le_iff hc).1 le_rfl u
      · apply iSup_le
        intro j
        obtain ⟨n,hn⟩ := (hTop.eventually_ge_atTop (denseSeq ℝ≥0 j)).exists
        have hm : min (T n) (denseSeq ℝ≥0 j) = denseSeq ℝ≥0 j := min_eq_right hn
        have hj : G ω (denseSeq ℝ≥0 j) ≤ Y (T n) ω := by
          calc
            _ = G ω (min (T n) (denseSeq ℝ≥0 j)) := congrArg (G ω) hm.symm
            _ ≤ _ := le_iSup (fun j => G ω (min (T n) (denseSeq ℝ≥0 j))) j
        exact hj.trans (le_iSup (fun n => Y (T n) ω) n)
    have hlim := tendsto_atTop_iSup hMon
    rw [hEq] at hlim
    exact (ENNReal.continuousAt_toReal hF).tendsto.comp hlim
  rw [← hLaw]
  intro f
  have hInt (n : ℕ) : (∫ x, f x ∂(P.map (thresholdBrownianCompactMax W₁ W₂ (T n)))) =
      ∫ ω, f ((Y (T n) ω).toReal) ∂P :=
    integral_map (hY (T n)).ennreal_toReal f.continuous.aestronglyMeasurable
  simp_rw [hInt, integral_map hX.ennreal_toReal f.continuous.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun n => (f.continuous.measurable.comp_aemeasurable
      (hY (T n)).ennreal_toReal).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _)
    (integrable_const _) ?_
  filter_upwards [hConv] with ω hw
  exact f.continuous.continuousAt.tendsto.comp hw

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
The real-index two-sided threshold criterion has exactly the compact Brownian
maximum over the associated nonnegative time horizon. -/
theorem threshold_brownian_compact_readout_eq_max {Ω : Type*}
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} {ω : Ω} (h₁ : Continuous (W₁ · ω)) (h₂ : Continuous (W₂ · ω))
    (h₁₀ : W₁ 0 ω = 0) (h₂₀ : W₂ 0 ω = 0) (R c : ℝ≥0) (hc : c ≠ 0) :
    (sSup (range fun s : Icc (-(R : ℝ)) (R : ℝ) =>
      2 * (if s.val ≤ 0 then W₁ ((c : ℝ) * |s.val|).toNNReal ω
             else W₂ ((c : ℝ) * |s.val|).toNNReal ω) - (c : ℝ) * |s.val|)) =
      thresholdBrownianCompactMax W₁ W₂ (c * R) ω := by
  let T := c * R
  let I := Icc (-(R : ℝ)) (R : ℝ)
  let time (s : ℝ) := ((c : ℝ) * |s|).toNNReal
  let F₁ (t : ℝ≥0) := 2 * W₁ t ω - (t : ℝ)
  let F₂ (t : ℝ≥0) := 2 * W₂ t ω - (t : ℝ)
  let F (t : ℝ≥0) := max (F₁ t) (F₂ t)
  let S (s : I) := if s.val ≤ 0 then F₁ (time s.val) else F₂ (time s.val)
  let m := sSup (range S)
  let A := ⨆ j : ℕ, thresholdBrownianPayoff W₁ W₂ ω (min T (denseSeq ℝ≥0 j))
  have hz : 0 ∈ I := ⟨neg_nonpos.mpr R.coe_nonneg, R.coe_nonneg⟩
  let z : I := ⟨0, hz⟩
  have hSz : S z = 0 := by simp [S, z, F₁, time, h₁₀]
  have htI (s : I) : time s.val ≤ T := by
    have hM := mul_le_mul_of_nonneg_left (abs_le.mpr s.property) c.coe_nonneg
    have ht : (time s.val : ℝ) = (c : ℝ) * |s.val| :=
      Real.coe_toNNReal _ (by positivity)
    exact_mod_cast (show (time s.val : ℝ) ≤ (T : ℝ) by rw [ht]; exact hM)
  have hCont : Continuous F := ((continuous_const.mul h₁).sub NNReal.continuous_coe).max
    ((continuous_const.mul h₂).sub NNReal.continuous_coe)
  have hSet : IsCompact (Iic T) := by simpa [← Icc_bot] using
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))
  have hBdd : BddAbove (range S) := by
    obtain ⟨b, hb⟩ := (hSet.image hCont).bddAbove
    refine ⟨b, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hb' := hb (mem_image_of_mem F (show time s.val ∈ Iic T from htI s))
    by_cases hs : s.val ≤ 0
    · simpa only [S, ite_eq_left hs] using
        (le_max_left (F₁ (time s.val)) (F₂ (time s.val))).trans hb'
    · simpa only [S, ite_eq_right hs] using
        (le_max_right (F₁ (time s.val)) (F₂ (time s.val))).trans hb'
  have hm₀ : 0 ≤ m := hSz ▸ le_csSup hBdd (mem_range_self z)
  have hwithin (t : ℝ≥0) (ht : t ≤ T) :
      F₁ t ≤ m ∧ F₂ t ≤ m := by
    by_cases ht₀ : t = 0
    · exact ⟨by simpa [ht₀, F₁, h₁₀] using hm₀, by simpa [ht₀, F₂, h₂₀] using hm₀⟩
    have hcR : (0 : ℝ) < c := by exact_mod_cast (pos_of_ne_zero hc : 0 < c)
    have hpos : 0 < (t : ℝ) / c := div_pos (by exact_mod_cast (pos_of_ne_zero ht₀ : 0 < t)) hcR
    have hR : (t : ℝ) / c ≤ R := (div_le_iff₀ hcR).2 (by
      exact_mod_cast (show t ≤ R * c by simpa [mul_comm, T] using ht))
    let l : I := ⟨-((t : ℝ) / c), ⟨neg_le_neg hR, (neg_nonpos.mpr hpos.le).trans R.coe_nonneg⟩⟩
    let u : I := ⟨(t : ℝ) / c, ⟨(neg_nonpos.mpr R.coe_nonneg).trans hpos.le, hR⟩⟩
    have hTime : (time u.val) = t := by
      dsimp only [time, u]
      rw [abs_of_pos hpos, mul_div_cancel₀ _ hcR.ne']
      simp
    have hTime' : (time l.val) = t := by
      simpa only [l, u, time, abs_neg] using hTime
    have hLm := le_csSup hBdd (mem_range_self l)
    have hUm := le_csSup hBdd (mem_range_self u)
    change (if -((t : ℝ) / c) ≤ 0 then F₁ (time l.val) else F₂ (time l.val)) ≤ m at hLm
    change (if (t : ℝ) / c ≤ 0 then F₁ (time u.val) else F₂ (time u.val)) ≤ m at hUm
    rw [ite_eq_left (neg_nonpos.mpr hpos.le), hTime'] at hLm
    rw [ite_eq_right (not_le.mpr hpos), hTime] at hUm
    exact ⟨hLm, hUm⟩
  have hA : A ≤ ENNReal.ofReal m := by
    apply (threshold_clipped_dense_iSup_le_iff (threshold_brownian_payoff_continuous h₁ h₂) T).2
    intro t ht
    exact ENNReal.ofReal_le_ofReal (max_le (hwithin t ht).1 (hwithin t ht).2)
  have hFin : A ≠ ∞ := ne_of_lt (hA.trans_lt ENNReal.ofReal_lt_top)
  have hM : m = A.toReal := by
    apply le_antisymm _ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hA).trans_eq (ENNReal.toReal_ofReal hm₀))
    change sSup (range S) ≤ A.toReal
    apply csSup_le (show (range S).Nonempty from ⟨S z, mem_range_self z⟩)
    rintro _ ⟨s, rfl⟩
    have h := (threshold_clipped_dense_iSup_le_iff (threshold_brownian_payoff_continuous h₁ h₂) T).1
      (show A ≤ A from le_rfl) (time s.val) (htI s)
    rw [← ENNReal.ofReal_toReal hFin] at h
    have hb := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h
    exact (show S s ≤ F (time s.val) by
      dsimp [S, F]
      split
      · exact le_max_left _ _
      · exact le_max_right _ _).trans hb
  have hEq : (fun s : I => 2 * (if s.val ≤ 0 then W₁ (time s.val) ω
        else W₂ (time s.val) ω) - (c : ℝ) * |s.val|) = S := by
    funext s
    have ht : (time s.val : ℝ) = (c : ℝ) * |s.val| := Real.coe_toNNReal _ (by positivity)
    by_cases hs : s.val ≤ 0 <;> simp only [S, hs, ite_true, ite_false, F₁, F₂, ht]
  change sSup (range (fun s : I => 2 * (if s.val ≤ 0 then W₁ (time s.val) ω
        else W₂ (time s.val) ω) - (c : ℝ) * |s.val|)) = A.toReal
  rw [hEq]
  exact hM

end Hansen_METRICS.Ch23
