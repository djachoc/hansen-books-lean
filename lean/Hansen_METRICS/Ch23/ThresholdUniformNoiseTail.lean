import Hansen_METRICS.Ch23.ThresholdShellScore
import Hansen_METRICS.Ch23.ThresholdSampleCrossMoment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Matrix

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A square-integrable centered upper-threshold mark has a uniform
root-sample-size probability bound on any compact cutoff interval. -/
theorem threshold_centered_upper_mark_tail {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) {q w : Ω → ℝ} (hq : Measurable q) (hw : Measurable w)
    (hw₂ : MemLp w 2 P) {a b : ℝ} (hab : a ≤ b) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      μ {ξ | ∃ t ∈ Icc a b, ε ≤
        |empiricalProcess P n (fun i : Fin n => X i.val ξ) ((q ⁻¹' Ici t).indicator w)|} ≤
        C / ENNReal.ofReal ε := by
  let q' (x : Ω) := max (a-1) (min (q x) (b+1))
  let lo := a-1
  let hi := b+2
  let S := Icc lo hi
  let A (t : S) := thresholdLocalBin q' 0 1 lo t.val
  let p (n : ℕ) (ξ : Ξ) := empiricalProcess P n (fun i : Fin n => X i.val ξ)
  have hRange : lo ≤ hi := by dsimp [lo, hi]; linarith
  let R : S := ⟨hi, right_mem_Icc.2 hRange⟩
  have hql (x : Ω) : lo ≤ q' x := le_max_left _ _
  have hqu (x : Ω) : q' x < hi := by
    dsimp [q', hi]
    exact max_lt (by linarith) ((min_le_right _ _).trans_lt (by linarith))
  have hFull : A R = univ := by
    ext x
    simp [A, R, thresholdLocalBin, hql, hqu]
  have hA (t : ℝ) (ht : t ∈ Icc a b) : t ∈ S := by
    unfold S lo hi
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hHalf (t : ℝ) (ht : t ∈ Icc a b) : A ⟨t,hA t ht⟩ = q ⁻¹' Iio t := by
    ext x
    simp only [A, thresholdLocalBin, sub_zero, div_one, mem_Ico, mem_preimage, mem_Iio, hql, true_and]
    unfold q'
    rw [max_lt_iff, min_lt_iff]
    constructor
    · rintro ⟨_, ht' | ht'⟩
      · exact ht'
      · linarith [ht.2]
    · intro hx
      exact ⟨by linarith [ht.1], Or.inl hx⟩
  obtain ⟨K, hK, hTail⟩ := threshold_band_score_tail
  let V := ∫ x, (w x)^2 ∂P
  let C := 2 * (K * eLpNorm (fun x => |w x|) 2 P + ENNReal.ofReal (2*V))
  have hWabs : MemLp (fun x => |w x|) 2 P := by simpa only [Real.norm_eq_abs] using hw₂.norm
  have hC : C < ∞ := ENNReal.mul_lt_top (by norm_num) <|
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hK hWabs.eLpNorm_lt_top, ENNReal.ofReal_lt_top⟩
  refine ⟨C, hC, ?_⟩
  intro n ε hε
  have hq' : Measurable q' := measurable_const.max (hq.min measurable_const)
  have hBand := hTail P μ X hX hind hid hLaw hq' hw hw₂ 0 1 R n hε
  have hDom : {ξ | ∃ t ∈ Icc a b, ε ≤ |p n ξ ((q ⁻¹' Ici t).indicator w)|} ⊆
      {ξ | ∃ t : S, ε ≤ |p n ξ ((A t).indicator w) - p n ξ ((A R).indicator w)|} := by
    rintro ξ ⟨t, ht, hξ⟩
    let L := (q ⁻¹' Iio t).indicator w
    let U := (q ⁻¹' Ici t).indicator w
    have hEq : U = w - L := by
      funext x
      by_cases hx : t ≤ q x <;> simp [U, L, hx, not_lt.mpr, not_le.mp]
    have hInt := hw₂.integrable (by norm_num)
    have hLin : p n ξ U = p n ξ w - p n ξ L := by
      rw [hEq]
      exact empiricalProcess_sub _ _ _ _ _ hInt (hInt.indicator (hq measurableSet_Iio))
    refine ⟨⟨t, hA t ht⟩, ?_⟩
    rw [hHalf t ht, hFull, indicator_univ, abs_sub_comm, ← hLin]
    exact hξ
  refine (measure_mono hDom).trans (hBand.trans (ENNReal.div_le_div_right ?_ _))
  change 2 * (K * eLpNorm ((A R).indicator (fun x => |w x|)) 2 P +
    ENNReal.ofReal (2 * (Real.sqrt n * ((n : ℝ)+1)⁻¹) * ∫ x in A R, (w x)^2 ∂P)) ≤ C
  rw [hFull, indicator_univ, Measure.restrict_univ]
  refine mul_le_mul_right (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _) _
  have hFac : Real.sqrt n * ((n : ℝ)+1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    nlinarith only [sq_nonneg (Real.sqrt (n : ℝ) - 1), Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hFac (by norm_num : (0 : ℝ) ≤ 2))
    (integral_nonneg fun x => sq_nonneg (w x))

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The normalized cutoff design score of the regression error is bounded
in probability uniformly over the cutoff interval. -/
theorem threshold_uniform_noise_score_tail {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) (he₄ : MemLp e 4 P)
    (hZero : ∀ t, Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) e = 0)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      μ {ξ | ∃ t ∈ Icc a b, ε ≤
        ‖(Real.sqrt n)⁻¹ •
          ((thresholdDesign (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
              (fun r => q (X r ξ)) t)ᵀ *ᵥ (fun r => e (X r ξ)))‖} ≤ C / ENNReal.ofReal ε := by
  let I := Fin k₁ ⊕ Fin k₂
  let D (n : ℕ) (ξ : Ξ) (t : ℝ) := (Real.sqrt n)⁻¹ •
    ((thresholdDesign (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
      (fun r => q (X r ξ)) t)ᵀ *ᵥ (fun r => e (X r ξ)))
  let B (i : I) (n : ℕ) (ε : ℝ) := {ξ | ∃ t ∈ Icc a b, ε ≤ |D n ξ t i|}
  have hCoord {k : ℕ} {x : Ω → E[k]} (hx : Measurable x) (hl : MemLp x 4 P) (i : Fin k) :
      let w (ω : Ω) := (x ω).ofLp i * e ω
      Measurable w ∧ MemLp w 2 P := by
    have hm := (EuclideanSpace.proj i).continuous.measurable.comp hx
    have hL : MemLp (fun ω => (x ω).ofLp i) 4 P :=
      hl.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => PiLp.norm_apply_le (x ω) i)
    let _ := nlls_holder_four_four_two
    exact ⟨hm.mul he, hL.mul he₄⟩
  have hEntry (n : ℕ) (ξ : Ξ) (t : ℝ) (i : I) :
      D n ξ t i = empiricalProcess P n (fun r : Fin n => X r.val ξ)
        (fun ω => thresholdPopulationFeature x₁ x₂ q t ω i * e ω) := by
    let w := fun ω => thresholdPopulationFeature x₁ x₂ q t ω i * e ω
    have hz := congrFun (hZero t) i
    change (∫ ω, w ω ∂P) = 0 at hz
    have heq : D n ξ t i = (Real.sqrt n)⁻¹ * ∑ r : Fin n, w (X r.val ξ) := rfl
    rw [heq, empiricalProcess, hz, sub_zero, empiricalAvg, ← mul_assoc]
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hs := Real.sqrt_pos.mpr hn'
    congr 1
    field_simp [hs.ne', hn'.ne']
    exact (Real.sq_sqrt hn'.le).symm
  have hC (i : I) : ∃ Ci : ℝ≥0∞, Ci < ∞ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      μ (B i n ε) ≤ Ci / ENNReal.ofReal ε := by
    cases i with
    | inl j =>
      let w (ω : Ω) := (x₁ ω).ofLp j * e ω
      obtain ⟨hw, hw₂⟩ := hCoord hx₁ h₁ j
      obtain ⟨C, hC, hTail⟩ := threshold_centered_upper_mark_tail X hX hind hid hLaw
        (q := fun _ => (0 : ℝ)) measurable_const hw hw₂ (by rfl : (0 : ℝ) ≤ 0)
      refine ⟨C, hC, fun n _ hε => (measure_mono ?_).trans (hTail n hε)⟩
      rintro ξ ⟨t, _, hξ⟩
      refine ⟨0, by simp, ?_⟩
      have hFull : (fun _ : Ω => (0 : ℝ)) ⁻¹' Ici (0 : ℝ) = univ := by ext x; simp
      rw [hFull, indicator_univ]
      rw [hEntry] at hξ
      exact hξ
    | inr j =>
      let w (ω : Ω) := (x₂ ω).ofLp j * e ω
      obtain ⟨hw, hw₂⟩ := hCoord hx₂ h₂ j
      obtain ⟨C, hC, hTail⟩ := threshold_centered_upper_mark_tail X hX hind hid
        hLaw hq hw hw₂ hab
      refine ⟨C, hC, fun n _ hε => (measure_mono ?_).trans (hTail n hε)⟩
      rintro ξ ⟨t, ht, hξ⟩
      refine ⟨t, ht, ?_⟩
      have heq : (fun ω => thresholdPopulationFeature x₁ x₂ q t ω (Sum.inr j) * e ω) =
          (q ⁻¹' Ici t).indicator w := by
        funext ω
        by_cases ht : t ≤ q ω <;> simp [thresholdPopulationFeature, thresholdDesign, w, ht]
      rwa [hEntry, heq] at hξ
  choose C hFin hB using hC
  refine ⟨∑ i : I, C i, ENNReal.sum_lt_top.mpr (fun i _ => hFin i), fun n ε hε => ?_⟩
  have hsub : {ξ | ∃ t ∈ Icc a b, ε ≤ ‖D n ξ t‖} ⊆ ⋃ i : I, B i n ε := by
    rintro ξ ⟨t, ht, hξ⟩
    by_contra hbad
    apply (not_lt_of_ge hξ)
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply lt_of_not_ge
    intro h
    exact hbad (mem_iUnion.mpr ⟨i, t, ht, h⟩)
  calc
    _ ≤ μ (⋃ i : I, B i n ε) := measure_mono hsub
    _ ≤ ∑ i : I, μ (B i n ε) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ i : I, C i / ENNReal.ofReal ε := Finset.sum_le_sum fun i _ => hB i n hε
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

end Hansen_METRICS.Ch23
