import Hansen_METRICS.Ch23.ThresholdShellL2Tail

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A zero conditional mark mean makes every local threshold-bin score
equal to its normalized raw sample sum. -/
theorem threshold_local_bin_empiricalProcess_raw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz : Integrable z P) (hzero : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0)
    (γ r lo t : ℝ) (n : ℕ) (X : Fin n → Ω) :
    let F := (thresholdLocalBin q γ r lo t).indicator z
    empiricalProcess P n X F = (Real.sqrt n)⁻¹ * ∑ i : Fin n, F (X i) := by
  let B := thresholdLocalBin q γ r lo t
  let H := MeasurableSpace.comap q inferInstance
  let _ : MeasurableSpace Ω := mΩ
  let F := B.indicator z
  have hBH : MeasurableSet[H] B := ⟨(fun x : ℝ => (x-γ)/r) ⁻¹' Ico lo t,
    ((measurable_id.sub_const γ).div_const r) measurableSet_Ico, rfl⟩
  have hMean : ∫ ω, F ω ∂P = 0 := by
    unfold F
    rw [integral_indicator (thresholdLocalBin_measurableSet hq _ _ _ _),
      ← setIntegral_condExp hq.comap_le hz hBH, integral_congr_ae (ae_restrict_of_ae hzero)]
    simp only [Pi.zero_apply, integral_zero]
  change empiricalProcess P n X F = _
  rw [empiricalProcess, hMean, sub_zero, empiricalAvg, ← mul_assoc]
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hS := Real.sqrt_pos.mpr hn'
  congr 1
  field_simp [hS.ne', hn'.ne']
  exact Real.sq_sqrt hn'.le

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The weighted raw score on a dyadic band has a probability bound
proportional to the inverse square root of the effective shell size. -/
theorem threshold_shell_raw_score_tail :
    ∀ L ≥ 0, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {Ω Ξ : Type*} [_mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
        (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
        (X : ℕ → Ξ → Ω) (_ : ∀ i, Measurable (X i))
        (_ : iIndepFun X μ) (_ : ∀ i, IdentDistrib (X i) (X 0) μ μ)
        (_ : μ.map (X 0) = P) {q z : Ω → ℝ} (_ : Measurable q) (_ : Measurable z)
        (_ : MemLp z 2 P) (_ : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0)
        (γ : ℝ) {r : ℝ} (_ : 0 < r) (_ : r ≤ 1)
        {lo hi : ℝ} (a : Icc lo hi) {n : ℕ} (_ : 0 < n)
        (_ : (∫ x in thresholdLocalBin q γ r lo hi, (z x)^2 ∂P) ≤ L * r)
        {d ε : ℝ} (_ : 0 < d) (_ : 0 < ε),
      (let score (t : Icc lo hi) (ξ : Ξ) := ∑ i : Fin n,
        (thresholdLocalBin q γ r lo t.val).indicator z (X i.val ξ)
       μ {ξ | ∃ t : Icc lo hi, ε * ((n : ℝ) * d^2 * r) ≤
         |d * (score t ξ - score a ξ)|}) ≤
       K / ENNReal.ofReal (ε * Real.sqrt ((n : ℝ) * d^2 * r)) := by
  intro L hL
  obtain ⟨K, hK, hTail⟩ := threshold_band_score_tail_sqrt_width L hL
  refine ⟨K, hK, ?_⟩
  intro Ω Ξ mΩ mΞ P hP μ hμ X hX hind hid hLaw q z hq hz hz₂ hzero γ r hr hr₁ lo hi a n hn hMom d ε hd hε
  let F (t : Icc lo hi) := (thresholdLocalBin q γ r lo t.val).indicator z
  let Y (t : Icc lo hi) (ξ : Ξ) := ∑ i : Fin n, F t (X i.val ξ)
  let Z (t : Icc lo hi) (ξ : Ξ) := empiricalProcess P n (fun i : Fin n => X i.val ξ) (F t)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hsR : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  let x := ε * d * Real.sqrt n * r
  have hx : 0 < x := by dsimp [x]; positivity
  have hRead (t : Icc lo hi) (ξ : Ξ) : Z t ξ = (Real.sqrt n)⁻¹ * Y t ξ :=
    threshold_local_bin_empiricalProcess_raw hq (hz₂.integrable (by norm_num)) hzero
      γ r lo t.val n (fun i : Fin n => X i.val ξ)
  have hSub : {ξ | ∃ t : Icc lo hi, ε * ((n : ℝ) * d^2 * r) ≤ |d * (Y t ξ - Y a ξ)|} ⊆
      {ξ | ∃ t : Icc lo hi, x ≤ |Z t ξ - Z a ξ|} := by
    rintro ξ ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [abs_mul, abs_of_pos hd] at ht
    rw [hRead t ξ, hRead a ξ, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    have hD := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (mul_nonneg hd.le hs.le))
    have hL : (d * Real.sqrt n)⁻¹ * (ε * ((n : ℝ) * d^2 * r)) = x := by
      dsimp only [x]
      rw [← div_eq_inv_mul]
      apply (div_eq_iff (mul_ne_zero hd.ne' hs.ne')).2
      calc
        _ = ε * ((Real.sqrt n)^2 * d^2 * r) := by rw [Real.sq_sqrt hn'.le]
        _ = _ := by ring
    have hR : (d * Real.sqrt n)⁻¹ * (d * |Y t ξ - Y a ξ|) =
        (Real.sqrt n)⁻¹ * |Y t ξ - Y a ξ| := by
      field_simp [hd.ne', hs.ne']
    rwa [hL, hR] at hD
  refine (measure_mono hSub).trans ((hTail P μ X hX hind hid hLaw hq hz hz₂ γ hr hr₁ a n hMom hx).trans_eq ?_)
  have hSqrt : Real.sqrt ((n : ℝ) * d^2 * r) = d * Real.sqrt n * Real.sqrt r := by
    rw [Real.sqrt_mul (mul_nonneg hn'.le (sq_nonneg _)), Real.sqrt_mul hn'.le,
      Real.sqrt_sq_eq_abs, abs_of_pos hd, mul_comm (Real.sqrt n) d]
  have hXeq : x = Real.sqrt r * (ε * Real.sqrt ((n : ℝ) * d^2 * r)) := by
    dsimp only [x]
    rw [hSqrt]
    calc
      _ = ε * d * Real.sqrt n * (Real.sqrt r)^2 := by rw [Real.sq_sqrt hr.le]
      _ = _ := by ring
  rw [hXeq, ENNReal.ofReal_mul hsR.le, mul_comm K, ENNReal.mul_div_mul_left]
  · exact ENNReal.ofReal_ne_zero_iff.mpr hsR
  · exact ENNReal.ofReal_ne_top

end Hansen_METRICS.Ch23
