import Hansen_METRICS.Ch23.ThresholdShellScore

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal

namespace Hansen_METRICS.Ch23

private theorem threshold_shell_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ x, (f x)^2 ∂P)) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  rw [eLpNorm'_eq_lintegral_enorm]
  have heq (x : Ω) : ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((f x)^2) := by
    rw [Real.enorm_eq_ofReal_abs]
    calc
      _ = ENNReal.ofReal (|f x| ^ (2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (p := (2 : ℝ)) (abs_nonneg (f x)) (by norm_num)
      _ = _ := by rw [Real.rpow_two, sq_abs]
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
    one_div]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). If the second moment on a small threshold band is proportional to
its width, the anchored score tail has a square-root width bound. -/
theorem threshold_band_score_tail_sqrt_width :
    ∀ L ≥ 0, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
        (X : ℕ → Ξ → Ω) (_ : ∀ i, Measurable (X i))
        (_ : iIndepFun X μ) (_ : ∀ i, IdentDistrib (X i) (X 0) μ μ)
        (_ : μ.map (X 0) = P) {q w : Ω → ℝ} (_ : Measurable q) (_ : Measurable w)
        (_ : MemLp w 2 P) (γ : ℝ) {r : ℝ} (_ : 0 < r) (_ : r ≤ 1)
        {lo hi : ℝ} (a : Icc lo hi) (n : ℕ)
        (_ : (∫ x in thresholdLocalBin q γ r lo hi, (w x)^2 ∂P) ≤ L * r)
        {ε : ℝ} (_ : 0 < ε),
      μ {ξ | ∃ t : Icc lo hi, ε ≤
        |empiricalProcess P n (fun i : Fin n => X i.val ξ)
          ((thresholdLocalBin q γ r lo t.val).indicator w) -
        empiricalProcess P n (fun i : Fin n => X i.val ξ)
          ((thresholdLocalBin q γ r lo a.val).indicator w)|} ≤
      K * ENNReal.ofReal (Real.sqrt r) / ENNReal.ofReal ε := by
  intro L hL
  obtain ⟨J, hJ, hBound⟩ := threshold_band_score_tail
  let K := 2 * (J * ENNReal.ofReal (Real.sqrt L) + ENNReal.ofReal (2*L))
  have hK : K < ∞ := ENNReal.mul_lt_top (by norm_num) <| ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  refine ⟨K, hK, ?_⟩
  intro Ω Ξ mΩ mΞ P hP μ hμ X hX hind hid hLaw q w hq hw hw₂ γ r hr hr₁ lo hi a n hMom ε hε
  let B := thresholdLocalBin q γ r lo hi
  have hB : MeasurableSet B := thresholdLocalBin_measurableSet hq _ _ _ _
  let Φ := B.indicator (fun x => |w x|)
  have hWabs : MemLp (fun x => |w x|) 2 P := by simpa only [Real.norm_eq_abs] using hw₂.norm
  have hΦ₂ : MemLp Φ 2 P := hWabs.indicator hB
  have hΦSq : (fun x => (Φ x)^2) = B.indicator (fun x => (w x)^2) := by
    funext x
    by_cases hx : x ∈ B <;> simp [Φ, hx]
  have hLp : eLpNorm Φ 2 P ≤ ENNReal.ofReal (Real.sqrt L) * ENNReal.ofReal (Real.sqrt r) := by
    rw [threshold_shell_eLpNorm_two hΦ₂, hΦSq, integral_indicator hB,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hL]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hMom)
  have hfac : Real.sqrt n * ((n : ℝ)+1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    nlinarith only [sq_nonneg (Real.sqrt (n : ℝ) - 1), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hRoot : r ≤ Real.sqrt r := by
    apply (Real.le_sqrt hr.le hr.le).2
    nlinarith only [hr₁, mul_le_mul_of_nonneg_right hr₁ hr.le]
  have hErr : ENNReal.ofReal (2 * (Real.sqrt n * ((n : ℝ)+1)⁻¹) *
        ∫ x in B, (w x)^2 ∂P) ≤ ENNReal.ofReal (2*L) * ENNReal.ofReal (Real.sqrt r) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*L)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2 * 1 * (L * r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num))
          hMom (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hRoot (by positivity)
  refine (hBound P μ X hX hind hid hLaw hq hw hw₂ γ r a n hε).trans
    (ENNReal.div_le_div_right ?_ _)
  change 2 * (J * eLpNorm Φ 2 P + ENNReal.ofReal (2 * (Real.sqrt n * ((n : ℝ)+1)⁻¹) *
    ∫ x in B, w x^2 ∂P)) ≤ K * ENNReal.ofReal (Real.sqrt r)
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right hLp _) hErr) _).trans_eq ?_
  dsimp only [K]
  rw [← mul_assoc J, ← add_mul, mul_assoc]

end Hansen_METRICS.Ch23
