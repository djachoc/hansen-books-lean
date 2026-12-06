import Hansen_METRICS.Ch14.Mixing
import StatLean.TimeSeries.Mixing.Inequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set StatLean.TimeSeries
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.13. The coefficient for any two subalgebras of the
separated histories is bounded by the process mixing coefficient. -/
theorem alphaMixCoeff_le_alphaMix {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} {t : ℤ} {l : ℕ}
    {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ pastSigma Y (t - (l : ℤ))) (h₂ : m₂ ≤ futureSigma Y t) :
    @alphaMixCoeff Ω mΩ P m₁ m₂ ≤ @alphaMix Ω E mΩ _ P Y l := by
  let _ : MeasurableSpace Ω := mΩ
  unfold alphaMixCoeff
  refine csSup_le ⟨0, ∅, ∅, @MeasurableSet.empty Ω m₁, @MeasurableSet.empty Ω m₂, by simp⟩ ?_
  rintro _ ⟨A, B, hA, hB, rfl⟩
  exact alphaMix_bounds_events (P := P) (h₁ _ hA) (h₂ _ hB)

/-- ECON Theorem 14.13. Davydov's inequality for arbitrary scalar functions
of the separated histories of a process. -/
theorem abs_covariance_le_alphaMix {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    {t : ℤ} {l : ℕ} {X Z : Ω → ℝ}
    (hX : Measurable[pastSigma Y (t - (l : ℤ))] X) (hZ : Measurable[futureSigma Y t] Z)
    {r q : ℝ} (hr : 1 < r) (hq : 1 < q) (hrq : r⁻¹ + q⁻¹ < 1)
    (hXm : MemLp X (ENNReal.ofReal r) P) (hZm : MemLp Z (ENNReal.ofReal q) P) :
    |cov[X, Z; P]| ≤ 8 * lpNorm X (ENNReal.ofReal r) P * lpNorm Z (ENNReal.ofReal q) P *
      alphaMix P Y l ^ (1 - r⁻¹ - q⁻¹) := by
  have h₁ := pastSigma_le hY (t - (l : ℤ))
  have h₂ := futureSigma_le hY t
  have hα := alphaMixCoeff_le_alphaMix (P := P) (Y := Y) (t := t) (l := l) le_rfl le_rfl
  have h₀ : 0 ≤ alphaMixCoeff P (pastSigma Y (t - (l : ℤ))) (futureSigma Y t) :=
    alphaMixCoeff_nonneg
  have hPow := Real.rpow_le_rpow h₀ hα (show 0 ≤ 1 - r⁻¹ - q⁻¹ by linarith)
  have hD := abs_covariance_le_davydov h₁ h₂ hX hZ hr hq (by simpa only [one_div] using hrq) hXm hZm
  rw [toReal_eLpNorm, toReal_eLpNorm] at hD
  simp only [one_div] at hD
  refine hD.trans ?_
  calc
    _ ≤ 8 * alphaMix P Y l ^ (1 - r⁻¹ - q⁻¹) *
        lpNorm X (ENNReal.ofReal r) P * lpNorm Z (ENNReal.ofReal q) P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow (by norm_num)) lpNorm_nonneg) lpNorm_nonneg
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
private theorem integral_abs_condExp_le_cutoff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) {Z : Ω → ℝ} (hZ : Measurable[m₂] Z)
    (hz : Integrable Z P) (hMean : (∫ ω, Z ω ∂P) = 0) {r C : ℝ}
    (hr : 1 ≤ r) (hC : 0 < C) (hMoment : Integrable (fun ω => |Z ω| ^ r) P) :
    (∫ ω, |P[Z | m₁] ω| ∂P) ≤
      4 * @alphaMixCoeff Ω mΩ P m₁ m₂ * C + 2 * (∫ ω, |Z ω| ^ r ∂P) / C ^ (r - 1) := by
  let _ : MeasurableSpace Ω := mΩ
  let S := fun ω => if P[Z | m₁] ω < 0 then (-1 : ℝ) else 1
  let K := {ω | |Z ω| ≤ C}
  let Zc := K.indicator Z
  let D := fun ω => Z ω - Zc ω
  have hsMeas : Measurable[m₁] S := by
    let _ : MeasurableSpace Ω := m₁
    exact measurable_const.ite (measurableSet_lt (stronglyMeasurable_condExp.measurable) measurable_const)
      measurable_const
  have hK : MeasurableSet[m₂] K := by
    let _ : MeasurableSpace Ω := m₂
    exact measurableSet_le
      ((continuous_abs.measurable : Measurable (fun z : ℝ => |z|)).comp hZ) measurable_const
  have hZc : Measurable[m₂] Zc := hZ.indicator hK
  have hsAbs (ω : Ω) : |S ω| = 1 := by
    by_cases h : P[Z | m₁] ω < 0 <;> simp [S, h]
  have hZcAbs (ω : Ω) : |Zc ω| ≤ C := by
    by_cases h : |Z ω| ≤ C <;> simp [Zc, K, h, hC.le]
  have hS₂ : MemLp S 2 P := (memLp_top_of_bound
    (hsMeas.stronglyMeasurable.mono h₁).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by simp [Real.norm_eq_abs, hsAbs ω])).mono_exponent le_top
  have hZc₂ : MemLp Zc 2 P := (memLp_top_of_bound
    (hZc.stronglyMeasurable.mono h₂).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hZcAbs ω)).mono_exponent le_top
  have hzci : Integrable Zc P := hZc₂.integrable one_le_two
  have hd : Integrable D P := hz.sub hzci
  have hMul (f : Ω → ℝ) (hf : Integrable f P) :
      Integrable (fun ω => S ω * f ω) P := by
    refine hf.norm.mono' ((hS₂.aestronglyMeasurable).mul hf.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by simp [Real.norm_eq_abs, hsAbs ω]
  have hAbs : (∫ ω, |P[Z | m₁] ω| ∂P) = ∫ ω, S ω * Z ω ∂P := by
    have hPull := condExp_mul_of_stronglyMeasurable_left hsMeas.stronglyMeasurable
      (f := S) (g := Z) (hMul Z hz) hz
    calc
      _ = ∫ ω, S ω * P[Z | m₁] ω ∂P := by
        apply integral_congr_ae
        refine Eventually.of_forall fun ω => ?_
        rcases lt_or_ge (P[Z | m₁] ω) 0 with h | h
        · simp [S, h, abs_of_neg h]
        · simp [S, not_lt.mpr h, abs_of_nonneg h]
      _ = ∫ ω, (P[S * Z | m₁]) ω ∂P := (integral_congr_ae hPull).symm
      _ = _ := integral_condExp h₁
  have hParts : (∫ ω, S ω * Z ω ∂P) =
      (∫ ω, S ω * Zc ω ∂P) + ∫ ω, S ω * D ω ∂P := by
    rw [← integral_add (hMul Zc hzci) (hMul D hd)]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by dsimp [D]; ring
  have hzInt : (∫ ω, Zc ω ∂P) = -(∫ ω, D ω ∂P) := by
    change (∫ ω, Zc ω ∂P) = -(∫ ω, Z ω - Zc ω ∂P)
    rw [integral_sub hz hzci, hMean, zero_sub, neg_neg]
  have hCov := abs_covariance_le_of_bounded (μ := P) h₁ h₂ hsMeas hZc
    (Eventually.of_forall fun ω => (hsAbs ω).le) (Eventually.of_forall hZcAbs)
  have hST : |∫ ω, S ω ∂P| ≤ 1 := by
    have h := abs_integral_le_integral_abs (f := S) (μ := P)
    simpa [hsAbs] using h
  have hZT : |∫ ω, Zc ω ∂P| ≤ ∫ ω, |D ω| ∂P := by
    rw [hzInt, abs_neg]
    exact abs_integral_le_integral_abs
  have hSD : (∫ ω, S ω * D ω ∂P) ≤ ∫ ω, |D ω| ∂P := by
    apply integral_mono (hMul D hd) hd.abs
    exact fun ω => (le_abs_self _).trans_eq (by rw [abs_mul, hsAbs, one_mul])
  have hBound : (∫ ω, |D ω| ∂P) ≤ (∫ ω, |Z ω| ^ r ∂P) / C ^ (r - 1) := by
    have hPos : 0 < C ^ (r - 1) := Real.rpow_pos_of_pos hC _
    rw [← integral_div]
    refine integral_mono hd.abs (hMoment.div_const _) fun ω => ?_
    by_cases h : |Z ω| ≤ C
    · simp [D, Zc, K, h, div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hPos.le]
    · have hw : C < |Z ω| := lt_of_not_ge h
      change |Z ω - Zc ω| ≤ |Z ω| ^ r / C ^ (r - 1)
      have hc : Zc ω = 0 := by simp [Zc, K, h]
      rw [hc, sub_zero]
      apply (le_div_iff₀ hPos).mpr
      calc
        _ ≤ |Z ω| * |Z ω| ^ (r - 1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hC.le hw.le (sub_nonneg.mpr hr)) (abs_nonneg _)
        _ = |Z ω| ^ (1 : ℝ) * |Z ω| ^ (r - 1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (hC.trans hw), show 1 + (r - 1) = r by ring]
  have hTE : (∫ ω, S ω ∂P) * (∫ ω, Zc ω ∂P) ≤ ∫ ω, |D ω| ∂P := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hST (abs_nonneg _)).trans (by simpa using hZT)
  have hEqCov : cov[S, Zc; P] = (∫ ω, S ω * Zc ω ∂P) -
      (∫ ω, S ω ∂P) * ∫ ω, Zc ω ∂P := covariance_eq_sub hS₂ hZc₂
  rw [hAbs, hParts, ← sub_add_cancel (∫ ω, S ω * Zc ω ∂P)
    ((∫ ω, S ω ∂P) * ∫ ω, Zc ω ∂P), ← hEqCov]
  have hCov' : cov[S, Zc; P] ≤ 4 * alphaMixCoeff P m₁ m₂ * C := by
    simpa only [mul_one] using (le_abs_self _).trans hCov
  rw [mul_div_assoc]
  linarith

set_option maxHeartbeats 1600000 in
private theorem integral_abs_condExp_le_mixing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) {Z : Ω → ℝ} (hZ : Measurable[m₂] Z)
    (hMean : (∫ ω, Z ω ∂P) = 0) {r A : ℝ} (hr : 1 ≤ r)
    (hZp : MemLp Z (ENNReal.ofReal r) P) (hA : @alphaMixCoeff Ω mΩ P m₁ m₂ ≤ A) :
    (∫ ω, |P[Z | m₁] ω| ∂P) ≤ 6 * lpNorm Z (ENNReal.ofReal r) P * A ^ (1 - r⁻¹) := by
  let _ : MeasurableSpace Ω := mΩ
  have hr₀ : 0 < r := one_pos.trans_le hr
  have hA₀ : 0 ≤ A := (alphaMixCoeff_nonneg (μ := P)).trans hA
  have hθ : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr ((inv_le_one₀ hr₀).2 hr)
  have hp₁ : 1 ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  have hz : Integrable Z P := hZp.integrable hp₁
  let M := ∫ ω, |Z ω| ^ r ∂P
  let L := lpNorm Z (ENNReal.ofReal r) P
  have hM : 0 ≤ M := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hL : 0 ≤ L := lpNorm_nonneg
  have hR : L ^ r = M := by
    dsimp only [L]
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      hZp.aestronglyMeasurable, ENNReal.toReal_ofReal hr₀.le]
    simp only [Real.norm_eq_abs]
    change (M ^ r⁻¹) ^ r = M
    rw [← Real.rpow_mul hM, inv_mul_cancel₀ hr₀.ne', Real.rpow_one]
  have hMoment : Integrable (fun ω => |Z ω| ^ r) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr₀.le] using
      hZp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hε (ε : ℝ) (hε₀ : 0 < ε) :
      (∫ ω, |P[Z | m₁] ω| ∂P) ≤ 6 * (L + ε) * (A + ε) ^ (1 - r⁻¹) := by
    let a := A + ε
    let b := L + ε
    have ha : 0 < a := add_pos_of_nonneg_of_pos hA₀ hε₀
    have hb : 0 < b := add_pos_of_nonneg_of_pos hL hε₀
    let C := b * a ^ (-r⁻¹)
    have hC : 0 < C := mul_pos hb (Real.rpow_pos_of_pos ha _)
    have hLe := integral_abs_condExp_le_cutoff h₁ h₂ hZ hz hMean hr hC hMoment
    rw [mul_div_assoc] at hLe
    have hFirst : a * C = b * a ^ (1 - r⁻¹) := calc
      _ = b * (a ^ (1 : ℝ) * a ^ (-r⁻¹)) := by rw [Real.rpow_one]; dsimp only [C]; ring
      _ = _ := by rw [← Real.rpow_add ha, sub_eq_add_neg]
    have hSecond : b ^ r / C ^ (r - 1) = b * a ^ (1 - r⁻¹) := by
      dsimp only [C]
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
        show -r⁻¹ * (r - 1) = -(1 - r⁻¹) by field_simp [hr₀.ne'],
        Real.rpow_neg ha.le, div_mul_eq_div_div_swap, div_inv_eq_mul, ← div_mul_eq_mul_div,
        ← Real.rpow_sub hb, sub_sub_cancel, Real.rpow_one]
    have h1 : 4 * alphaMixCoeff P m₁ m₂ * C ≤ 4 * a * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hA.trans (le_add_of_nonneg_right hε₀.le)) (by norm_num)) hC.le
    have h2 : M / C ^ (r - 1) ≤ b ^ r / C ^ (r - 1) := by
      rw [← hR]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hL (le_add_of_nonneg_right hε₀.le) hr₀.le) (Real.rpow_nonneg hC.le _)
    change (∫ ω, |P[Z | m₁] ω| ∂P) ≤ 6 * b * a ^ (1 - r⁻¹)
    linarith only [hLe, h1, h2, hFirst, hSecond]
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => L + (n : ℝ)⁻¹) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add hInv
  have ha : Tendsto (fun n : ℕ => A + (n : ℝ)⁻¹) atTop (𝓝 A) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := A)).add hInv
  have hp := (Real.continuousAt_rpow_const A (1 - r⁻¹) (.inr hθ)).tendsto.comp ha
  apply ge_of_tendsto ((hb.const_mul 6).mul hp)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact hε _ (inv_pos.mpr (Nat.cast_pos.mpr hn))

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 14.13. The bounded, moment, and conditional mean inequalities
for strongly mixing histories of a pair of scalar processes. -/
theorem theorem_14_13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℤ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hZ : ∀ t, Measurable (Z t)) (t : ℤ) (l : ℕ) :
    let Y := fun s ω => (X s ω, Z s ω)
    let A := alphaMix P Y l
    let x := X (t - l)
    let z := Z t
    (∀ C D : ℝ, (∀ᵐ ω ∂P, |x ω| ≤ C) → (∀ᵐ ω ∂P, |z ω| ≤ D) →
      |cov[x, z; P]| ≤ 4 * C * D * A) ∧
    (∀ r q : ℝ, 0 < r → 0 < q → r⁻¹ + q⁻¹ < 1 →
      MemLp x (ENNReal.ofReal r) P → MemLp z (ENNReal.ofReal q) P →
      |cov[x, z; P]| ≤ 8 * lpNorm x (ENNReal.ofReal r) P * lpNorm z (ENNReal.ofReal q) P *
        A ^ (1 - r⁻¹ - q⁻¹)) ∧
    (∀ r : ℝ, 1 ≤ r → (∫ ω, z ω ∂P) = 0 → MemLp z (ENNReal.ofReal r) P →
      (∫ ω, |(P[z | pastSigma Y (t - l)]) ω| ∂P) ≤
        6 * lpNorm z (ENNReal.ofReal r) P * A ^ (1 - r⁻¹)) := by
  intro Y A x z
  have hY (s : ℤ) : Measurable (Y s) := (hX s).prodMk (hZ s)
  have hx : Measurable[pastSigma Y (t - (l : ℤ))] x :=
    measurable_fst.comp (pastSigma_measurable (Y := Y) (show t - (l : ℤ) ≤ _ from le_rfl))
  have hz : Measurable[futureSigma Y t] z :=
    measurable_snd.comp (futureSigma_measurable (Y := Y) (show t ≤ t from le_rfl))
  have h₁ := pastSigma_le hY (t - (l : ℤ))
  have h₂ := futureSigma_le hY t
  have hα : alphaMixCoeff P (pastSigma Y (t - (l : ℤ))) (futureSigma Y t) ≤ A :=
    alphaMixCoeff_le_alphaMix (Y := Y) (t := t) (l := l) le_rfl le_rfl
  refine ⟨?_, ?_, fun r hr hMean hZp => integral_abs_condExp_le_mixing h₁ h₂ hz hMean hr hZp hα⟩
  · intro C D hC hD
    have hC₀ : 0 ≤ C := (abs_nonneg _).trans hC.exists.choose_spec
    have hD₀ : 0 ≤ D := (abs_nonneg _).trans hD.exists.choose_spec
    have h := abs_covariance_le_of_bounded h₁ h₂ hx hz hC hD
    refine h.trans ?_
    calc
      _ ≤ 4 * A * C * D := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα (by norm_num)) hC₀) hD₀
      _ = _ := by ring
  · intro r q hr hq hrq hxr hzq
    have hr₁ : 1 < r := (inv_lt_one₀ hr).mp (by linarith [inv_pos.mpr hq])
    have hq₁ : 1 < q := (inv_lt_one₀ hq).mp (by linarith [inv_pos.mpr hr])
    exact abs_covariance_le_alphaMix hY hx hz hr₁ hq₁ hrq hxr hzq

end Hansen_METRICS.Ch14
