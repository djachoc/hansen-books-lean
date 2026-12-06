import Hansen_METRICS.Ch16.PredictableForwardBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.IdentDistrib

/-! Square integrability of stationary martingale differences with an integrable transfer. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

private def clip (a x : ℝ) : ℝ := max (-a) (min a x)

private theorem clip_mem {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : clip a x ∈ Icc (-a) a :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_abs_le (a : ℝ) (ha : 0 ≤ a) (x : ℝ) : |clip a x| ≤ |x| := by
  unfold clip
  by_cases hx : x ≤ a
  · rw [min_eq_right hx]
    by_cases h : -a ≤ x
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h), abs_neg, abs_of_nonneg ha, abs_of_neg (by linarith)]
      linarith
  · rw [min_eq_left (le_of_not_ge hx), max_eq_right (by linarith), abs_of_nonneg ha,
      abs_of_pos (by linarith)]
    linarith

private theorem clip_eq_of_mem {a x : ℝ} (h : x ∈ Icc (-a) a) : clip a x = x := by
  unfold clip
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem continuous_clip (a : ℝ) : Continuous (clip a) :=
  continuous_const.max (continuous_const.min continuous_id)

private def clippedSquare (a x : ℝ) : ℝ := 2*x*clip a x - (clip a x)^2

private theorem clip_maximizes {a y : ℝ} (x : ℝ) (hy : y ∈ Icc (-a) a) :
    2*x*y-y^2 ≤ clippedSquare a x := by
  by_cases hx : x ∈ Icc (-a) a
  · unfold clippedSquare
    rw [clip_eq_of_mem hx]
    nlinarith only [sq_nonneg (x-y)]
  · by_cases hl : -a ≤ x
    · have hu : a ≤ x := le_of_not_ge fun hh => hx ⟨hl,hh⟩
      have hc : clip a x = a := by
        unfold clip
        rw [min_eq_left hu, max_eq_right (hy.1.trans hy.2)]
      rw [clippedSquare, hc]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (show 0 ≤ 2*x-a-y by linarith only [hu,hy.2])]
    · have hl' : x ≤ -a := le_of_not_ge hl
      have hc : clip a x = -a := by
        unfold clip
        rw [min_eq_right (hl'.trans (hy.1.trans hy.2)), max_eq_left hl']
      rw [clippedSquare, hc]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hy.1) (show 0 ≤ y-a-2*x by linarith only [hl',hy.1])]

private theorem clippedSquare_increment {a : ℝ} (ha : 0 ≤ a) (x z : ℝ) :
    clippedSquare a (x+z) - clippedSquare a z ≤ 2*x^2 + 2*|x*z| := by
  have h := clip_maximizes z (clip_mem ha (x+z))
  calc
    _ ≤ 2*x*clip a (x+z) := by unfold clippedSquare at *; linarith only [h]
    _ ≤ |2*x*clip a (x+z)| := le_abs_self _
    _ = 2 * |x| * |clip a (x+z)| := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    _ ≤ 2 * |x| * (|x| + |z|) := mul_le_mul_of_nonneg_left
      ((clip_abs_le a ha _).trans (abs_add_le _ _)) (by positivity)
    _ = _ := by rw [abs_mul]; nlinarith only [sq_abs x]

private theorem integrable_clip_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℝ} (ha : 0 ≤ a) {x f : Ω → ℝ}
    (hx : Measurable x) (hf : Integrable f P) :
    Integrable (fun ω => clip a (x ω) * f ω) P := by
  apply (hf.norm.const_mul a).mono'
    (((continuous_clip a).measurable.comp hx).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with ω
  change ‖clip a (x ω) * f ω‖ ≤ a * ‖f ω‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (clip_mem ha (x ω))) (abs_nonneg _)

private theorem integrable_clippedSquare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a : ℝ} (ha : 0 ≤ a) {x : Ω → ℝ}
    (hx : Measurable x) (hIx : Integrable x P) :
    Integrable (clippedSquare a ∘ x) P := by
  have hc := (continuous_clip a).measurable.comp hx
  have hci : Integrable (clip a ∘ x) P := by
    apply (integrable_const a).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun ω => abs_le.mpr (clip_mem ha (x ω))
  have h₁ := (integrable_clip_mul ha hx hIx).const_mul 2
  have h₂ := integrable_clip_mul ha hx hci
  convert h₁.sub h₂ using 1
  funext ω
  change 2*x ω*clip a (x ω)-(clip a (x ω))^2 =
    2 * (clip a (x ω) * x ω) - clip a (x ω)*clip a (x ω)
  ring

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 16.7. The stationary integrable transfer in a martingale
decomposition can have infinite second moment. Square integrability of
the increment and integrability of its product with the transfer still
give square integrability of the martingale difference. -/
theorem martingaleDifference_memLp_of_integrable_coboundary
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : MeasurableSpace Ω} (hF : F ≤ mΩ) {z G H : Ω → ℝ}
    (hz : @Measurable Ω ℝ mΩ _ z) (hz₂ : MemLp z 2 P)
    (hG : @Measurable Ω ℝ mΩ _ G) (hGI : Integrable G P)
    (hH : Measurable[F] H) (hGH : @IdentDistrib Ω Ω ℝ mΩ mΩ _ G H P P)
    (hzG : Integrable (z*G) P)
    (hd : P[(fun ω => z ω + G ω - H ω) | F] =ᵐ[P] 0) :
    MemLp (fun ω => z ω + G ω - H ω) 2 P := by
  let _ : MeasurableSpace Ω := mΩ
  let Y := z+G
  let d := fun ω => z ω + G ω - H ω
  let gap (n : ℕ) (ω : Ω) :=
    clippedSquare n (Y ω) - clippedSquare n (H ω) - 2*clip n (H ω)*d ω
  have hHm : @Measurable Ω ℝ mΩ _ H := hH.mono hF le_rfl
  have hYm : @Measurable Ω ℝ mΩ _ Y := hz.add hG
  have hdm : @Measurable Ω ℝ mΩ _ d := hYm.sub hHm
  have hHI : Integrable H P := hGH.integrable_iff.mp hGI
  have hYI : Integrable Y P := (hz₂.integrable one_le_two).add hGI
  have hdi : Integrable d P := hYI.sub hHI
  have hgapM (n : ℕ) : @Measurable Ω ℝ mΩ _ (gap n) :=
    (((measurable_const.mul hYm).mul ((continuous_clip n).measurable.comp hYm)).sub
      (((continuous_clip n).measurable.comp hYm).pow_const (2 : ℕ))).sub
      (((measurable_const.mul hHm).mul ((continuous_clip n).measurable.comp hHm)).sub
        (((continuous_clip n).measurable.comp hHm).pow_const (2 : ℕ))) |>.sub
      ((measurable_const.mul ((continuous_clip n).measurable.comp hHm)).mul hdm)
  have hgap (n : ℕ) (ω : Ω) : 0 ≤ gap n ω := by
    have h := clip_maximizes (Y ω) (clip_mem (Nat.cast_nonneg n) (H ω))
    change 0 ≤ clippedSquare n (Y ω) - clippedSquare n (H ω) - 2 * clip n (H ω) * (Y ω - H ω)
    unfold clippedSquare at h ⊢
    nlinarith only [h]
  let B := fun ω => 2*(z ω)^2 + 2*|z ω*G ω|
  have hBI : Integrable B P := (hz₂.integrable_sq.const_mul _).add (hzG.abs.const_mul _)
  have hgapI (n : ℕ) : Integrable (gap n) P := by
    have hA : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hTi : Integrable (fun ω => clip n (H ω)*d ω) P := integrable_clip_mul hA hHm hdi
    have hY' := integrable_clippedSquare hA hYm hYI
    have hH' := integrable_clippedSquare hA hHm hHI
    unfold gap
    refine (hY'.sub hH').sub ?_
    convert hTi.const_mul 2 using 1
    funext ω
    ring
  have hupper (n : ℕ) : (∫ ω, gap n ω ∂P) ≤ ∫ ω, B ω ∂P := by
    have hA : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hK : Measurable[F] (clip n ∘ H) := (continuous_clip n).measurable.comp hH
    have hTi : Integrable (fun ω => clip n (H ω)*d ω) P := integrable_clip_mul hA hHm hdi
    have hp := condExp_mul_of_stronglyMeasurable_left hK.stronglyMeasurable hTi hdi
    have hp' := integral_congr_ae (hp.trans (hd.mono fun ω hw => by
      change clip n (H ω) * P[d | F] ω = 0
      rw [hw, Pi.zero_apply, mul_zero]))
    rw [integral_condExp hF, integral_zero] at hp'
    have hY' := integrable_clippedSquare hA hYm hYI
    have hH' := integrable_clippedSquare hA hHm hHI
    have hG' := integrable_clippedSquare hA hG hGI
    have he : (∫ ω, clippedSquare n (G ω) ∂P) = ∫ ω, clippedSquare n (H ω) ∂P := by
      have hM : Measurable (clippedSquare n) :=
        ((measurable_const.mul measurable_id).mul (continuous_clip n).measurable).sub
          ((continuous_clip n).measurable.pow_const (2 : ℕ))
      exact (hGH.comp hM).integral_eq
    change (∫ ω, clip n (H ω)*d ω ∂P) = 0 at hp'
    have hEq : gap n = (clippedSquare n ∘ Y - clippedSquare n ∘ H) -
        (fun ω => 2*(clip n (H ω)*d ω)) := by
      funext ω
      dsimp [gap]
      ring
    have hR : (∫ ω, gap n ω ∂P) = ∫ ω, clippedSquare n (Y ω) - clippedSquare n (G ω) ∂P := by
      rw [hEq]
      change (∫ ω, (clippedSquare n ∘ Y - clippedSquare n ∘ H) ω -
        2*(clip n (H ω)*d ω) ∂P) = _
      rw [integral_sub (hY'.sub hH') (hTi.const_mul 2), integral_const_mul,
        hp', mul_zero, sub_zero]
      change (∫ ω, (clippedSquare n ∘ Y) ω - (clippedSquare n ∘ H) ω ∂P) = _
      rw [integral_sub hY' hH']
      change _ - (∫ ω, clippedSquare n (H ω) ∂P) =
        ∫ ω, (clippedSquare n ∘ Y) ω - (clippedSquare n ∘ G) ω ∂P
      rw [integral_sub hY' hG']
      exact congrArg (fun x => (∫ ω, clippedSquare n (Y ω) ∂P) - x) he.symm
    rw [hR]
    exact integral_mono (hY'.sub hG') hBI (fun ω => clippedSquare_increment hA (z ω) (G ω))
  have hb (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (gap n ω) ∂P ≤ ENNReal.ofReal (∫ ω, B ω ∂P) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal (hupper n)
    · exact hgapI n
    · exact Eventually.of_forall (hgap n)
  have he (ω : Ω) : ∀ᶠ n in atTop, gap n ω = (d ω)^2 := by
    obtain ⟨N,hN⟩ := exists_nat_gt (max |Y ω| |H ω|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN' : max |Y ω| |H ω| ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
    have hY' := abs_le.mp ((le_max_left _ _).trans hN')
    have hH' := abs_le.mp ((le_max_right _ _).trans hN')
    have hYc := clip_eq_of_mem (show Y ω ∈ Icc (-(n : ℝ)) n from hY')
    have hHc := clip_eq_of_mem (show H ω ∈ Icc (-(n : ℝ)) n from hH')
    unfold gap clippedSquare
    rw [hYc,hHc]
    dsimp [d,Y]
    ring
  have hl (ω : Ω) : liminf (fun n => ENNReal.ofReal (gap n ω)) atTop =
      ENNReal.ofReal ((d ω)^2) := by
    have hE : (fun n => ENNReal.ofReal (gap n ω)) =ᶠ[atTop] fun _ => ENNReal.ofReal ((d ω)^2) :=
      (he ω).mono fun n hn => congrArg ENNReal.ofReal hn
    rw [liminf_congr hE, liminf_const]
  have hL : ∫⁻ ω, ENNReal.ofReal ((d ω)^2) ∂P ≤
      ENNReal.ofReal (∫ ω, B ω ∂P) := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (gap n ω)) atTop ∂P := by simp_rw [hl]
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (gap n ω) ∂P) atTop :=
        lintegral_liminf_le (fun n => (hgapM n).ennreal_ofReal)
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently
  apply (memLp_two_iff_integrable_sq hdm.aestronglyMeasurable).mpr
  refine ⟨(hdm.pow_const (2 : ℕ)).aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖(d ω)^2‖ₑ ∂P < ⊤
  simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (d _))]
  exact hL.trans_lt ENNReal.ofReal_lt_top

end Hansen_METRICS.Ch16
