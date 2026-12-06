import Hansen_PSE.Ch09.Edgeworth.ComplexPhase
import Hansen_PSE.Ch09.Edgeworth.CramerTruncation
import Hansen_PSE.Ch09.Edgeworth.DirectionalComplex

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The clipped characteristic function stays strictly
below one on every unit complex directional disk across the Cramér band.
The bound uses only integrable first moments for the complex perturbation. -/
theorem edgeworth_actual_clipped_characteristic_high_frequency
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hI : Integrable (fun x : E => ‖x‖) μ) {d c : ℝ} (hc : c < 1)
    (hBand : ∀ w : E, d ≤ ‖w‖ → ‖charFun μ w‖ ≤ c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t v : E, d*Real.sqrt (n : ℝ) ≤ ‖t‖ → ‖v‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖edgeworthClippedDiskCharacteristic μ id n t v z‖ ≤ ρ := by
  let B := {w : E | d ≤ ‖w‖}
  obtain ⟨r,hr,hB⟩ := edgeworth_cramer_band_after_truncation (μ := μ) (B := B) hc hBand
  let s := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
  let U := ∫ x : E, ‖x‖ ∂μ
  let ρ := (1+max 0 r)/2
  have hr₁ : max 0 r < 1 := max_lt zero_lt_one hr
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := by dsimp [ρ]; linarith
  have hMargin : 0 < ρ-r := by dsimp [ρ]; linarith [le_max_right 0 r]
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hU : Tendsto (fun n : ℕ => 2*s n*U) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hs.const_mul (2 : ℝ)).mul_const U
  refine ⟨ρ,hρ,hρ₁,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hB, hU.eventually_le_const hMargin]
    with n hn hnf hδ
  intro t v ht hv z hz
  let Y := fun x : E => if ‖x‖ ≤ Real.sqrt (n : ℝ) then x else 0
  let a := fun x : E => s n * ⟪t,Y x⟫_ℝ
  let b := fun x : E => s n * ⟪v,Y x⟫_ℝ
  have hY : Measurable Y :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hi (w : E) : Measurable (fun x => ⟪w,Y x⟫_ℝ) :=
    ((continuous_const.inner continuous_id : Continuous (fun y : E => ⟪w,y⟫_ℝ)).measurable).comp hY
  have ha : Measurable a := (hi t).const_mul _
  have hb : Measurable b := (hi v).const_mul _
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hN
  have hs₀ : 0 ≤ s n := inv_nonneg.2 hS.le
  have hProj (x : E) : |b x| ≤ s n*‖Y x‖ := by
    dsimp [b]
    rw [abs_mul, abs_of_nonneg hs₀]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v (Y x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)) hs₀
  have hClip (x : E) : ‖Y x‖ ≤ Real.sqrt (n : ℝ) ∧ ‖Y x‖ ≤ ‖x‖ := by
    by_cases hx : ‖x‖ ≤ Real.sqrt (n : ℝ)
    · exact ⟨by simp [Y,hx], by simp [Y,hx]⟩
    · simp [Y,hx,hS.le]
  have hBnd (x : E) : |b x| ≤ 1 := calc
    _ ≤ s n*‖Y x‖ := hProj x
    _ ≤ s n*Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left (hClip x).1 hs₀
    _ = 1 := inv_mul_cancel₀ hS.ne'
  have hBnd' (x : E) : |b x| ≤ s n*‖x‖ :=
    (hProj x).trans (mul_le_mul_of_nonneg_left (hClip x).2 hs₀)
  have hJ : Integrable (fun x => |b x|) μ := by
    have hbAbs : Measurable (fun x => |b x|) := by fun_prop
    apply (hI.const_mul (s n)).mono' hbAbs.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hBnd' x
  have hFirst : (∫ x, |b x| ∂μ) ≤ s n*U := by
    change (∫ x, |b x| ∂μ) ≤ s n * ∫ x : E, ‖x‖ ∂μ
    rw [← integral_const_mul]
    exact integral_mono hJ (hI.const_mul _) hBnd'
  have hχ (z : ℂ) : edgeworthClippedDiskCharacteristic μ id n t v z =
      (∫ x, exp (((a x : ℂ) + z * (b x : ℂ)) * I) ∂μ) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp [edgeworthClippedDiskCharacteristic,edgeworthComplexPhase]
    by_cases hx : ‖x‖ ≤ Real.sqrt (n : ℝ)
    · rw [indicator_of_mem (show x ∈ {x : E | ‖x‖ ≤ Real.sqrt (n : ℝ)} from hx)]
      simp only [a,b,Y,s,ite_eq_left hx,Complex.ofReal_mul]
      congr 1
      ring
    · rw [indicator_of_notMem (show x ∉ {x : E | ‖x‖ ≤ Real.sqrt (n : ℝ)} from hx)]
      simp [a,b,Y,hx]
  have hReal : (∫ x, exp ((a x : ℂ)*I) ∂μ) =
      charFun (μ.map Y) ((s n) • t) := by
    let f : E → ℂ := fun y => exp ((⟪y,(s n) • t⟫_ℝ : ℂ) * I)
    have hf : Continuous f := by dsimp [f]; fun_prop
    rw [charFun_apply, integral_map hY.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp [f,a]
    rw [real_inner_smul_right, real_inner_comm (Y x) t]
  have hBand' : (s n) • t ∈ B := by
    change d ≤ ‖(s n) • t‖
    rw [norm_smul, Real.norm_of_nonneg hs₀]
    apply (le_div_iff₀ hS).2 at ht
    simpa [s, div_eq_mul_inv, mul_comm] using ht
  have hL := hnf ((s n) • t) hBand'
  change ‖charFun (μ.map Y) ((s n) • t)‖ ≤ r at hL
  rw [hχ z]
  have hDisk := edgeworth_directional_characteristic_disk_error (μ := μ) ha hb
    (Eventually.of_forall hBnd) hz
  calc
    _ ≤ ‖(∫ x, exp (((a x : ℂ)+z*(b x : ℂ))*I) ∂μ) -
          (∫ x, exp ((a x : ℂ)*I) ∂μ)‖ +
          ‖∫ x, exp ((a x : ℂ)*I) ∂μ‖ := norm_le_norm_sub_add _ _
    _ ≤ 2 * ‖z‖ * (∫ x, |b x| ∂μ) + r := add_le_add hDisk (by simpa only [hReal] using hL)
    _ ≤ 2*s n*U + r := by
      have hPos : 0 ≤ ∫ x, |b x| ∂μ := integral_nonneg fun _ => abs_nonneg _
      have hTwo : (2 : ℝ) * ‖z‖ ≤ 2 := by linarith
      rw [show 2*s n*U = 2*(s n*U) by ring]
      exact add_le_add ((mul_le_mul_of_nonneg_right hTwo hPos).trans
        (mul_le_mul_of_nonneg_left hFirst (by norm_num))) le_rfl
    _ ≤ ρ := by linarith

end Hansen_PSE.Ch09.SmoothEdgeworth
