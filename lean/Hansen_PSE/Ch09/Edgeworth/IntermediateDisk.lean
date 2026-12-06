import Hansen_PSE.Ch09.Edgeworth.DirectionalComplex
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. At the √n cutoff, cancellation of a centered
directional phase makes the complex perturbation on the intermediate
frequency band linear in the central frequency, with factor 1/n. -/
theorem edgeworth_clipped_directional_intermediate_disk
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {v f g : Ω → ℝ} (hv : Measurable v) (hf : Measurable f) (hg : Measurable g)
    (hv₀ : ∀ x, 0 ≤ v x) (h₂ : Integrable (fun x => (v x)^2) μ)
    (hI : Integrable g μ) (hMean : (∫ x, g x ∂μ) = 0)
    {R : ℝ} (hR : 0 ≤ R) (hfV : ∀ x, |f x| ≤ R*v x) (hgV : ∀ x, |g x| ≤ v x)
    {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let T := {x | v x ≤ Real.sqrt N}
    let a := T.indicator (fun x => (Real.sqrt N)⁻¹*f x)
    let b := T.indicator (fun x => (Real.sqrt N)⁻¹*g x)
    ‖(∫ x, exp (((a x : ℂ)+z*(b x : ℂ))*I) ∂μ) -
        (∫ x, exp ((a x : ℂ)*I) ∂μ)‖ ≤ (R+2)/N * ∫ x, (v x)^2 ∂μ := by
  intro T a b
  let s := (Real.sqrt N)⁻¹
  have hS : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hs : 0 ≤ s := inv_nonneg.2 hS.le
  have hT : MeasurableSet T := measurableSet_le hv measurable_const
  have ha : Measurable a := (hf.const_mul s).indicator hT
  have hb : Measurable b := (hg.const_mul s).indicator hT
  have hpa (x : Ω) : |a x| ≤ s*(R*v x) := by
    by_cases hx : x ∈ T
    · change |T.indicator (fun x => s*f x) x| ≤ _
      rw [indicator_of_mem hx,abs_mul,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hfV x) hs
    · change |T.indicator (fun x => s*f x) x| ≤ _
      rw [indicator_of_notMem hx, abs_zero]
      exact mul_nonneg hs (mul_nonneg hR (hv₀ x))
  have hpb (x : Ω) : |b x| ≤ s*v x := by
    by_cases hx : x ∈ T
    · change |T.indicator (fun x => s*g x) x| ≤ _
      rw [indicator_of_mem hx,abs_mul,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hgV x) hs
    · change |T.indicator (fun x => s*g x) x| ≤ _
      rw [indicator_of_notMem hx, abs_zero]
      exact mul_nonneg hs (hv₀ x)
  have hBnd (x : Ω) : |b x| ≤ 1 := by
    by_cases hx : x ∈ T
    · exact ((hpb x).trans (mul_le_mul_of_nonneg_left hx hs)).trans_eq (inv_mul_cancel₀ hS.ne')
    · simp only [b, indicator_of_notMem hx, abs_zero, zero_le_one]
  have hA (x : Ω) : |a x| ≤ R := by
    by_cases hx : x ∈ T
    · calc
        _ ≤ s*(R*v x) := hpa x
        _ ≤ R*(s*Real.sqrt N) := by
          rw [show s*(R*v x) = R*(s*v x) by ring]
          gcongr
          exact hx
        _ = _ := by rw [show s*Real.sqrt N=1 by exact inv_mul_cancel₀ hS.ne', mul_one]
    · simp only [a, indicator_of_notMem hx, abs_zero, hR]
  have haI : Integrable a μ := Integrable.of_bound ha.aestronglyMeasurable R
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hA x)
  let m := ∫ x, (v x)^2 ∂μ
  have hO (x : Ω) : |b x - s*g x| ≤ s^2*(v x)^2 := by
    by_cases hx : x ∈ T
    · change |T.indicator (fun x => s*g x) x - s*g x| ≤ _
      rw [indicator_of_mem hx,sub_self,abs_zero]
      positivity
    · have hlimit : Real.sqrt N ≤ v x := le_of_lt (lt_of_not_ge hx)
      have hOne : 1 ≤ s*v x := (inv_mul_cancel₀ hS.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hlimit hs)
      change |T.indicator (fun x => s*g x) x - s*g x| ≤ _
      rw [indicator_of_notMem hx, zero_sub, abs_neg, abs_mul, abs_of_nonneg hs]
      calc
        _ ≤ s*v x := mul_le_mul_of_nonneg_left (hgV x) hs
        _ ≤ (s*v x)^2 := by nlinarith
        _ = _ := by rw [mul_pow]
  have hbI : Integrable b μ := (hI.const_mul s).indicator hT
  have hMeanB : |∫ x, b x ∂μ| ≤ s^2*m := by
    have h := norm_integral_le_of_norm_le (f := fun x => b x - s*g x) (h₂.const_mul (s^2))
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hO x)
    rw [integral_sub hbI (hI.const_mul s), integral_const_mul, hMean, mul_zero, sub_zero,
      integral_const_mul, Real.norm_eq_abs] at h
    exact h
  have hMixPt (x : Ω) : |a x| * |b x| ≤ (R*s^2)*(v x)^2 := by
    have h := mul_le_mul (hpa x) (hpb x) (abs_nonneg _) (mul_nonneg hs (mul_nonneg hR (hv₀ x)))
    exact h.trans_eq (by ring)
  have hMixI : Integrable (fun x => |a x| * |b x|) μ :=
    (h₂.const_mul (R*s^2)).mono' (by fun_prop)
      (Eventually.of_forall fun x => by simpa using hMixPt x)
  have hMix : (∫ x, |a x| * |b x| ∂μ) ≤ (R*s^2)*m := by
    have h := integral_mono hMixI (h₂.const_mul (R*s^2)) hMixPt
    rwa [integral_const_mul] at h
  have hSqPt (x : Ω) : (b x)^2 ≤ s^2*(v x)^2 := by
    rw [← sq_abs (b x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpb x) _
  have hSqI : Integrable (fun x => (b x)^2) μ :=
    (h₂.const_mul (s^2)).mono' (by fun_prop)
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hSqPt x)
  have hSq : (∫ x, (b x)^2 ∂μ) ≤ s^2*m := by
    have h := integral_mono hSqI (h₂.const_mul (s^2)) hSqPt
    rwa [integral_const_mul] at h
  refine (edgeworth_directional_characteristic_disk_error_centered (μ := μ) ha hb haI
    (Eventually.of_forall hBnd) hz).trans ?_
  have hlim₁ := mul_le_mul (a := ‖z‖) (b := 1) (c := |∫ x, b x ∂μ|) hz hMeanB (abs_nonneg _) zero_le_one
  have hlim₂ := mul_le_mul (a := ‖z‖) (b := 1) (c := ∫ x, |a x| * |b x| ∂μ) hz hMix
    (integral_nonneg fun _ => by positivity) zero_le_one
  have hlim₃ := mul_le_mul (a := ‖z‖^2) (b := 1) (c := ∫ x, (b x)^2 ∂μ)
    (pow_le_one₀ (norm_nonneg _) hz) hSq (integral_nonneg fun _ => by positivity) zero_le_one
  refine (add_le_add (add_le_add hlim₁ hlim₂) hlim₃).trans_eq ?_
  have hSsq : s^2 = N⁻¹ := by dsimp [s]; rw [inv_pow, Real.sq_sqrt hN.le]
  rw [hSsq, div_eq_mul_inv]
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
