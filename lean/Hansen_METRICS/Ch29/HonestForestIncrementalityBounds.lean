import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A nonnegative weight concentrated on a set of small mass has a large second moment
relative to its integrated weight on that set. -/
theorem forest_weight_second_moment {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (w : E → ℝ) (A : Set E)
    (hw : MemLp w 2 μ) (hw_nonneg : 0 ≤ᵐ[μ] w) :
    (∫ y in A, w y ∂μ)^2 ≤ μ.real A * ∫ y, w y ^ 2 ∂μ := by
  have hwA : MemLp w 2 (μ.restrict A) := hw.restrict A
  have hwA_nonneg : 0 ≤ᵐ[μ.restrict A] w :=
    ae_restrict_of_ae hw_nonneg
  have hconst : MemLp (fun _ : E => (1 : ℝ)) 2 (μ.restrict A) := memLp_const _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict A)
    Real.HolderConjugate.two_two hwA_nonneg (ae_of_all _ fun _ => zero_le_one)
    (by simpa using hwA) (by simpa using hconst)
  simp only [mul_one, Real.rpow_two, one_pow,
    integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, ← Real.sqrt_eq_rpow] at hholder
  have hL : 0 ≤ ∫ y in A, w y ∂μ := integral_nonneg_of_ae hwA_nonneg
  have hR : 0 ≤ ∫ y in A, w y ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hA : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  have hs := pow_le_pow_left₀ hL hholder (2 : ℕ)
  rw [mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hA, mul_comm] at hs
  apply hs.trans (mul_le_mul_of_nonneg_left _ hA)
  exact setIntegral_le_integral (hw.integrable_sq) (ae_of_all _ fun y => sq_nonneg (w y))

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A first projection of the form b(X) + w(X) e has a second moment bounded below
using the weight it puts on any region with a uniform conditional variance bound. -/
theorem forest_projection_second_moment {E : Type*} {m mΩ : MeasurableSpace E} (hm : m ≤ mΩ)
    (μ : Measure E) [IsFiniteMeasure μ] (w b e v : E → ℝ) (A : Set E)
    {c : ℝ} (hc : 0 ≤ c)
    (hw : StronglyMeasurable[m] w) (hb : StronglyMeasurable[m] b)
    (hw₂ : MemLp w 2 μ) (hb₂ : MemLp b 2 μ) (he₂ : MemLp e 2 μ)
    (hwe₂ : MemLp (w * e) 2 μ) (hw₀ : 0 ≤ᵐ[μ] w)
    (hcond : μ[e | m] =ᵐ[μ] 0) (hvar : μ[e ^ 2 | m] =ᵐ[μ] v)
    (hv : ∀ᵐ z ∂μ.restrict A, c ≤ v z) :
    c * (∫ y in A, w y ∂μ)^2 ≤ μ.real A * ∫ y, (b y + w y * e y)^2 ∂μ := by
  let : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hwe : Integrable (w * e) μ := hwe₂.integrable one_le_two
  have hwezero : μ[w * e | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hw hwe (he₂.integrable one_le_two),
      hcond] with z hz hez
    simp [hz, hez]
  have hBi : Integrable (b * (w * e)) μ := hb₂.integrable_mul hwe₂
  have hB : ∫ y, (b * (w * e)) y ∂μ = 0 := by
    rw [← integral_condExp hm]
    calc
      _ = ∫ y, b y * μ[w * e | m] y ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hb hBi hwe)
      _ = ∫ _ : E, (0 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [hwezero] with z hz
        simp [hz])
      _ = 0 := integral_zero _ _
  have hsq : Integrable (w ^ 2 * e ^ 2) μ := by
    convert hwe₂.integrable_sq using 1
    ext y
    simp [mul_pow]
  have hvdef : μ[w ^ 2 * e ^ 2 | m] =ᵐ[μ] w ^ 2 * v :=
    (condExp_mul_of_stronglyMeasurable_left (hw.pow 2) hsq he₂.integrable_sq).trans (by
      filter_upwards [hvar] with y hy
      simp [hy])
  have hvint : Integrable (w ^ 2 * v) μ := integrable_condExp.congr hvdef
  have hvnonneg : 0 ≤ᵐ[μ] (w ^ 2 * v) :=
    (condExp_nonneg (ae_of_all _ fun y => mul_nonneg (sq_nonneg (w y)) (sq_nonneg (e y)))).trans_eq hvdef
  have hlocal : c * (∫ y in A, w y ^ 2 ∂μ) ≤ ∫ y, (w ^ 2 * e ^ 2) y ∂μ := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ y in A, (w ^ 2 * v) y ∂μ :=
        integral_mono_ae (hw₂.integrable_sq.restrict.const_mul _) hvint.restrict (by
          filter_upwards [hv] with y hy
          exact mul_le_mul_of_nonneg_right hy (sq_nonneg _) |>.trans_eq (mul_comm _ _))
      _ ≤ ∫ y, (w ^ 2 * v) y ∂μ := setIntegral_le_integral hvint hvnonneg
      _ = ∫ y, μ[w ^ 2 * e ^ 2 | m] y ∂μ := integral_congr_ae hvdef.symm
      _ = _ := integral_condExp hm
  have hgl : ∫ y, (w ^ 2 * e ^ 2) y ∂μ ≤ ∫ y, (b y + w y * e y) ^ 2 ∂μ := by
    have heq (y : E) : (b y + w y * e y)^2 =
        b y ^ 2 + 2 * (b * (w * e)) y + (w ^ 2 * e ^ 2) y := by
      simp only [Pi.mul_apply, Pi.pow_apply]
      ring
    simp_rw [heq]
    have hLeft := integral_add (hb₂.integrable_sq.add (hBi.const_mul 2)) hsq
    have hInner := integral_add hb₂.integrable_sq (hBi.const_mul 2)
    simp only [Pi.add_apply] at hLeft hInner
    rw [hLeft, hInner, integral_const_mul, hB, mul_zero, add_zero]
    exact le_add_of_nonneg_left (integral_nonneg fun y => sq_nonneg (b y))
  have hC := forest_weight_second_moment (μ.restrict A) w Set.univ (hw₂.restrict A)
    (ae_restrict_of_ae hw₀)
  simp only [Measure.restrict_univ, Measure.real, Measure.restrict_apply_univ] at hC
  calc
    _ ≤ c * (μ.real A * ∫ y in A, w y ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hC hc
    _ = μ.real A * (c * ∫ y in A, w y ^ 2 ∂μ) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlocal.trans hgl) ENNReal.toReal_nonneg

end Hansen_METRICS.Ch29
