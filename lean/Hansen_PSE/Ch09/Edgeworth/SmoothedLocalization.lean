import Hansen_PSE.Ch09.Edgeworth.GaussianEnvelope
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A uniform polynomial Gaussian bound for the
signed comparator and an o(n⁻¹) density error imply o(n⁻¹) tail mass for
the actual smoothed law on the logarithmic boundary window. -/
theorem edgeworth_smoothed_density_localization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f g : ℕ → E → ℝ) (hF : ∀ n, Integrable (f n) (volume : Measure E))
    (hF₀ : ∀ n, ∀ᵐ x ∂(volume : Measure E), 0 ≤ f n x)
    (hG : ∀ n, Integrable (g n) (volume : Measure E))
    {a C : ℝ} (ha : 0 < a) (_hC : 0 ≤ C) (p : ℕ)
    (hDom : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂(volume : Measure E),
      |g n t| ≤ C*((1+‖t‖)^p*Real.exp (-a*‖t‖^2)))
    (hDiff : Tendsto (fun n : ℕ => (n : ℝ)*∫ t, |f n t-g n t|) atTop (𝓝 0)) :
    let r := fun n : ℕ => Real.sqrt ((4/a)*Real.log ((n : ℝ)+1))
    Tendsto (fun n : ℕ => (n : ℝ)*
      ((volume : Measure E).withDensity (fun t => ENNReal.ofReal (f n t))).real
        {t : E | r n ≤ ‖t‖}) atTop (𝓝 0) := by
  intro r
  let S := fun n : ℕ => {t : E | r n ≤ ‖t‖}
  let P := fun t : E => (1+‖t‖)^p*Real.exp (-a*‖t‖^2)
  have hPI : Integrable P (volume : Measure E) :=
    edgeworth_integrable_polynomial_gaussian_radial (μ := (volume : Measure E)) ha p
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hPF (n : ℕ) :
      ((volume : Measure E).withDensity (fun t => ENNReal.ofReal (f n t))).real (S n) =
        ∫ t in S n, f n t := by
    have hPos : 0 ≤ᵐ[volume.restrict (S n)] f n := ae_restrict_of_ae (hF₀ n)
    rw [measureReal_def,withDensity_apply _ (hS n),
      ← ofReal_integral_eq_lintegral_ofReal (hF n).integrableOn hPos,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos)]
  have hTail : Tendsto (fun n : ℕ => (n : ℝ)*∫ t in S n, P t) atTop (𝓝 0) :=
    edgeworth_polynomial_gaussian_tail_rate (μ := (volume : Measure E)) ha p
  have hTail' : Tendsto (fun n : ℕ => C*((n : ℝ)*∫ t in S n, P t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTail.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) ?_ (by
      simpa only [add_zero] using hDiff.add hTail')
  filter_upwards [hDom] with n hDomn
  rw [hPF]
  have hR : Integrable (fun x => |f n x-g n x|) (volume : Measure E) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hF n).sub (hG n)).norm
  have hM : (∫ t in S n, f n t) ≤
      ∫ t in S n, |f n t-g n t|+C*P t := by
    apply integral_mono_ae (hF n).integrableOn (hR.add (hPI.const_mul C)).integrableOn
    apply ae_restrict_of_ae
    filter_upwards [hDomn] with t ht
    have h₁ := le_abs_self (f n t-g n t)
    have h₂ := le_abs_self (g n t)
    change f n t ≤ |f n t-g n t|+C*P t
    linarith
  have hRFull : (∫ t in S n, |f n t-g n t|) ≤ ∫ t, |f n t-g n t| :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => abs_nonneg _) hR
  have hSep := integral_add (μ := volume.restrict (S n)) hR.integrableOn
    (hPI.const_mul C).integrableOn
  rw [hSep,integral_const_mul] at hM
  have hUp := hM.trans (add_le_add hRFull le_rfl)
  have hUp' := mul_le_mul_of_nonneg_left hUp (Nat.cast_nonneg n)
  exact hUp'.trans_eq (by ring)

end Hansen_PSE.Ch09.SmoothEdgeworth
