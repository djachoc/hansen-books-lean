import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section

open Filter MeasureTheory Complex VectorFourier
open scoped FourierTransform Topology RealInnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_norm_fourier_le_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℂ) (t : E) :
    ‖𝓕 f t‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul]
  exact le_rfl

/-- PSE Theorem 9.11.
The L¹ Fourier smoothing bound can consume only repeated directional
derivatives. This avoids converting Cauchy bounds on directional disks
to mixed derivative bounds by polarization. -/
theorem edgeworth_fourier_L1_bound_of_diagonal_derivatives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} {m : ℕ}
    (hm : Module.finrank ℝ E < m) (hf : ContDiff ℝ m f)
    (hfi : ∀ j : ℕ, j ≤ m → Integrable (iteratedFDeriv ℝ j f))
    {G : E → ℝ} (hG : Integrable G)
    (hdiag : ∀ u : E, ‖u‖ ≤ 1 → ∀ᵐ x ∂(volume : Measure E),
      ‖iteratedFDeriv ℝ m f x (fun _ => u)‖ ≤ G x) :
    let C := (2 : ℝ)^m * ∫ x : E, ((1 + ‖x‖)^m)⁻¹
    Integrable (𝓕 f) ∧ (∫ x, ‖𝓕 f x‖) ≤ C * ((∫ x, ‖f x‖) + ∫ x, G x) := by
  intro C
  let H := ∫ x, ‖f x‖
  let J := ∫ x, G x
  have hm0 : m ≠ 0 := (Nat.zero_lt_of_lt hm).ne'
  have hH : 0 ≤ H := integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg_of_ae ((hdiag 0 (by simp)).mono
    fun x hx => (norm_nonneg _).trans hx)
  have hF (t : E) : ‖𝓕 f t‖ ≤ H := edgeworth_norm_fourier_le_integral f t
  have hWd (t : E) : ‖t‖^m * ‖𝓕 f t‖ ≤ J := by
    by_cases ht : t = 0
    · simpa [ht, zero_pow hm0] using hJ
    have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht
    let v := ‖t‖⁻¹ • t
    have hV : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htn.le), inv_mul_cancel₀ htn.ne']
    have hInn : ⟪t,v⟫ = ‖t‖ := by
      dsimp only [v]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hEF :
        𝓕 (fun x => iteratedFDeriv ℝ m f x (fun _ => v)) t =
          fourierPowSMulRight (-innerSL ℝ) (𝓕 f) t m (fun _ => v) := by
      rw [← Real.fourier_continuousMultilinearMap_apply (hfi m le_rfl)]
      rw [Real.fourier_iteratedFDeriv hf (fun j hj => hfi j (by exact_mod_cast hj)) (by rfl)]
    have hN :
        ‖fourierPowSMulRight (-innerSL ℝ) (𝓕 f) t m (fun _ => v)‖ =
          (2 * Real.pi)^m * (‖t‖^m * ‖𝓕 f t‖) := by
      have hs : (innerSL ℝ t) v = ‖t‖ := hInn
      simp [fourierPowSMulRight_apply, hs, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    calc
      _ ≤ (2 * Real.pi)^m * (‖t‖^m * ‖𝓕 f t‖) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [Real.pi_gt_three]))
      _ = ‖𝓕 (fun x => iteratedFDeriv ℝ m f x (fun _ => v)) t‖ := by rw [hEF, hN]
      _ ≤ J := by
        rw [Real.fourier_eq]
        refine (norm_integral_le_of_norm_le hG) ?_
        simpa only [Circle.norm_smul] using hdiag v hV.le
  let W (x : E) := ((1 + ‖x‖)^m)⁻¹
  have hWi : Integrable W := by
    convert integrable_one_add_norm (μ := (volume : Measure E)) (r := (m : ℝ))
      (by exact_mod_cast hm) using 1
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hbound (t : E) : ‖𝓕 f t‖ ≤ (2 : ℝ)^m * (H+J) * W t := by
    have hpos : 0 < (1 + ‖t‖)^m := by positivity
    have htbound : (1 + ‖t‖)^m ≤ (2 : ℝ)^m * (1 + ‖t‖^m) := by
      rcases le_total ‖t‖ (1 : ℝ) with ht | ht
      · calc
          _ ≤ (2 : ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg t) m])
      · calc
          _ ≤ (2 * ‖t‖)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = (2 : ℝ)^m * ‖t‖^m := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    change _ ≤ _ * ((1 + ‖t‖)^m)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc
      _ ≤ ‖𝓕 f t‖ * ((2 : ℝ)^m * (1 + ‖t‖^m)) := mul_le_mul_of_nonneg_left htbound (norm_nonneg _)
      _ = (2 : ℝ)^m * (‖𝓕 f t‖ + ‖t‖^m * ‖𝓕 f t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hF t) (hWd t)) (by positivity)
  have hInt0 : Integrable f := by
    have h := hfi 0 (Nat.zero_le m)
    rwa [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.integrable_comp_iff] at h
  have h_meas : AEStronglyMeasurable (𝓕 f) :=
    (fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hInt0).aestronglyMeasurable
  have hI := hWi.const_mul ((2 : ℝ)^m * (H+J))
  have hIt : Integrable (𝓕 f) := hI.mono' h_meas (Eventually.of_forall hbound)
  refine ⟨hIt, ?_⟩
  calc
    _ ≤ ∫ x, (2 : ℝ)^m * (H+J) * W x := integral_mono hIt.norm hI hbound
    _ = _ := by rw [integral_const_mul]; dsimp [C,W,H,J]; ring


open Metric
private theorem edgeworth_iteratedDeriv_ofReal_line {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => g (s : ℂ)) = fun s : ℝ => iteratedDeriv k g (s : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext s
    have hd : Differentiable ℂ (iteratedDeriv k g) :=
      (hg.contDiff (n := ⊤)).differentiable_iteratedDeriv k (by simp)
    calc
      _ = deriv (iteratedDeriv k (fun s : ℝ => g (s : ℂ))) s := by rw [iteratedDeriv_succ]
      _ = deriv (fun s : ℝ => iteratedDeriv k g (s : ℂ)) s := by rw [ih]
      _ = deriv (iteratedDeriv k g) (s : ℂ) := ((hd (s : ℂ)).hasDerivAt.comp_ofReal).deriv
      _ = _ := by rw [iteratedDeriv_succ]

/-- PSE Theorem 9.11.
A bound for the holomorphic extension on a unit circle gives a bound for
the repeated real directional derivative of the Fourier residual. -/
theorem edgeworth_directional_iteratedFDeriv_le_cauchy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {g : ℂ → ℂ} {x v : E} {m : ℕ} (hf : ContDiff ℝ m f)
    (hg : Differentiable ℂ g) (hLine : ∀ s : ℝ, f (x + s • v) = g (s : ℂ))
    {C : ℝ} (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ C) :
    ‖iteratedFDeriv ℝ m f x (fun _ => v)‖ ≤ (m.factorial : ℝ) * C := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let f₀ : E → ℂ := fun y => f (x+y)
  have hf₀ : ContDiff ℝ m f₀ := hf.comp (contDiff_const.add contDiff_id)
  have hEq : iteratedDeriv m (f₀ ∘ L) 0 = iteratedFDeriv ℝ m f x (fun _ => v) := by
    rw [iteratedDeriv, L.iteratedFDeriv_comp_right hf₀ 0 (by rfl)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
      f₀, iteratedFDeriv_comp_add_left, add_zero]
    simp [L]
  have hF : f₀ ∘ L = fun s : ℝ => g (s : ℂ) := funext hLine
  rw [← hEq,hF,edgeworth_iteratedDeriv_ofReal_line hg]
  simp only [ofReal_zero]
  have hDisc : DiffContOnCl ℂ g (ball 0 1) := ⟨hg.differentiableOn, hg.continuous.continuousOn⟩
  have hC' (z : ℂ) (hz : z ∈ sphere 0 1) : ‖g z‖ ≤ C :=
    hC z (by simpa [Metric.mem_sphere, dist_zero_right] using hz)
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    m (by norm_num : (0 : ℝ) < 1) hDisc hC'

/-- PSE Theorem 9.11.
An integrable uniform disk bound on the complex directional Edgeworth
residual, together with its real-line L¹ bound, gives the same rate in
L¹ for the Fourier-inverted residual. -/
theorem edgeworth_inverse_fourier_L1_rate_from_complex_disks
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : ℕ → E → ℂ} {G : ℕ → E → ℝ} {m : ℕ}
    (hm : Module.finrank ℝ E < m) (hf : ∀ n, ContDiff ℝ m (f n))
    (hfi : ∀ n j : ℕ, j ≤ m → Integrable (iteratedFDeriv ℝ j (f n)))
    (hGi : ∀ n, Integrable (G n))
    (hExtend : ∀ (n : ℕ) (x v : E), ‖v‖ ≤ 1 →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        (∀ s : ℝ, f n (x + s • v) = g (s : ℂ)) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ G n x)
    (hF0 : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, ‖f n x‖) atTop (𝓝 0))
    (hG0 : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, G n x) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, ‖𝓕 (f n) x‖) atTop (𝓝 0) := by
  let C : ℝ := (2 : ℝ)^m * ∫ x : E, ((1 + ‖x‖)^m)⁻¹
  have hdiag (n : ℕ) (u : E) (hu : ‖u‖ ≤ 1) (x : E) :
      ‖iteratedFDeriv ℝ m (f n) x (fun _ => u)‖ ≤ (m.factorial : ℝ) * G n x := by
    obtain ⟨g, hg, hLine, hBd⟩ := hExtend n x u hu
    exact edgeworth_directional_iteratedFDeriv_le_cauchy (hf n) hg hLine hBd
  have hBound (n : ℕ) : (∫ x, ‖𝓕 (f n) x‖) ≤
      C * ((∫ x, ‖f n x‖) + (m.factorial : ℝ) * ∫ x, G n x) := by
    have h := (edgeworth_fourier_L1_bound_of_diagonal_derivatives hm (hf n) (hfi n)
      ((hGi n).const_mul (m.factorial : ℝ)) (fun u hu => Eventually.of_forall (hdiag n u hu))).2
    simpa only [C, integral_const_mul] using h
  have hUpper : Tendsto (fun n : ℕ =>
      C * ((n : ℝ) * (∫ x, ‖f n x‖) + (m.factorial : ℝ) * ((n : ℝ) * ∫ x, G n x))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hF0.add (hG0.const_mul (m.factorial : ℝ))).const_mul C
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ => norm_nonneg _))
    (fun n => ?_) hUpper
  calc
    _ ≤ (n : ℝ) * (C * ((∫ x, ‖f n x‖) + (m.factorial : ℝ) * ∫ x, G n x)) :=
      mul_le_mul_of_nonneg_left (hBound n) (Nat.cast_nonneg n)
    _ = _ := by ring


end Hansen_PSE.Ch09.SmoothEdgeworth
