import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11.
If the dimension is smaller than the number of integrable derivatives,
Fourier inversion can be controlled in L¹ by the sum of the L¹ norms of
those derivatives. This gives the deterministic smoothing estimate needed
for the joint-density approximation. -/
theorem edgeworth_integral_fourier_norm_le_sum_derivatives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} {m : ℕ}
    (hm : Module.finrank ℝ E < m) (hf : ContDiff ℝ m f)
    (hfi : ∀ j : ℕ, j ≤ m → Integrable (iteratedFDeriv ℝ j f)) :
    let weight := fun x : E => ((1 + ‖x‖)^m)⁻¹
    let S := ∑ j ∈ Finset.range (m + 1), ∫ x, ‖iteratedFDeriv ℝ j f x‖
    Integrable (𝓕 f) ∧
      (∫ x, ‖𝓕 f x‖) ≤ (2 : ℝ)^m * (1 + 2^m) * (∫ x, weight x) * S := by
  intro weight S
  have hP : ∀ k j : ℕ, (k : ℕ∞) ≤ 0 → (j : ℕ∞) ≤ m →
      Integrable (fun x : E => ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖) := by
    intro k j hk hj
    have hk0 : k = 0 := by simpa using hk
    subst k
    simpa only [pow_zero, one_mul] using (hfi j (by exact_mod_cast hj)).norm
  have hPoly (x : E) : ‖x‖^m * ‖𝓕 f x‖ ≤ (2 : ℝ)^m * S := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le hf hP
      (k := 0) (n := m) (by rfl) (by rfl) x
    rw [Finset.sum_product] at h
    simpa [iteratedFDeriv_zero_apply, S] using h
  have hInt0 : Integrable f := by
    have h := hfi 0 (Nat.zero_le m)
    rwa [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.integrable_comp_iff] at h
  have hFmeas : AEStronglyMeasurable (𝓕 f) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hInt0).aestronglyMeasurable
  have hZero : (∫ x, ‖f x‖) ≤ S := by
    simpa [S, iteratedFDeriv_zero_apply] using
      (Finset.single_le_sum (f := fun j : ℕ => ∫ x, ‖iteratedFDeriv ℝ j f x‖)
        (fun j _ => integral_nonneg fun x => norm_nonneg _) (Finset.mem_range.2 (Nat.succ_pos m)))
  have hBasic (x : E) : ‖𝓕 f x‖ ≤ S := by
    apply le_trans _ hZero
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [Circle.norm_smul]
    exact le_rfl
  have hS : 0 ≤ S := (norm_nonneg (𝓕 f 0)).trans (hBasic 0)
  have hWeightInt : Integrable weight := by
    convert integrable_one_add_norm (μ := (volume : Measure E)) (r := (m : ℝ))
      (by exact_mod_cast hm) using 1
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hbound (x : E) : ‖𝓕 f x‖ ≤ (2 : ℝ)^m * (1 + 2^m) * S * weight x := by
    have hpos : 0 < (1 + ‖x‖)^m := by positivity
    change _ ≤ _ * ((1 + ‖x‖)^m)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hscalar : (1 + ‖x‖)^m ≤ (2 : ℝ)^m * (1 + ‖x‖^m) := by
      rcases le_total ‖x‖ (1 : ℝ) with h | h
      · calc
          _ ≤ (2 : ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) m])
      · calc
          _ ≤ (2 * ‖x‖)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = (2 : ℝ)^m * ‖x‖^m := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    calc
      _ ≤ ‖𝓕 f x‖ * ((2 : ℝ)^m * (1 + ‖x‖^m)) := mul_le_mul_of_nonneg_left hscalar (norm_nonneg _)
      _ = (2 : ℝ)^m * (‖𝓕 f x‖ + ‖x‖^m * ‖𝓕 f x‖) := by ring
      _ ≤ (2 : ℝ)^m * (S + (2 : ℝ)^m * S) :=
        mul_le_mul_of_nonneg_left (add_le_add (hBasic x) (hPoly x)) (by positivity)
      _ = _ := by ring
  have hW := hWeightInt.const_mul ((2 : ℝ)^m * (1 + 2^m) * S)
  have hF : Integrable (𝓕 f) := hW.mono' hFmeas (Filter.Eventually.of_forall hbound)
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ x, (2 : ℝ)^m * (1 + 2^m) * S * weight x := integral_mono hF.norm hW hbound
    _ = _ := by rw [integral_const_mul]; ring

/-- PSE Theorem 9.11.
An order (o(n^{-1})) bound in L¹ for finitely many derivatives of the
Fourier residual gives the same bound in L¹ for the inverted residual. -/
theorem edgeworth_inverse_fourier_L1_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : ℕ → E → ℂ} {m : ℕ}
    (hm : Module.finrank ℝ E < m) (hf : ∀ n, ContDiff ℝ m (f n))
    (hfi : ∀ n j : ℕ, j ≤ m → Integrable (iteratedFDeriv ℝ j (f n)))
    (hr : ∀ j : ℕ, j ≤ m →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, ‖iteratedFDeriv ℝ j (f n) x‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, ‖𝓕 (f n) x‖) atTop (𝓝 0) := by
  let S (n : ℕ) := ∑ j ∈ Finset.range (m+1), ∫ x, ‖iteratedFDeriv ℝ j (f n) x‖
  let C : ℝ := (2 : ℝ)^m * (1 + 2^m) * (∫ x : E, ((1 + ‖x‖)^m)⁻¹)
  have hS : Tendsto (fun n : ℕ => (n : ℝ) * S n) atTop (𝓝 0) := by
    simpa only [S, Finset.mul_sum, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (m+1)) (fun j hj => hr j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hBound : ∀ n : ℕ, (n : ℝ) * ∫ x, ‖𝓕 (f n) x‖ ≤ C * ((n : ℝ) * S n) := by
    intro n
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (edgeworth_integral_fourier_norm_le_sum_derivatives hm (hf n) (hfi n)).2 (Nat.cast_nonneg n)
  exact squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ => norm_nonneg _))
    hBound (by simpa only [mul_zero] using hS.const_mul C)

end Hansen_PSE.Ch09.SmoothEdgeworth
