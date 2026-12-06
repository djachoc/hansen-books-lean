import Hansen_PSE.Ch09.Edgeworth.GaussianEnvelope
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section

open MeasureTheory
open scoped Topology ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Every real Fréchet derivative of a Gaussian-damped temperate function
is integrable. In particular the multidimensional Fourier integration by
parts can be applied to its full derivatives. -/
theorem edgeworth_gaussian_temperate_integrable_derivatives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} (hf : f.HasTemperateGrowth)
    {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (iteratedFDeriv ℝ n (fun x => Real.exp (-b*‖x‖^2) • f x)) := by
  let q := fun x : E => -b*‖x‖^2
  let G := fun x : E => Real.exp (q x)
  have hq : q.HasTemperateGrowth := (Function.HasTemperateGrowth.const _).mul
    (Function.hasTemperateGrowth_norm_sq E)
  have hG : ContDiff ℝ ∞ G := Real.contDiff_exp.comp hq.1
  obtain ⟨k,C,hC,hQ⟩ := hq.norm_iteratedFDeriv_le_uniform n
  obtain ⟨p,U,hU,hF⟩ := hf.norm_iteratedFDeriv_le_uniform n
  have hGbd (j : ℕ) (hj : j ≤ n) (x : E) :
      ‖iteratedFDeriv ℝ j G x‖ ≤
        ((n.factorial : ℝ)*(1+C)^n) * (1+‖x‖)^(k*n) * Real.exp (-b*‖x‖^2) := by
    have hOuter (i : ℕ) (_hi : i ≤ j) : ‖iteratedFDeriv ℝ i Real.exp (q x)‖ ≤ G x := by
      have hExp (u : ℝ) : iteratedDeriv i Real.exp u = Real.exp u := by
        have h := congrFun (iteratedDeriv_exp_const_mul i (1 : ℝ)) u
        simpa only [one_mul, one_pow] using h
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hExp, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hInner (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ j) :
        ‖iteratedFDeriv ℝ i q x‖ ≤ ((1+C)*(1+‖x‖)^k)^i := by
      have h₁ : 1 ≤ (1+C)*(1+‖x‖)^k :=
        one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC) (one_le_pow₀ (by simp))
      calc
        _ ≤ C*(1+‖x‖)^k := hQ i (hi'.trans hj) x
        _ ≤ (1+C)*(1+‖x‖)^k :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
        _ ≤ _ := le_self_pow₀ h₁ (by omega)
    have h := norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1
      (by simp : (j : ℕ∞ω) ≤ ∞) x hOuter hInner
    have hCast : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
    have hCpow : (1+C)^j ≤ (1+C)^n := pow_le_pow_right₀ (le_add_of_nonneg_right hC) hj
    have hKpow : (1+‖x‖)^(k*j) ≤ (1+‖x‖)^(k*n) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.mul_le_mul_left _ hj)
    calc
      _ ≤ (j.factorial : ℝ)*G x*((1+C)*(1+‖x‖)^k)^j := h
      _ = (j.factorial : ℝ)*(1+C)^j*(1+‖x‖)^(k*j)*G x := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hCast hCpow (by positivity) (by positivity))
          hKpow (by positivity) (by positivity)) (Real.exp_nonneg _)
  let W := (n.factorial : ℝ)*(1+C)^n
  let Q := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(W*U)
  have hDom : Integrable (fun x : E => Q*((1+‖x‖)^(k*n+p)*Real.exp (-b*‖x‖^2))) :=
    (edgeworth_integrable_polynomial_gaussian_radial hb (k*n+p)).const_mul Q
  have hDiff : ContDiff ℝ ∞ (fun x => G x • f x) := hG.smul hf.1
  apply hDom.mono' ((hDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  have hProd := norm_iteratedFDeriv_smul_le hG hf.1 x (by simp : (n : ℕ∞ω) ≤ ∞)
  change ‖iteratedFDeriv ℝ n (fun x => G x • f x) x‖ ≤ _
  refine hProd.trans ?_
  dsimp [Q]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h₀ : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul (hGbd i hi' x) (hF (n-i) (Nat.sub_le _ _) x)
    (norm_nonneg _) (by positivity)
  calc
    _ ≤ (n.choose i : ℝ)*(W*(1+‖x‖)^(k*n)*Real.exp (-b*‖x‖^2) *
        (U*(1+‖x‖)^p)) := by
      simpa only [W,mul_assoc] using mul_le_mul_of_nonneg_left hh h₀
    _ = _ := by rw [pow_add]; ring

end Hansen_PSE.Ch09.SmoothEdgeworth
