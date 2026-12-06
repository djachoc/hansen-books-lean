import Hansen_PSE.Ch09.Edgeworth.ComplexGaussianFactor
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Nat.Factorial.Basic

noncomputable section

open Complex MeasureTheory Filter
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The second through fourth complex phase moments
fit one scale bound that is uniform over the unit directional disk. -/
theorem edgeworth_complex_directional_moment_bound
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (X : Ω → E) (hX : Measurable X)
    (hI : ∀ j ≤ 4, Integrable (fun x => ‖X x‖^j) μ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (t v : E), ‖v‖ ≤ 1 → ∀ (z : ℂ), ‖z‖ ≤ 1 →
      ∀ (s : ℝ), 0 ≤ s → ∀ j ≤ 4,
      let P : Ω → ℂ := fun x => ((⟪t,X x⟫_ℝ : ℂ) + z * (⟪v,X x⟫_ℝ : ℂ)) * I
      Integrable (fun x => ((s : ℂ)*P x)^j / (j.factorial : ℂ)) μ ∧
      ‖∫ x, ((s : ℂ)*P x)^j / (j.factorial : ℂ) ∂μ‖ ≤ D*(s*(1+‖t‖))^j := by
  let m := fun j : ℕ => ∫ x, ‖X x‖^j ∂μ
  let D := 1 + ∑ j ∈ Finset.range 5, m j
  have hm (j : ℕ) : 0 ≤ m j := integral_nonneg fun _ => by positivity
  refine ⟨D, (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hm j)), ?_⟩
  intro t v hv z hz s hs j hj P
  have hInner (w : E) : Measurable (fun x => ⟪w,X x⟫_ℝ) :=
    ((continuous_const.inner continuous_id : Continuous (fun y : E => ⟪w,y⟫_ℝ)).measurable).comp hX
  have ht := hInner t
  have hv' := hInner v
  have hM : Measurable P := by dsimp [P]; fun_prop
  have hZ (x : Ω) : ‖P x‖ ≤ (1+‖t‖)*‖X x‖ :=
    (edgeworth_complex_projection_phase_bounds (X x) t v hv hz).2
  have hbound (x : Ω) :
      ‖((s : ℂ)*P x)^j / (j.factorial : ℂ)‖ ≤ (s*(1+‖t‖))^j*‖X x‖^j := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
      Complex.norm_natCast]
    have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    calc
      _ ≤ (s*‖P x‖)^j := div_le_self (by positivity) hfac
      _ ≤ (s*((1+‖t‖)*‖X x‖))^j :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hZ x) hs) _
      _ = _ := by rw [← mul_assoc, mul_pow]
  have hUpperI := (hI j hj).const_mul ((s*(1+‖t‖))^j)
  have hf : Integrable (fun x => ((s : ℂ)*P x)^j / (j.factorial : ℂ)) μ :=
    hUpperI.mono' (by fun_prop) (Eventually.of_forall hbound)
  refine ⟨hf, (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono hf.norm hUpperI hbound).trans ?_
  rw [integral_const_mul]
  have hjs : j ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
  have hjD : m j ≤ D := (Finset.single_le_sum (fun i _ => hm i) hjs).trans
    (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_left hjD (by positivity)).trans_eq (mul_comm _ _)

end Hansen_PSE.Ch09.SmoothEdgeworth
