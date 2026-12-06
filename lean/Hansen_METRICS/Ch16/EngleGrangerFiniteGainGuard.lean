import Hansen_METRICS.Ch16.ADFProbabilityTools

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A common population prediction-variance lower
bound and a negligible finite-filter variance approximation bound the
reciprocal of the positive finite-predictor gain in probability. -/
theorem engleGranger_finite_gain_inv_boundedInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F V C : ℕ → Ω → ℝ) {d : ℝ} (hd : 0 < d)
    (hF : ∀ n ω, 0 < F n ω) (hV : ∀ n ω, d ≤ V n ω)
    (hC : ADFBoundedInProb P C)
    (hE : TendstoInMeasure P (fun n ω => V n ω-(F n ω)^2*C n ω) atTop (fun _ => 0)) :
    ADFBoundedInProb P (fun n ω => (F n ω)⁻¹) := by
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := hC (ε/2) hε'
  refine ⟨1+(2/d)*(max M 1),?_⟩
  have hD := adf_tendstoInMeasure_zero_iff.mp hE (d/2) (by positivity) (ε/2) hε'
  filter_upwards [hM,hD] with n hMn hDn
  let U := {ω | M < |C n ω|}
  let E := {ω | d/2 ≤ |V n ω-(F n ω)^2*C n ω|}
  have hSub : {ω | 1+(2/d)*max M 1 < |(F n ω)⁻¹|} ⊆ U ∪ E := by
    intro ω hω
    by_contra hc
    have hu : |C n ω| ≤ M := le_of_not_gt fun h => hc (Or.inl h)
    have he : |V n ω-(F n ω)^2*C n ω| < d/2 := lt_of_not_ge fun h => hc (Or.inr h)
    have hh : d/2 ≤ (F n ω)^2*C n ω := by
      have h' := (le_abs_self (V n ω-(F n ω)^2*C n ω)).trans_lt he
      linarith only [h',hV n ω]
    have hInv : d/2*((F n ω)⁻¹)^2 ≤ C n ω := by
      apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos (hF n ω))).mp
      have hProd : (F n ω)^2*((F n ω)⁻¹)^2 = 1 := by
        rw [← mul_pow,mul_inv_cancel₀ (hF n ω).ne',one_pow]
      rw [mul_left_comm ((F n ω)^2) (d/2),hProd,mul_one]
      exact hh
    have hBound : ((F n ω)⁻¹)^2 ≤ (2/d)*max M 1 := by
      have hb := hInv.trans ((le_abs_self _).trans (hu.trans (le_max_left M 1)))
      apply (mul_le_mul_iff_of_pos_left (show 0 < d/2 by positivity)).mp
      have heq : (d/2)*((2/d)*max M 1) = max M 1 := by field_simp [hd.ne']
      rw [heq]
      exact hb
    change 1+(2/d)*max M 1 < |(F n ω)⁻¹| at hω
    rw [abs_inv,abs_of_pos (hF n ω)] at hω
    nlinarith only [hω,hBound,sq_nonneg ((F n ω)⁻¹-1),sq_nonneg ((F n ω)⁻¹)]
  calc
    _ ≤ P (U ∪ E) := measure_mono hSub
    _ ≤ P U + P E := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add hMn hDn
    _ = _ := by rw [← ENNReal.ofReal_add hε'.le hε'.le,add_halves]

end Hansen_METRICS.Ch16
