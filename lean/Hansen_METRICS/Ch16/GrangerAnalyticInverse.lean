import Hansen_METRICS.Ch16.GrangerAnalyticRadius
import Hansen_METRICS.Ch14.WienerAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter MeasureTheory Finset
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 16.17. Wiener inversion after rescaling the disk. The coefficients retain their
absolute summability at the larger radius and invert the time-domain convolution. -/
theorem granger_wiener_on_radius {m : ℕ} (ρ : ℝ) (hρ : 1 < ρ)
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hA : Summable (fun n => ρ^n * ‖A n‖))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ ρ → IsUnit (grangerEval A z).det) :
    ∃ C : ℕ → Matrix (Fin m) (Fin m) ℝ,
      Summable (fun n => ρ^n * ‖C n‖) ∧
      (∀ n, ∑ p ∈ antidiagonal n, C p.1 * A p.2 = if n = 0 then 1 else 0) ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → grangerEval C z = (grangerEval A z)⁻¹) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  let As := fun n => ρ^n • A n
  have hAs : Summable (fun n => ‖As n‖) := by
    simpa only [As, norm_smul, norm_pow, Real.norm_of_nonneg hρ₀.le] using hA
  have hInvs : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (grangerEval As z).det := by
    intro z hz
    rw [granger_eval_scale]
    apply hInv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le]
    exact mul_le_of_le_one_right hρ₀.le hz
  obtain ⟨Cs,hCs,hInvCoeff,_,hDisk⟩ :=
    Ch14.exists_weighted_real_matrix_causal_inverse 0 As
      (fun i j => by simpa only [pow_zero, one_mul] using granger_entry_abs_summable hAs i j) hInvs
  have hCsabs : Summable (fun n => ‖Cs n‖) :=
    granger_abs_summable_of_entries (fun i j => by simpa only [pow_zero, one_mul] using hCs i j)
  let C := fun n => (ρ^n)⁻¹ • Cs n
  have hc (n : ℕ) : ρ^n • C n = Cs n := by
    simp only [C, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hρ₀.ne'), one_smul]
  have hca : Summable (fun n => ρ^n * ‖C n‖) := by
    refine hCsabs.congr fun n => ?_
    calc
      ‖Cs n‖ = ‖ρ^n • C n‖ := congrArg norm (hc n).symm
      _ = _ := by rw [norm_smul, norm_pow, Real.norm_of_nonneg hρ₀.le]
  refine ⟨C,hca,?_,?_⟩
  · have hCoeff (n : ℕ) : ∑ p ∈ antidiagonal n, Cs p.1 * As p.2 = if n = 0 then 1 else 0 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) (PowerSeries ℝ) =>
        PowerSeries.coeff n (M i j)) hInvCoeff
      simp only [Matrix.mul_apply, map_sum, Matrix.of_apply, PowerSeries.coeff_mul,
        PowerSeries.coeff_mk] at h
      have hRhs : PowerSeries.coeff n ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) i j) =
          (if n = 0 then (1 : Matrix (Fin m) (Fin m) ℝ) else 0) i j := by
        by_cases hn : n = 0 <;> by_cases hij : i = j <;>
          simp [Matrix.one_apply, PowerSeries.coeff_one, hn, hij]
      rw [hRhs, Finset.sum_comm] at h
      simpa only [Matrix.sum_apply, Matrix.mul_apply] using h
    intro n
    have hsum : (∑ p ∈ antidiagonal n, C p.1 * A p.2) =
        (ρ^n)⁻¹ • ∑ p ∈ antidiagonal n, Cs p.1 * As p.2 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h := mem_antidiagonal.mp hp
      simp only [C, As, Matrix.mul_smul, smul_mul_assoc, smul_smul]
      have hs : (ρ^p.1)⁻¹ = (ρ^n)⁻¹ * ρ^p.2 := by
        rw [← h, pow_add]
        field_simp [pow_ne_zero _ hρ₀.ne']
      rw [hs]
    rw [hsum, hCoeff]
    by_cases hn : n = 0 <;> simp [hn]
  · intro z hz
    let w := z / (ρ : ℂ)
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ₀.le, div_le_iff₀ hρ₀, one_mul]
      exact hz
    have hz' : (ρ : ℂ) * w = z := by
      dsimp only [w]
      have hn : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ₀.ne'
      field_simp
    have h := hDisk w hw
    change grangerEval Cs w = (grangerEval As w)⁻¹ at h
    rw [← show (fun n => ρ^n • C n) = Cs from funext hc, granger_eval_scale,
      granger_eval_scale, hz'] at h
    exact h

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.17. Apply the coefficient convolution inverse in the vector L² space. -/
theorem granger_apply_convolution_inverse {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {C A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hC : Summable (fun n => ‖C n‖)) (hA : Summable (fun n => ‖A n‖))
    (hCoeff : ∀ n, ∑ p ∈ antidiagonal n, C p.1 * A p.2 = if n = 0 then 1 else 0)
    (e V : ℤ → TimeSeriesL2 P m) {D : ℝ} (_hD : 0 ≤ D) (he : ∀ t, ‖e t‖ ≤ D)
    (hRep : ∀ t : ℤ, HasSum (fun n : ℕ => woldApply (A n) (e (t-n))) (V t))
    (t : ℤ) :
    HasSum (fun n : ℕ => woldApply (C n) (V (t-n))) (e t) := by
  let f := fun p : ℕ × ℕ => woldApply (C p.1 * A p.2) (e (t-(p.1 : ℤ)-(p.2 : ℤ)))
  have hN : Summable (fun p => ‖f p‖) := by
    have h := (hC.mul_of_nonneg hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right D
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    have hBound := granger_wold_norm (C p.1 * A p.2) (e (t-(p.1 : ℤ)-(p.2 : ℤ)))
    exact hBound.trans (mul_le_mul (norm_mul_le _ _) (he _) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hRow (k : ℕ) : HasSum (fun n => f (k,n)) (woldApply (C k) (V (t-k))) := by
    have h := (hRep (t-k)).mapL (grangerWoldCLM (P := P) (C k))
    change HasSum (fun n : ℕ => woldApply (C k) (woldApply (A n) (e (t-k-n))))
      (woldApply (C k) (V (t-k))) at h
    simpa only [f, granger_wold_mul] using h
  have hOuter := hN.of_norm.hasSum.prod_fiberwise hRow
  let κ := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ)
  have hκ : Summable (fun p => f (κ p)) := κ.summable_iff.mpr hN.of_norm
  have hTotal : (∑' p, f p) = e t := by
    rw [← κ.tsum_eq f, hκ.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    have hInside (n : ℕ) :
        (∑' p : ↥(antidiagonal n), f (κ ⟨n,p⟩)) = if n = 0 then e t else 0 := by
      rw [tsum_fintype]
      change (∑ p : ↥(antidiagonal n), f (p : ℕ × ℕ)) = _
      rw [Finset.sum_coe_sort]
      calc
        _ = ∑ p ∈ antidiagonal n, woldApply (C p.1 * A p.2) (e (t-n)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hn := Finset.mem_antidiagonal.mp hp
          simp only [f, show t - (p.1 : ℤ) - (p.2 : ℤ) = t - (n : ℤ) by omega]
        _ = woldApply (∑ p ∈ antidiagonal n, C p.1 * A p.2) (e (t-n)) := by
          exact (map_sum (grangerWoldCoefficientCLM (e (t-n))) _ _).symm
        _ = _ := by
          rw [hCoeff]
          by_cases hn : n = 0
          · subst n
            simp [granger_wold_one]
          · simp [hn, granger_wold_zero]
    simp_rw [hInside]
    exact (granger_sum_current (e t)).tsum_eq
  rwa [hTotal] at hOuter

end Hansen_METRICS.Ch16
