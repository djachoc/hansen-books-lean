import Hansen_PSE.Ch09.Edgeworth.CDFLipschitz
import Hansen_PSE.Ch09.Edgeworth.GaussianEnvelope

noncomputable section

open Polynomial ProbabilityTheory MeasureTheory Filter Set
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A polynomial times the standard Gaussian density has a pure
Gaussian envelope at a slightly slower exponential rate. -/
theorem edgeworth_gaussian_weight_exponential_envelope (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |p.eval x*gaussianPDFReal 0 1 x| ≤ C*Real.exp (-(x^2/4)) := by
  let s := Real.sqrt 2
  let q := p.comp (Polynomial.C s*Polynomial.X)
  obtain ⟨C,hC,hB⟩ := edgeworth_polynomial_gaussian_uniform_bound q
  refine ⟨C,hC,fun x => ?_⟩
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsSq : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : q.eval (x/s) = p.eval x := by
    simp only [q,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    congr 1
    field_simp [hs.ne']
  have hPDF (t : ℝ) : gaussianPDFReal 0 1 t =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(t^2/2)) := by simp [gaussianPDFReal,neg_div]
  have hQ : (x/s)^2/2 = x^2/4 := by
    rw [div_pow,hsSq]
    ring
  have hφ : gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 (x/s)*Real.exp (-(x^2/4)) := by
    rw [hPDF,hPDF,hQ,mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [hφ, ← mul_assoc,abs_mul,abs_of_nonneg (Real.exp_nonneg _),← he]
  exact mul_le_mul_of_nonneg_right (hB (x/s)) (Real.exp_nonneg _)

/-- PSE Theorem 9.11. Uniform left and right tail bounds for the signed scalar Edgeworth
comparator outside the logarithmic window. -/
theorem edgeworth_cdf_comparator_log_window_tails (p₁ p₂ : Polynomial ℝ) :
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto (fun n : ℕ => (n : ℝ)*e n) atTop (𝓝 0) ∧
      ∀ (n : ℕ) (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 →
        let F := fun x => cdf (gaussianReal 0 1) x +
          a*p₁.eval x*gaussianPDFReal 0 1 x + b*p₂.eval x*gaussianPDFReal 0 1 x
        (∀ x ≤ -R n, |F x| ≤ e n) ∧ (∀ x ≥ R n, |F x-1| ≤ e n) := by
  intro R
  let S := fun n : ℕ => {z : ℝ | R n ≤ ‖z‖}
  let g := gaussianPDFReal 0 1
  obtain ⟨C₁,hC₁,h₁⟩ := edgeworth_gaussian_weight_exponential_envelope p₁
  obtain ⟨C₂,hC₂,h₂⟩ := edgeworth_gaussian_weight_exponential_envelope p₂
  let e := fun n => (∫ z in S n, g z) + (C₁+C₂)*Real.exp (-(R n)^2/4)
  have hg₀ : ∀ x, 0 ≤ g x := gaussianPDFReal_nonneg _ _
  have hg : Integrable g := by
    simpa only [g,Polynomial.eval_one,one_mul] using
      (edgeworth_polynomial_stdGaussian_envelope (1 : Polynomial ℝ)).1
  have hTail := edgeworth_polynomial_gaussian_tail_rate (E := ℝ)
    (μ := volume) (show 0 < (1/2 : ℝ) by norm_num) 0
  have hP (x : ℝ) : g x =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ)*‖x‖^2) := by
    have h : g x = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2/2)) := by
      simp [g,gaussianPDFReal,neg_div]
    rw [h,Real.norm_eq_abs,sq_abs,show -(x^2/2) = -(1/2 : ℝ)*x^2 by ring]
  have hInt : Tendsto (fun n : ℕ => (n : ℝ)*∫ z in S n, g z) atTop (𝓝 0) := by
    dsimp only at hTail
    rw [show (4 : ℝ)/(1/2) = 8 by norm_num] at hTail
    simp only [pow_zero,one_mul] at hTail
    have h := hTail.const_mul (Real.sqrt (2*Real.pi))⁻¹
    simp only [mul_zero] at h
    convert h using 1
    funext n
    simp_rw [hP,integral_const_mul]
    ring
  have hE (n : ℕ) : Real.exp (-(R n)^2/4) = (((n : ℝ)+1)⁻¹)^2 := by
    have hn : 0 ≤ Real.log ((n : ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
    dsimp [R]
    rw [Real.sq_sqrt (by positivity),show -(8*Real.log ((n : ℝ)+1))/4 =
      -(2*Real.log ((n : ℝ)+1)) by ring,Real.exp_neg,two_mul,Real.exp_add,
      Real.exp_log (by positivity),← pow_two,inv_pow]
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hInv' : Tendsto (fun n : ℕ => (n : ℝ)*(((n : ℝ)+1)⁻¹)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hInv
    apply Eventually.of_forall
    intro n
    have hh : 0 < (n : ℝ)+1 := by positivity
    field_simp [hh.ne']
    linarith
  have hRate : Tendsto (fun n : ℕ => (n : ℝ)*e n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)*(∫ z in S n, g z) +
        (C₁+C₂)*((n : ℝ)*(((n : ℝ)+1)⁻¹)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using hInt.add (hInv'.const_mul (C₁+C₂))
    convert h using 1
    funext n
    dsimp [e]
    rw [hE]
    ring
  refine ⟨e,fun n => add_nonneg (integral_nonneg hg₀) (by positivity),hRate,?_⟩
  intro n a b ha hb F
  have hCorrections (x : ℝ) (hx : R n ≤ |x|) (p : Polynomial ℝ) {B c : ℝ}
      (hB : 0 ≤ B) (hc : |c| ≤ 1)
      (hBd : ∀ x, |p.eval x*g x| ≤ B*Real.exp (-(x^2/4))) :
      |c*p.eval x*g x| ≤ B*Real.exp (-(R n)^2/4) := by
    rw [mul_assoc,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ((hBd x).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.2
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rw [sq_abs] at hSq
    linarith
  have hS : MeasurableSet (S n) := measurableSet_le measurable_const measurable_norm
  have hCDF₀ (x : ℝ) (hx : x ≤ -R n) :
      |cdf (gaussianReal 0 1) x| ≤ ∫ z in S n, g z := by
    rw [edgeworth_gaussian_cdf_as_integral,abs_of_nonneg (integral_nonneg hg₀)]
    apply setIntegral_mono_set hg.integrableOn (ae_restrict_of_ae (Eventually.of_forall hg₀))
    apply Eventually.of_forall
    intro z hz
    change z ≤ x at hz
    change R n ≤ ‖z‖
    rw [Real.norm_eq_abs]
    exact (by linarith : R n ≤ -z).trans (neg_le_abs z)
  have hCDF₁ (x : ℝ) (hx : R n ≤ x) :
      |cdf (gaussianReal 0 1) x-1| ≤ ∫ z in S n, g z := by
    rw [edgeworth_gaussian_cdf_as_integral]
    have hUnit : (∫ z : ℝ, g z) = 1 := integral_gaussianPDFReal_eq_one 0 (by norm_num)
    have hsum := integral_add_compl (s := Iic x) measurableSet_Iic hg
    rw [hUnit] at hsum
    rw [show (∫ t in Iic x, g t)-1 = -(∫ t in (Iic x)ᶜ, g t) by linarith,
      abs_neg,abs_of_nonneg (integral_nonneg hg₀)]
    apply setIntegral_mono_set hg.integrableOn (ae_restrict_of_ae (Eventually.of_forall hg₀))
    apply Eventually.of_forall
    intro z hz
    have hz' : x < z := lt_of_not_ge hz
    change R n ≤ ‖z‖
    rw [Real.norm_eq_abs]
    exact (hx.trans hz'.le).trans (le_abs_self z)
  constructor
  · intro x hx
    have hAbs := (show R n ≤ -x by linarith).trans (neg_le_abs x)
    have hp₁ := hCorrections x hAbs p₁ hC₁ ha h₁
    have hp₂ := hCorrections x hAbs p₂ hC₂ hb h₂
    dsimp [F,e]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add (hCDF₀ x hx) hp₁) hp₂).trans_eq (by ring))
  · intro x hx
    have hAbs := hx.trans (le_abs_self x)
    have hp₁ := hCorrections x hAbs p₁ hC₁ ha h₁
    have hp₂ := hCorrections x hAbs p₂ hC₂ hb h₂
    dsimp [F,e]
    rw [show cdf (gaussianReal 0 1) x+a*p₁.eval x*g x+b*p₂.eval x*g x-1 =
      (cdf (gaussianReal 0 1) x-1)+a*p₁.eval x*g x+b*p₂.eval x*g x by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add (hCDF₁ x hx) hp₁) hp₂).trans_eq (by ring))

end Hansen_PSE.Ch09.SmoothEdgeworth
