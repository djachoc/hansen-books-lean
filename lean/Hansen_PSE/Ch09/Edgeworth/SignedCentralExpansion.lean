import Hansen_PSE.Ch09.Edgeworth.ActualLocalWindow
import Hansen_PSE.Ch09.Edgeworth.ActualConditionalCDF
import Hansen_PSE.Ch09.Edgeworth.ActualConditionalEnvelope
import Hansen_PSE.Ch09.Edgeworth.ConditionalRectangleTail
import Hansen_PSE.Ch09.Edgeworth.JointRestrictedCurvedMass
import Hansen_PSE.Ch09.Edgeworth.OrthogonalTail

noncomputable section

open Filter Set MeasureTheory Polynomial ProbabilityTheory
open scoped ContDiff Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_measurable_family_eval
    {d N : ℕ} {P : (Fin d → ℝ) → Polynomial ℝ}
    (hN : ∀ y, (P y).natDegree ≤ N)
    (hm : ∀ j, edgeworthCoefficientGrowth (fun y => (P y).coeff j)) (x : ℝ) :
    Measurable (fun y => (P y).eval x) := by
  have hEval : (fun y => (P y).eval x) =
      (fun y => ∑ j ∈ Finset.range (N+1), (P y).coeff j * x^j) :=
    funext fun y => Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.2 (hN y)) x
  rw [hEval]
  apply Finset.measurable_fun_sum
  intro j _
  exact (hm j).1.mul_const _

/-- PSE Theorem 9.11. The exact joint Gaussian-Hermite comparator, pushed through the
actual normalized smooth statistic, has its two-term CDF expansion
uniformly on the logarithmic cutoff window. -/
theorem edgeworth_smooth_signed_comparator_central
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1))))
    {F : EuclideanSpace ℝ (Fin (d+1)) → ℝ}
    (hFm : Measurable F) (hF : ContDiffAt ℝ 4 F 0) (h₀ : F 0 = 0)
    (hLin : ∀ z, fderiv ℝ F 0 z = z 0) :
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    let h := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x, p₂.eval (-x) = -p₂.eval x) ∧
      ∃ e : ℕ → ℝ, Tendsto (fun n : ℕ => (n : ℝ)*e n) atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R n →
          |(∫ z in {z : EuclideanSpace ℝ (Fin (d+1)) | F (h n • z)/(h n) ≤ x},
            edgeworthHermiteComparator μ (h n) z) -
            (cdf (gaussianReal 0 1) x + h n*p₁.eval x*gaussianPDFReal 0 1 x +
              (h n)^2*p₂.eval x*gaussianPDFReal 0 1 x)| ≤ e n := by
  intro R h
  let A := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
    ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
    (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
  let B := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
    ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
    (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
  let ν := edgeworthOrthogonalGaussianLaw d
  let : IsProbabilityMeasure ν := edgeworth_orthogonal_gaussian_isProbability d
  let f₀ := fun z : (Fin d → ℝ) × ℝ => gaussianPDFReal 0 1 z.2
  let f₁ := fun z : (Fin d → ℝ) × ℝ => (edgeworthHermiteFirstSection μ z.1).eval z.2 *
    gaussianPDFReal 0 1 z.2
  let f₂ := fun z : (Fin d → ℝ) × ℝ => (edgeworthHermiteSecondSection μ z.1).eval z.2 *
    gaussianPDFReal 0 1 z.2
  have hI₀ : Integrable f₀ (ν.prod volume) := by
    have hi : Integrable (gaussianPDFReal 0 1) := by
      simpa only [Polynomial.eval_one,one_mul] using
        (edgeworth_polynomial_stdGaussian_envelope (1 : Polynomial ℝ)).1
    exact hi.comp_snd ν
  have hI₁ : Integrable f₁ (ν.prod volume) :=
    (edgeworth_gaussian_polynomial_family_bounds (edgeworth_hermite_first_section_degree μ)
      (edgeworth_hermite_first_section_growth μ)).1
  have hI₂ : Integrable f₂ (ν.prod volume) :=
    (edgeworth_gaussian_polynomial_family_bounds (edgeworth_hermite_second_section_degree μ)
      (edgeworth_hermite_second_section_growth μ)).1
  have hCoA (j : ℕ) : edgeworthCoefficientGrowth (fun y => (A y).coeff j) := by
    obtain ⟨C,hC,h⟩ := edgeworth_coordinate_line_coeff_growth
      ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
    exact ⟨(h j).1,C,hC,2,(h j).2⟩
  have hCoB (j : ℕ) : edgeworthCoefficientGrowth (fun y => (B y).coeff j) := by
    obtain ⟨C,hC,h⟩ := edgeworth_coordinate_line_coeff_growth
      ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
    exact ⟨(h j).1,C,hC,3,(h j).2⟩
  have hCoAD (j : ℕ) : edgeworthCoefficientGrowth (fun y => (A y).derivative.coeff j) := by
    simp only [Polynomial.coeff_derivative]
    exact edgeworth_coefficient_growth_mul (hCoA (j+1)) (edgeworth_coefficient_growth_const _)
  obtain ⟨_,_,_,_,hA,hB,_,_,_⟩ := edgeworth_actual_smooth_coordinate_taylor_explicit hF h₀ hLin
  have hAD (y : Fin d → ℝ) : (A y).derivative.natDegree ≤ 2 :=
    ((A y).natDegree_derivative_le.trans (Nat.sub_le _ _)).trans (hA y)
  obtain ⟨C₀,hC₀,p₀,hEnv⟩ := edgeworth_actual_conditional_window_envelope μ hA hB hCoA hCoB
  obtain ⟨C,hC,p,hLocal⟩ := edgeworth_actual_smooth_cutoff_log_window hF h₀ hLin C₀ p₀
  obtain ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hRead⟩ := edgeworth_actual_conditional_cdf_readout μ hF h₀ hLin
  let M := fun n => C*(1+R n)^p
  let ε := fun n => 15*(h n)^3*(M n)^5
  let E := fun y : Fin d → ℝ => C₀*(1+‖y‖)^p₀
  let W := fun n : ℕ => {y : Fin d → ℝ | ‖y‖ < R n}
  let Qset := fun n : ℕ => (W n ×ˢ Icc (-(R n+1)) (R n+1))ᶜ
  let Tail := fun n => ∫ z in Qset n, |edgeworthConditionalComparator μ (h n) z| ∂(ν.prod volume)
  let e := fun n => Tail n + 4*ε n*(∫ y, E y ∂ν) +
    (45*(h n)^3*(M n)^7 + ∫ y in (W n)ᶜ, E y ∂ν)
  have hEI : Integrable E ν := by
    apply edgeworth_integrable_orthogonal_polynomial_growth
      (by dsimp [E]; fun_prop) hC₀
    exact fun y => by dsimp [E]; rw [abs_of_nonneg (by positivity)]
  have hRateT : Tendsto (fun n : ℕ => (n : ℝ)*Tail n) atTop (𝓝 0) :=
    edgeworth_conditional_comparator_rectangle_tail μ
  have hRateM (j : ℕ) : Tendsto (fun n : ℕ => (n : ℝ)*(h n)^3*(M n)^j) atTop (𝓝 0) := by
    have hRate := (edgeworth_cubic_log_window_remainder (show (0 : ℝ) ≤ 8 by norm_num) (p*j)).const_mul (C^j)
    simp only [mul_zero] at hRate
    convert hRate using 1
    funext n
    dsimp [M,R]
    rw [mul_pow,pow_mul]
    exact mul_left_comm ((n : ℝ)*(h n)^3) (C^j) (((1+R n)^p)^j)
  have hRateB : Tendsto (fun n : ℕ => (n : ℝ)*(4*ε n*(∫ y, E y ∂ν))) atTop (𝓝 0) := by
    have hh := (hRateM 5).const_mul (60*(∫ y, E y ∂ν))
    simp only [mul_zero] at hh
    convert hh using 1
    funext n
    dsimp [ε]
    ring
  have hRateC : Tendsto (fun n : ℕ => (n : ℝ)*(45*(h n)^3*(M n)^7)) atTop (𝓝 0) := by
    have hh := (hRateM 7).const_mul 45
    simp only [mul_zero] at hh
    convert hh using 1
    funext n
    ring
  have hRateE : Tendsto (fun n : ℕ => (n : ℝ)*∫ y in (W n)ᶜ, E y ∂ν) atTop (𝓝 0) := by
    have hh := (edgeworth_orthogonal_gaussian_polynomial_tail (d := d) p₀).const_mul C₀
    simp only [mul_zero] at hh
    convert hh using 1
    funext n
    have hSet : (W n)ᶜ = {y : Fin d → ℝ | R n ≤ ‖y‖} := by ext y; simp [W]
    rw [hSet]
    simp only [E,integral_const_mul]
    ring
  have hRate : Tendsto (fun n : ℕ => (n : ℝ)*e n) atTop (𝓝 0) := by
    simpa only [e,mul_add,add_zero] using (hRateT.add hRateB).add (hRateC.add hRateE)
  refine ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,e,hRate,?_⟩
  filter_upwards [hLocal] with n hn x hx
  obtain ⟨hh,hh₁,hM,hEn,hLoc⟩ := hn
  let u := fun y => -(A y).eval x
  let v := fun y => (A y).derivative.eval x*(A y).eval x-(B y).eval x
  let D := fun _ : Fin d → ℝ => -x*gaussianPDFReal 0 1 x
  let G := fun z : (Fin d → ℝ) × ℝ => F (h n • edgeworthJoinCoordinates d z)/(h n)
  have hU : Measurable u := (edgeworth_measurable_family_eval hA hCoA x).neg
  have hV : Measurable v := ((edgeworth_measurable_family_eval hAD hCoAD x).mul
    (edgeworth_measurable_family_eval hA hCoA x)).sub (edgeworth_measurable_family_eval hB hCoB x)
  have hmScale : Measurable (fun z : EuclideanSpace ℝ (Fin (d+1)) => h n • z) := by fun_prop
  have hG : Measurable G :=
    ((hFm.comp hmScale).comp (edgeworthJoinCoordinates d).measurable).div_const (h n)
  have hW : MeasurableSet (W n) := measurableSet_lt measurable_norm measurable_const
  have hM' (y : Fin d → ℝ) (hy : y ∈ W n) : E y ≤ M n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (le_of_lt hy)) p₀) hC₀).trans hEn
  have hEps : 0 ≤ ε n := by dsimp [ε]; positivity
  have hRead' := hRead x (h n)
  let S := {z : EuclideanSpace ℝ (Fin (d+1)) | F (h n • z)/(h n) ≤ x}
  have hS : MeasurableSet S := measurableSet_le
    ((hFm.comp hmScale).div_const (h n)) measurable_const
  have hS' : (edgeworthJoinCoordinates d) ⁻¹' S = {z | G z ≤ x} := rfl
  rw [edgeworth_comparator_event_coordinates μ (h n) hS,hS']
  let f := fun z : (Fin d → ℝ) × ℝ => f₀ z+h n*f₁ z+(h n)^2*f₂ z
  have hf (z : (Fin d → ℝ) × ℝ) : edgeworthConditionalComparator μ (h n) z = f z := by
    dsimp [edgeworthConditionalComparator,f,f₀,f₁,f₂]
    ring
  simp_rw [hf]
  rw [← hRead'.2]
  have H := edgeworth_joint_restricted_curved_mass hI₀ hI₁ hI₂ hG hU hV hW
    hh.le hh₁ hM hEps
    (fun y hy => (hLoc y (le_of_lt hy) x hx).1)
    (fun y hy => (hLoc y (le_of_lt hy) x hx).2.1)
    (fun y hy => ((hEnv y).2.1 x).trans (hM' y hy))
    (fun y hy => ((hEnv y).2.2.1 x).trans (hM' y hy))
    (fun y hy => (hLoc y (le_of_lt hy) x hx).2.2.1)
    (fun y hy => (hLoc y (le_of_lt hy) x hx).2.2.2.2)
    (fun y hy => (hLoc y (le_of_lt hy) x hx).2.2.2.1)
    (fun y hy t _ => ((hEnv y).1 x t).trans
      (mul_le_mul_of_nonneg_right (hM' y hy) (sq_nonneg _)))
    (fun y hy t _ => ((hEnv y).2.2.2.1 x t).trans
      (mul_le_mul_of_nonneg_right (hM' y hy) (abs_nonneg _)))
    (fun y hy t _ => ((hEnv y).2.2.2.2.1 t).trans (hM' y hy))
    hEI (fun y t _ => (hEnv y).2.2.2.2.2.1 t (h n) hh.le hh₁)
    hEI hRead'.1 (Eventually.of_forall fun y _ =>
      (hEnv y).2.2.2.2.2.2 x (x+h n*u y+(h n)^2*v y) (h n) hh.le hh₁)
  have hW₁ : ν.real (W n) ≤ 1 :=
    (measureReal_mono (Set.subset_univ (W n)) (μ := ν)).trans_eq (by simp [measureReal_def])
  have hAdd : 45*(h n)^3*(M n)^7*ν.real (W n) ≤ 45*(h n)^3*(M n)^7 :=
    mul_le_of_le_one_right (by positivity) hW₁
  apply H.trans
  dsimp only [e,Tail,Qset]
  simp_rw [hf]
  exact add_le_add le_rfl (add_le_add hAdd le_rfl)

end Hansen_PSE.Ch09.SmoothEdgeworth
