import Hansen_PSE.Ch09.Edgeworth.GaussianBoundary
import Hansen_PSE.Ch09.Edgeworth.GaussianEnvelope
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section

open Set Filter Polynomial ProbabilityTheory MeasureTheory
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Every polynomial times the standard Gaussian density is integrable
and tends to zero at infinity. -/
theorem edgeworth_polynomial_stdGaussian_envelope (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x * gaussianPDFReal 0 1 x) ∧
      Tendsto (fun x => p.eval x * gaussianPDFReal 0 1 x) (cocompact ℝ) (𝓝 0) := by
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x = C * Real.exp (-(x^2/2)) := by
    simp [gaussianPDFReal,C,neg_div]
  have hExp (x : ℝ) : -(x^2/2) = -(1/2 : ℝ)*‖x‖^2 := by
    rw [Real.norm_eq_abs,sq_abs]
    ring
  have hEq : (fun x => p.eval x * gaussianPDFReal 0 1 x) =
      fun x : ℝ => ∑ j ∈ Finset.range (p.natDegree+1),
        (C*p.coeff j) * (x^j * Real.exp (-(x^2/2))) := by
    funext x
    rw [Polynomial.eval_eq_sum_range,hpdf,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hEq]
  constructor
  · apply integrable_finsetSum
    intro j _
    apply Integrable.const_mul
    apply (edgeworth_integrable_polynomial_gaussian_radial
      (μ := (volume : Measure ℝ)) (by norm_num : 0 < (1/2 : ℝ)) j).mono' (by fun_prop)
    apply Eventually.of_forall
    intro x
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (Real.exp_nonneg _),hExp]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j) (by positivity)
  · have hM (j : ℕ) : Tendsto (fun x : ℝ => x^j * Real.exp (-(x^2/2))) (cocompact ℝ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hNom := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2)
        (by norm_num) (j : ℝ)
      refine hNom.congr fun x => ?_
      simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        Real.rpow_natCast]
      congr 1
      congr 1
      ring
    have h (j : ℕ) : Tendsto (fun x : ℝ => (C * p.coeff j)*(x^j*Real.exp (-(x^2/2))))
        (cocompact ℝ) (𝓝 0) := by simpa using (hM j).const_mul (C*p.coeff j)
    simpa using (tendsto_finsetSum (Finset.range (p.natDegree+1)) (fun j _ => h j))

/-- PSE Theorem 9.11. The integral of each positive-degree Hermite term over a complete
Gaussian coordinate is zero. -/
theorem edgeworth_integral_hermite_gaussian (j : ℕ) :
    (∫ x : ℝ, aeval x (hermite j) * gaussianPDFReal 0 1 x) = if j = 0 then 1 else 0 := by
  cases j with
  | zero =>
    simp only [hermite_zero,map_one,one_mul,ite_true]
    exact integral_gaussianPDFReal_eq_one 0 (by norm_num)
  | succ m =>
    simp only [Nat.succ_ne_zero,ite_false]
    let f := fun x : ℝ => aeval x (hermite (m+1)) * gaussianPDFReal 0 1 x
    have hp (a : ℕ) (x : ℝ) :
        ((hermite a).map (Int.castRingHom ℝ)).eval x = aeval x (hermite a) := by
      simp [Polynomial.aeval_def,Polynomial.eval_map]
    have hInt : Integrable f := by
      simpa only [f,hp] using (edgeworth_polynomial_stdGaussian_envelope
        ((hermite (m+1)).map (Int.castRingHom ℝ))).1
    have hUnion : (⋃ a : ℝ, Iic a) = univ := iUnion_Iic
    have hlim := tendsto_setIntegral_of_monotone (f := f)
      (fun a : ℝ => measurableSet_Iic (a := a)) (fun _ _ h => Iic_subset_Iic.2 h)
      (hInt.integrableOn (s := ⋃ a : ℝ, Iic a))
    rw [hUnion,Measure.restrict_univ] at hlim
    have h0 : Tendsto (fun x : ℝ => -(aeval x (hermite m)*gaussianPDFReal 0 1 x)) atTop (𝓝 0) := by
      have h := (edgeworth_polynomial_stdGaussian_envelope
        ((hermite m).map (Int.castRingHom ℝ))).2
      rw [cocompact_eq_atBot_atTop] at h
      simpa only [hp,neg_zero] using (h.mono_left le_sup_right).neg
    simp only [f,edgeworth_integral_hermite_gaussian_sublevel] at hlim
    exact tendsto_nhds_unique hlim h0

/-- PSE Theorem 9.11. Reflection of the degree-`j` Hermite polynomial has parity `j`. -/
theorem edgeworth_hermite_eval_parity (j : ℕ) (x : ℝ) :
    aeval (-x) (hermite j) = (-1 : ℝ)^j * aeval x (hermite j) := by
  let p := (hermite j).map (Int.castRingHom ℝ)
  have hp (y : ℝ) : aeval y (hermite j) = p.eval y := by
    simp [p,Polynomial.aeval_def,Polynomial.eval_map]
  rw [hp,hp,Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : Even (j+k)
  · have hp : (-1 : ℝ)^j * (-1)^k = 1 := by
      rw [← pow_add,h.neg_one_pow]
    have hk : (-1 : ℝ)^k = (-1 : ℝ)^j := by
      have hj : ((-1 : ℝ)^j)^2 = 1 := by
        rw [← pow_mul,mul_comm,pow_mul]
        norm_num
      calc
        _ = (-1 : ℝ)^j*((-1 : ℝ)^j*(-1 : ℝ)^k) := by rw [← mul_assoc,← pow_two,hj,one_mul]
        _ = _ := by rw [hp,mul_one]
    rw [show -x = (-1)*x by ring,mul_pow,hk]
    ring
  · have hzero : p.coeff k = 0 := by
      simp [p,coeff_hermite_of_odd_add (Nat.not_even_iff_odd.1 h)]
    rw [hzero,zero_mul,zero_mul,mul_zero]

end Hansen_PSE.Ch09.SmoothEdgeworth
