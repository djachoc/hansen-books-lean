import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Polynomial Asymptotics
open scoped Topology ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_stdGaussianPDF_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x^2 / 2)) := by
  simp [gaussianPDFReal, neg_div]

private theorem edgeworth_integrable_polynomial_gaussian (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * gaussianPDFReal 0 1 x) := by
  have hp : Integrable (fun x : ℝ => p.eval x) (gaussianReal 0 1) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    apply integrable_finsetSum
    intro j _
    have ham : AEStronglyMeasurable (fun x : ℝ => x^j) (gaussianReal 0 1) := by fun_prop
    apply Integrable.const_mul _ _
    have hgj : MemLp (id : ℝ → ℝ) (j : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' _ (by simp)
    exact hgj.integrable_norm_pow'.mono' ham
      (Eventually.of_forall fun x => by simp [norm_pow])
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)] at hp
  have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (Eventually.of_forall fun x => (show gaussianPDF 0 1 x < ∞ from gaussianPDF_lt_top))).mp hp
  simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using h

private theorem edgeworth_tendsto_polynomial_gaussian_atBot (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  rw [show (fun x : ℝ => p.eval x * gaussianPDFReal 0 1 x) =
      (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (p.eval x * Real.exp (-(x^2/2)))) by
        funext x; rw [edgeworth_stdGaussianPDF_eq]; ring]
  have hp : p.eval =O[atBot] (fun x : ℝ => x ^ p.natDegree) := by
    simpa using p.isBigO_atBot_of_degree_le (Q := Polynomial.X ^ p.natDegree) (by
      exact p.degree_le_natDegree.trans_eq (by simp))
  have habs : (fun x : ℝ => x ^ p.natDegree) =O[atBot] (fun x : ℝ => |x| ^ p.natDegree) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [norm_pow, Real.norm_eq_abs])
  have ht : Tendsto (fun x : ℝ => |x| ^ p.natDegree * Real.exp (-(x^2/2))) atBot (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num)
      (p.natDegree : ℝ)
    rw [cocompact_eq_atBot_atTop] at h
    refine (h.mono_left le_sup_left).congr fun x => ?_
    rw [Real.rpow_natCast]
    ring_nf
  have h := ((hp.trans habs).mul (isBigO_refl (fun x : ℝ => Real.exp (-(x^2/2))) atBot)).trans_tendsto ht
  simpa only [mul_zero] using h.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)

private theorem edgeworth_hasDerivAt_stdGaussianPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [show gaussianPDFReal 0 1 = fun y => (Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-(y^2 / 2)) from funext edgeworth_stdGaussianPDF_eq]
  have hd : HasDerivAt (fun y : ℝ => -(y^2 / 2)) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2).neg using 1
    · funext y
      simp [Pi.neg_apply, Pi.pow_apply, id, div_eq_mul_inv]
    · norm_num [id]
  convert hd.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  ring
/-- PSE Theorem 9.11.
The contribution to a Gaussian sublevel probability from the ((m+1))-st
Hermite density is the negative of the (m)-th Hermite polynomial times
the Gaussian density at the sublevel boundary. -/
theorem edgeworth_integral_hermite_gaussian_sublevel (m : ℕ) (u : ℝ) :
    (∫ x in Iic u, aeval x (hermite (m+1)) * gaussianPDFReal 0 1 x) =
      -(aeval u (hermite m) * gaussianPDFReal 0 1 u) := by
  let p := (hermite m).map (Int.castRingHom ℝ)
  let q := (hermite (m+1)).map (Int.castRingHom ℝ)
  have hDeriv (x : ℝ) : HasDerivAt (fun z => -(p.eval z * gaussianPDFReal 0 1 z))
      (q.eval x * gaussianPDFReal 0 1 x) x := by
    have hq : q = Polynomial.X * p - p.derivative := by
      simp only [q, p, hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.derivative_map]
    rw [hq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    convert ((p.hasDerivAt x).mul (edgeworth_hasDerivAt_stdGaussianPDF x)).neg using 1
    ring
  have htail : Tendsto (fun z => -(p.eval z * gaussianPDFReal 0 1 z)) atBot (𝓝 0) := by
    simpa only [neg_zero] using (edgeworth_tendsto_polynomial_gaussian_atBot p).neg
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := u) (fun x _ => hDeriv x)
    (edgeworth_integrable_polynomial_gaussian q).integrableOn htail
  simpa [p,q, Polynomial.aeval_def, Polynomial.eval_map] using h

end Hansen_PSE.Ch09.SmoothEdgeworth
