import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # ECON Chapter 14: Homoskedastic Autoregression Covariance -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix ENNReal Topology ProbabilityTheory

noncomputable section

namespace Hansen_METRICS.Ch14

private lemma conditional_constant_variance_pull_out {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    {e f : Ω → ℝ} (he : MemLp e 4 P) (hf : MemLp f 2 P)
    (hfm : StronglyMeasurable[m] f) {s : ℝ}
    (hVar : P[(fun ω => e ω ^ 2) | m] =ᵐ[P] fun _ => s) :
    (∫ ω, f ω * e ω ^ 2 ∂P) = s * ∫ ω, f ω ∂P := by
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let g := fun ω => e ω ^ 2
  have hg : MemLp g 2 P := by simpa only [g, pow_two] using he.fun_mul he
  have hPull := condExp_mul_of_stronglyMeasurable_left (m := m) hfm
    (hf.integrable_mul hg) (hg.integrable (by norm_num))
  have hCG : P[f * g | m] =ᵐ[P] fun ω => s * f ω := by
    filter_upwards [hPull, hVar] with ω hP hV
    change P[f * g | m] ω = f ω * P[g | m] ω at hP
    rw [hP, hV, mul_comm]
  change (∫ ω, (f * g) ω ∂P) = _
  rw [← integral_condExp (μ := P) (f := f * g) hm, integral_congr_ae hCG, integral_const_mul]

/-- ECON Theorem 14.31.
With conditionally homoskedastic innovations, the AR score covariance is
the regressor second moment times the innovation variance. Substituting in
the AR central limit theorem gives the homoskedastic Gaussian covariance. -/
theorem theorem_14_31 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (X : Ω → (Fin k → ℝ)) (e : Ω → ℝ)
    (hXm : ∀ i, StronglyMeasurable[m] (fun ω => X ω i))
    (hX : ∀ i, MemLp (fun ω => X ω i) 4 P) (he : MemLp e 4 P)
    (σSq : ℝ) (hVar : P[(fun ω => e ω ^ 2) | m] =ᵐ[P] fun _ => σSq)
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin k)) :
    let Q := Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂P
    let scoreCov := Matrix.of fun i j => ∫ ω, (X ω i * X ω j) * e ω ^ 2 ∂P
    Q.PosDef →
    TendstoInDistribution (m := fun _ : ℕ => mΩ) Z atTop id (fun _ : ℕ => P)
      (multivariateGaussian 0 (Q⁻¹ * scoreCov * Q⁻¹)) →
    scoreCov = σSq • Q ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ) Z atTop id (fun _ : ℕ => P)
      (multivariateGaussian 0 (σSq • Q⁻¹)) := by
  intro Q scoreCov hQ hCLT
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hScore : scoreCov = σSq • Q := by
    ext i j
    exact conditional_constant_variance_pull_out (mΩ := mΩ) hm he
      ((hX i).fun_mul (hX j)) ((hXm i).mul (hXm j)) hVar
  have hInv : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hSandwich : Q⁻¹ * scoreCov * Q⁻¹ = σSq • Q⁻¹ := by
    rw [hScore, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hInv, Matrix.smul_mul, one_mul]
  exact ⟨hScore, hSandwich ▸ hCLT⟩

end Hansen_METRICS.Ch14
