import Hansen_PSE.Ch09.Edgeworth.NormalizedGaussianDensity
import Hansen_PSE.Ch09.Edgeworth.HermiteMonomialInversion
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section

open Polynomial Complex MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace FourierTransform

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. In Euclidean coordinates the normalized inverse of a Gaussian
characteristic monomial is the tensor product of its Hermite densities. -/
theorem edgeworth_tensor_hermite_monomial_inversion {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    edgeworthCharacteristicInversion
      (fun t : EuclideanSpace ℝ ι =>
        (∏ i, (I*(t i : ℂ))^(k i))*exp ((-(‖t‖^2/2) : ℝ) : ℂ)) x =
      ((∏ i, aeval (x i) (hermite (k i)) * gaussianPDFReal 0 1 (x i) : ℝ) : ℂ) := by
  classical
  let L := 2*Real.pi
  have hL : 0 < L := by dsimp [L]; positivity
  have hDim : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := by
    simp
  rw [edgeworthCharacteristicInversion, hDim, Real.fourier_eq']
  have hSign : (-2 : ℝ)*Real.pi = -L := by dsimp [L]; ring
  simp only [hSign,smul_eq_mul]
  change (((L^Fintype.card ι)⁻¹ : ℝ) : ℂ) *
      (∫ t : EuclideanSpace ℝ ι, exp ((-L*⟪t,L⁻¹ • x⟫ : ℝ)*I) *
        ((∏ i, (I*(t i : ℂ))^(k i))*exp ((-(‖t‖^2/2) : ℝ) : ℂ))) = _
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hPoint (t : ι → ℝ) :
      exp ((-L*⟪(WithLp.toLp 2 t : EuclideanSpace ℝ ι),L⁻¹ • x⟫ : ℝ)*I) *
          ((∏ i, (I*(t i : ℂ))^(k i)) *
            exp ((-(‖(WithLp.toLp 2 t : EuclideanSpace ℝ ι)‖^2/2) : ℝ) : ℂ)) =
      ∏ i, edgeworthHermiteFrequencyKernel (k i) (x i) (t i) := by
    rw [real_inner_smul_right, EuclideanSpace.real_norm_sq_eq]
    have hDot : -L * (L⁻¹ * ⟪(WithLp.toLp 2 t : EuclideanSpace ℝ ι),x⟫) =
        -∑ i, t i*x i := by
      have hEq : ⟪(WithLp.toLp 2 t : EuclideanSpace ℝ ι),x⟫ = ∑ i, t i*x i := by
        simp [PiLp.inner_apply, RCLike.inner_apply,mul_comm]
      rw [hEq]
      field_simp [hL.ne']
    rw [hDot]
    simp only [edgeworthHermiteFrequencyKernel, Finset.prod_mul_distrib, ← Complex.exp_sum]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_div]
    have hSumI : (∑ i, (t i : ℂ)*(x i : ℂ))*I =
        ∑ i, I*(t i : ℂ)*(x i : ℂ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [neg_mul,hSumI]
    ring
  simp_rw [hPoint]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun i (t : ℝ) => edgeworthHermiteFrequencyKernel (k i) (x i) t)]
  simp_rw [edgeworth_hermite_frequency_integral, ← Complex.ofReal_prod]
  rw [← Complex.ofReal_mul, Complex.ofReal_inj]
  have hPdf (u : ℝ) : gaussianPDFReal 0 1 u =
      (Real.sqrt L)⁻¹*Real.exp (-(u^2/2)) := by
    simp [gaussianPDFReal, L, neg_div]
  simp_rw [hPdf]
  have hR : (Real.sqrt L)^2 = L := Real.sq_sqrt hL.le
  have hNorm : (L^Fintype.card ι)⁻¹*(Real.sqrt L)^Fintype.card ι =
      ((Real.sqrt L)⁻¹)^Fintype.card ι := calc
    _ = (((Real.sqrt L)^2)⁻¹)^Fintype.card ι*(Real.sqrt L)^Fintype.card ι := by
      rw [← inv_pow,hR]
    _ = _ := by
      rw [← mul_pow]
      have hr : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
      congr 1
      field_simp [hr]
  let P := fun i : ι => aeval (x i) (hermite (k i)) * Real.exp (-(x i ^ 2/2))
  change (L^Fintype.card ι)⁻¹ *
      (∏ i, Real.sqrt L * aeval (x i) (hermite (k i)) * Real.exp (-(x i ^ 2/2))) =
        ∏ i, aeval (x i) (hermite (k i)) * ((Real.sqrt L)⁻¹ * Real.exp (-(x i ^ 2/2)))
  have hLeft : (∏ i, Real.sqrt L * aeval (x i) (hermite (k i)) * Real.exp (-(x i ^ 2/2))) =
      (Real.sqrt L)^Fintype.card ι * ∏ i, P i := by
    simp only [mul_assoc, P, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hRight : (∏ i, aeval (x i) (hermite (k i)) * ((Real.sqrt L)⁻¹ * Real.exp (-(x i ^ 2/2)))) =
      ((Real.sqrt L)⁻¹)^Fintype.card ι * ∏ i, P i := by
    calc
      _ = ∏ i, (Real.sqrt L)⁻¹*P i := Finset.prod_congr rfl (fun i _ => by dsimp [P]; ring)
      _ = _ := by simp [Finset.prod_mul_distrib]
  rw [hLeft,hRight,← mul_assoc,hNorm]

end Hansen_PSE.Ch09.SmoothEdgeworth
