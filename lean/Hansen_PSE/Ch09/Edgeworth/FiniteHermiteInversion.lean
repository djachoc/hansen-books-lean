import Hansen_PSE.Ch09.Edgeworth.TensorHermiteInversion

noncomputable section

open Set MeasureTheory ProbabilityTheory Polynomial Complex
open scoped InnerProductSpace FourierTransform

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Characteristic-function monomial indexed by its coordinate exponents. -/
def edgeworthFrequencyMonomial {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (t : EuclideanSpace ℝ ι) : ℂ :=
  ∏ i, (I*(t i : ℂ))^(k i)

theorem edgeworth_frequency_monomial_add {ι : Type*} [Fintype ι]
    (k l : ι → ℕ) (t : EuclideanSpace ℝ ι) :
    edgeworthFrequencyMonomial (k+l) t =
      edgeworthFrequencyMonomial k t * edgeworthFrequencyMonomial l t := by
  simp [edgeworthFrequencyMonomial,pow_add,Finset.prod_mul_distrib]

/-- PSE Theorem 9.11. Physical-space Gaussian-Hermite term associated with a frequency monomial. -/
def edgeworthHermiteDensity {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, aeval (x i) (hermite (k i)) * gaussianPDFReal 0 1 (x i)

theorem edgeworth_frequency_monomial_gaussian_integrable {ι : Type*} [Fintype ι]
    (k : ι → ℕ) : Integrable (fun t : EuclideanSpace ℝ ι =>
      edgeworthFrequencyMonomial k t * exp ((-(‖t‖^2/2) : ℝ) : ℂ)) := by
  classical
  have hDom := edgeworth_integrable_polynomial_gaussian_radial
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) (by norm_num : 0 < (1/2 : ℝ)) (∑ i, k i)
  apply hDom.mono' (by unfold edgeworthFrequencyMonomial; fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  have hCoord (i : ι) : ‖t i‖ ≤ ‖t‖ := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i) t
    rw [EuclideanSpace.basisFun_inner ι ℝ t i, (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i,
      one_mul] at hh
    exact hh
  have hProd : ‖edgeworthFrequencyMonomial k t‖ ≤ (1+‖t‖)^(∑ i, k i) := by
    simp only [edgeworthFrequencyMonomial,Complex.norm_prod,norm_pow,norm_mul,
      norm_I,one_mul,Complex.norm_real]
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hCoord i).trans (le_add_of_nonneg_left zero_le_one)) (k i)
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_re,show -(‖t‖^2/2)=-(1/2 : ℝ)*‖t‖^2 by ring]
  exact mul_le_mul_of_nonneg_right hProd (Real.exp_nonneg _)

/-- PSE Theorem 9.11. A finite weighted Gaussian frequency polynomial inverts to the
corresponding signed sum of tensor Hermite densities. -/
theorem edgeworth_finite_monomials_hermite_inversion
    {ι α : Type*} [Fintype ι] [Fintype α]
    (k : α → ι → ℕ) (c : α → ℝ) (x : EuclideanSpace ℝ ι) :
    edgeworthCharacteristicInversion
      (fun t => (∑ a, (c a : ℂ) * edgeworthFrequencyMonomial (k a) t) *
        exp ((-(‖t‖^2/2) : ℝ) : ℂ)) x =
        ((∑ a, c a * edgeworthHermiteDensity (k a) x : ℝ) : ℂ) := by
  classical
  let F := fun (a : α) (t : EuclideanSpace ℝ ι) =>
    edgeworthFrequencyMonomial (k a) t * exp ((-(‖t‖^2/2) : ℝ) : ℂ)
  have hInt (a : α) : Integrable (F a) := edgeworth_frequency_monomial_gaussian_integrable _
  unfold edgeworthCharacteristicInversion
  rw [Real.fourier_eq']
  let t₀ := (2*Real.pi)⁻¹ • x
  let W := fun t : EuclideanSpace ℝ ι => exp ((-2*Real.pi*⟪t,t₀⟫_ℝ : ℝ)*I)
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hWNorm (t : EuclideanSpace ℝ ι) : ‖W t‖ = 1 := by simp [W,norm_exp,Complex.mul_re]
  have hTmp (a : α) : Integrable (fun t => W t*F a t) := by
    apply (hInt a).norm.mono' (hW.aestronglyMeasurable.mul (hInt a).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun t => by simp [hWNorm]
  have hMul (t : EuclideanSpace ℝ ι) :
      W t * ((∑ a, (c a : ℂ)*edgeworthFrequencyMonomial (k a) t) *
        exp ((-(‖t‖^2/2) : ℝ) : ℂ)) =
      ∑ a, (c a : ℂ)*(W t*F a t) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by dsimp [F]; ring)
  simp only [smul_eq_mul]
  change ((((2*Real.pi)^Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹ : ℝ) : ℂ) *
      (∫ t, W t * ((∑ a, (c a : ℂ)*edgeworthFrequencyMonomial (k a) t) *
        exp ((-(‖t‖^2/2) : ℝ) : ℂ))) = _
  simp_rw [hMul]
  rw [integral_finsetSum Finset.univ (fun a _ => (hTmp a).const_mul (c a : ℂ))]
  simp_rw [integral_const_mul,Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  have hInv := edgeworth_tensor_hermite_monomial_inversion (k a) x
  unfold edgeworthCharacteristicInversion at hInv
  rw [Real.fourier_eq'] at hInv
  simp only [smul_eq_mul] at hInv
  push_cast at hInv
  have hh : ((2 * (Real.pi : ℂ))^Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹ *
      (∫ t, W t*F a t) = (edgeworthHermiteDensity (k a) x : ℂ) := by
    dsimp [W,F,t₀,edgeworthHermiteDensity,edgeworthFrequencyMonomial]
    push_cast
    exact hInv
  rw [mul_left_comm, hh]

end Hansen_PSE.Ch09.SmoothEdgeworth
