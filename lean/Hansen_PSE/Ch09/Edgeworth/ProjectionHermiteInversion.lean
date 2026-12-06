import Hansen_PSE.Ch09.Edgeworth.TensorHermiteInversion
import Hansen_PSE.Ch09.Edgeworth.ProjectionMomentPolynomial

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Complex
open scoped FourierTransform InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The degree of each coordinate is its multiplicity in a tuple. -/
def edgeworthTupleMultiplicity {ι : Type*} [DecidableEq ι]
    {j : ℕ} (u : Fin j → ι) (i : ι) : ℕ :=
  Fintype.card {l : Fin j // u l = i}

theorem edgeworth_tuple_multiplicity_total {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : ℕ} (u : Fin j → ι) : ∑ i, edgeworthTupleMultiplicity u i = j := by
  simpa [edgeworthTupleMultiplicity] using Fintype.card_congr (Equiv.sigmaFiberEquiv u)

theorem edgeworth_tuple_hermite_inversion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : ℕ} (u : Fin j → ι) (x : EuclideanSpace ℝ ι) :
    edgeworthCharacteristicInversion
      (fun t : EuclideanSpace ℝ ι =>
        (∏ l, I*(t (u l) : ℂ))*exp ((-(‖t‖^2/2) : ℝ) : ℂ)) x =
      ((∏ i, aeval (x i) (hermite (edgeworthTupleMultiplicity u i)) *
        gaussianPDFReal 0 1 (x i) : ℝ) : ℂ) := by
  have hProd (t : EuclideanSpace ℝ ι) : (∏ l, I*(t (u l) : ℂ)) =
      ∏ i, (I*(t i : ℂ))^(edgeworthTupleMultiplicity u i) := by
    simpa [edgeworthTupleMultiplicity] using
      (Fintype.prod_fiberwise' u (fun i => I*(t i : ℂ))).symm
  simp_rw [hProd]
  exact edgeworth_tensor_hermite_monomial_inversion (edgeworthTupleMultiplicity u) x

private theorem edgeworth_tuple_frequency_integrable {ι : Type*} [Fintype ι]
    {j : ℕ} (u : Fin j → ι) :
    Integrable (fun t : EuclideanSpace ℝ ι =>
      (∏ l, I*(t (u l) : ℂ))*exp ((-(‖t‖^2/2) : ℝ) : ℂ)) := by
  classical
  have hDom := edgeworth_integrable_polynomial_gaussian_radial
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) (show 0 < (1/2 : ℝ) by norm_num) j
  apply hDom.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  have hCoord (i : ι) : ‖t i‖ ≤ ‖t‖ := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i) t
    rw [EuclideanSpace.basisFun_inner ι ℝ t i, (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i,
      one_mul] at hh
    exact hh
  have hProd : ‖∏ l, I*(t (u l) : ℂ)‖ ≤ (1+‖t‖)^j := by
    rw [Complex.norm_prod]
    calc
      _ ≤ ∏ _ : Fin j, (1+‖t‖) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => by
        simp only [norm_mul,norm_I,one_mul,Complex.norm_real]
        exact (hCoord (u l)).trans (le_add_of_nonneg_left zero_le_one)
      _ = _ := by simp
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_re,show -(‖t‖^2/2)=-(1/2 : ℝ)*‖t‖^2 by ring]
  exact mul_le_mul_of_nonneg_right hProd (Real.exp_nonneg _)

/-- PSE Theorem 9.11. Fourier inversion of a single projected moment multiplied by the
Gaussian factor, expressed as an explicit finite sum of signed
Gaussian-Hermite coordinate densities. -/
theorem edgeworth_projection_moment_hermite_inversion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (j : ℕ)
    (hI : Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖^j) μ)
    (x : EuclideanSpace ℝ ι) :
    edgeworthCharacteristicInversion (fun t =>
      I^j * (∫ y, ⟪t,y⟫_ℝ^j ∂μ : ℝ) * exp ((-(‖t‖^2/2) : ℝ) : ℂ)) x =
      ((∑ u : Fin j → ι, (∫ y : EuclideanSpace ℝ ι, ∏ l, y (u l) ∂μ) *
        (∏ i, aeval (x i) (hermite (edgeworthTupleMultiplicity u i)) *
          gaussianPDFReal 0 1 (x i)) : ℝ) : ℂ) := by
  let b := EuclideanSpace.basisFun ι ℝ
  let C := fun u : Fin j → ι => ∫ y : EuclideanSpace ℝ ι, ∏ l, y (u l) ∂μ
  let F := fun (u : Fin j → ι) (t : EuclideanSpace ℝ ι) =>
    (∏ l, I*(t (u l) : ℂ))*exp ((-(‖t‖^2/2) : ℝ) : ℂ)
  have hExpand (t : EuclideanSpace ℝ ι) : 
      I^j * (∫ y, ⟪t,y⟫_ℝ^j ∂μ : ℝ) * exp ((-(‖t‖^2/2) : ℝ) : ℂ) =
      ∑ u : Fin j → ι, (C u : ℂ)*F u t := by
    rw [edgeworth_projection_moment_coordinate_expansion b j hI]
    have hDot (i : ι) : ⟪t,b i⟫_ℝ = t i := by
      rw [show ⟪t,b i⟫_ℝ = ⟪b i,t⟫_ℝ from real_inner_comm _ _]
      exact EuclideanSpace.basisFun_inner ι ℝ t i
    simp only [hDot,b,EuclideanSpace.basisFun_inner,C,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_prod,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    dsimp [F]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  have hInt (u : Fin j → ι) : Integrable (F u) := edgeworth_tuple_frequency_integrable u
  rw [show (fun t =>
      I^j*(∫ y, ⟪t,y⟫_ℝ^j ∂μ : ℝ)*exp ((-(‖t‖^2/2) : ℝ) : ℂ)) =
      fun t => ∑ u : Fin j → ι, (C u : ℂ)*F u t from funext hExpand]
  unfold edgeworthCharacteristicInversion
  rw [Real.fourier_eq']
  let t₀ := (2*Real.pi)⁻¹ • x
  let W := fun t : EuclideanSpace ℝ ι => exp ((-2*Real.pi*⟪t,t₀⟫_ℝ : ℝ)*I)
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hWNorm (t : EuclideanSpace ℝ ι) : ‖W t‖ = 1 := by simp [W,norm_exp,Complex.mul_re]
  have hTmp (u : Fin j → ι) : Integrable (fun t => W t*F u t) := by
    apply (hInt u).norm.mono' (hW.aestronglyMeasurable.mul (hInt u).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun t => by simp [hWNorm]
  have hMul (t : EuclideanSpace ℝ ι) :
      W t * (∑ u : Fin j → ι, (C u : ℂ)*F u t) =
      ∑ u : Fin j → ι, (C u : ℂ)*(W t*F u t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [smul_eq_mul]
  change ((((2*Real.pi)^Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹ : ℝ) : ℂ) *
      (∫ t, W t * (∑ u : Fin j → ι, (C u : ℂ)*F u t)) = _
  simp_rw [hMul]
  rw [integral_finsetSum Finset.univ (fun u _ => (hTmp u).const_mul (C u : ℂ))]
  simp_rw [integral_const_mul,Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  have hInv := edgeworth_tuple_hermite_inversion u x
  unfold edgeworthCharacteristicInversion at hInv
  rw [Real.fourier_eq'] at hInv
  simp only [smul_eq_mul] at hInv
  push_cast at hInv
  have hh : ((2 * (Real.pi : ℂ))^Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹ *
      (∫ t, W t*F u t) = ∏ i, ((aeval (x i) (hermite (edgeworthTupleMultiplicity u i)) : ℝ) : ℂ) *
        (gaussianPDFReal 0 1 (x i) : ℂ) := by
    dsimp [W,F,t₀]
    push_cast
    exact hInv
  rw [mul_left_comm, hh]

end Hansen_PSE.Ch09.SmoothEdgeworth
