import Hansen_METRICS.Ch16.EngleGrangerBrownianResidualRecode
import Hansen_METRICS.Ch16.EngleGrangerJointLevelMoments
import Hansen_METRICS.Ch16.BrownianAffineRank

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

/-- The Brownian fitted Phillips-Ouliaris ratio before standardizing
the spatial covariance. -/
def engleGrangerCovarianceBrownianRatio {m : ℕ} (S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (trend : Bool) (p : UnitPath (m+1)) : ℝ :=
  let z := engleGrangerBrownianDirectionPath trend p
  let L := z.1 ⬝ᵥ (S *ᵥ z.1)
  ((engleGrangerPathEndpointChange z.2-L)/2) /
    (Real.sqrt (scalarPathSquareIntegral z.2)*Real.sqrt L)

private theorem egBrownianResidual_dirValue {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) (t : UnitTime) :
    let β := engleGrangerFitSolve (engleGrangerFitLimit trend p)
    let c := engleGrangerFitResidualDirection β
    engleGrangerBrownianResidualPath trend p (t,0) =
      (∑ j, c j*p (t,j))-β (Sum.inl 0)-(t:ℝ)*engleGrangerFitTime β := by
  intro β c
  change (∑ j, c j • selectPathCoordinates (fun _ : Fin 1 => j) p) (t,0) - _ - _ = _
  rw [lp.coeFn_sum,Finset.sum_apply]
  rfl

private theorem egEngleGranger_path_square_smul (s : ℝ) (p : UnitPath 1) :
    scalarPathSquareIntegral (s • p) = s^2*scalarPathSquareIntegral p := by
  unfold scalarPathSquareIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [unitPathCoordinate,dite_eq_left ht,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_pow]

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.20. Spatial whitening preserves the fitted Brownian
t-ratio pathwise along paths without affine linear dependencies. -/
theorem engleGranger_covariance_brownian_ratio_whitening {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} (trend : Bool) (p : UnitPath (m+1))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hG : IsUnit (engleGrangerFitLimit trend p).1.det)
    (hNo : ∀ c : Fin (m+1) → ℝ, (∃ a b : ℝ, ∀ t : UnitTime, (∑ j, c j*p (t,j)) = a+(t:ℝ)*b) → c = 0)
    {s : ℝ} (hs : 0 < s) (b : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (hT : IsUnit T)
    (hW : let H := engleGrangerWhiteningMatrix s b T
      H*S*Hᵀ = 1) :
    engleGrangerCovarianceBrownianRatio S trend p =
      engleGrangerCovarianceBrownianRatio 1 trend
        (brownianSpatialMap (engleGrangerWhiteningMatrix s b T) p) := by
  let H := engleGrangerWhiteningMatrix s b T
  let p' := brownianSpatialMap H p
  let β := engleGrangerFitSolve (engleGrangerFitLimit trend p)
  let β' := engleGrangerFitSolve (engleGrangerFitLimit trend p')
  let c := engleGrangerFitResidualDirection β
  let c' := engleGrangerFitResidualDirection β'
  let v := engleGrangerBrownianResidualPath trend p
  let v' := engleGrangerBrownianResidualPath trend p'
  have hScale : v' = s • v :=
    engleGranger_brownian_residual_whitening_equivariant trend p hp hG s b T hT
  have hCovVec : Hᵀ *ᵥ c' = s • c := by
    let d := Hᵀ *ᵥ c'-s • c
    have he : ∃ a b : ℝ, ∀ t : UnitTime, (∑ j, d j*p (t,j)) = a+(t:ℝ)*b := by
      refine ⟨β' (Sum.inl 0)-s*β (Sum.inl 0),engleGrangerFitTime β'-s*engleGrangerFitTime β,fun t => ?_⟩
      have hS := congrArg (fun v : UnitPath 1 => v (t,0)) hScale
      change v' (t,0) = s*v (t,0) at hS
      rw [show v' (t,0) = _ from egBrownianResidual_dirValue trend p' t,
        show v (t,0) = _ from egBrownianResidual_dirValue trend p t] at hS
      have hVec : (∑ j, c' j*p' (t,j)) = ∑ j, (Hᵀ *ᵥ c') j*p (t,j) := by
        let X (j : Fin (m+1)) := p (t,j)
        change c' ⬝ᵥ (H *ᵥ X) = (Hᵀ *ᵥ c') ⬝ᵥ X
        rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
      change (∑ j, c' j*p' (t,j))-β' (Sum.inl 0)-(t:ℝ)*engleGrangerFitTime β' =
        s*((∑ j, c j*p (t,j))-β (Sum.inl 0)-(t:ℝ)*engleGrangerFitTime β) at hS
      rw [hVec] at hS
      simp only [d,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      linarith only [hS]
    have hh := hNo d he
    exact sub_eq_zero.mp hh
  have hLong : c' ⬝ᵥ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) *ᵥ c') =
      s^2*(c ⬝ᵥ (S *ᵥ c)) := by
    rw [show (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) = H*S*Hᵀ from hW.symm]
    rw [← Matrix.mulVec_mulVec c' (H*S) Hᵀ,← Matrix.mulVec_mulVec (Hᵀ *ᵥ c') H S,Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose,hCovVec,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul]
    ring
  let Q := c ⬝ᵥ (S *ᵥ c)
  let G := scalarPathSquareIntegral v
  let E := engleGrangerPathEndpointChange v
  have hEnd : engleGrangerPathEndpointChange v' = s^2*E := by
    rw [hScale]
    simp only [E,engleGrangerPathEndpointChange,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sub]
  have hEnergy : scalarPathSquareIntegral v' = s^2*G := by
    rw [hScale,egEngleGranger_path_square_smul]
  change ((E-Q)/2)/(Real.sqrt G*Real.sqrt Q) =
    ((engleGrangerPathEndpointChange v'-c' ⬝ᵥ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) *ᵥ c'))/2)/
      (Real.sqrt (scalarPathSquareIntegral v')*
        Real.sqrt (c' ⬝ᵥ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) *ᵥ c')))
  rw [hEnd,hLong,hEnergy,Real.sqrt_mul (sq_nonneg s),Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]
  have hNum : (s^2*E-s^2*Q)/2 = s^2*((E-Q)/2) := by ring
  have hDen : (s*Real.sqrt G)*(s*Real.sqrt Q) = s^2*(Real.sqrt G*Real.sqrt Q) := by ring
  rw [hNum,hDen,mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]

end Hansen_METRICS.Ch16
