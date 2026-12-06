import Hansen_METRICS.Ch16.EngleGrangerBrownianProjectionRecoding

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

private theorem egFitResidual_value {m : ℕ} (trend : Bool) (p : UnitPath (m+1))
    (β : EngleGrangerFitIndex m trend → ℝ) (t : UnitTime) :
    engleGrangerFitResidualPath trend (p,β) (t,0) = p (t,0)-β ⬝ᵥ engleGrangerFitFeature trend p t := by
  let c := engleGrangerFitResidualDirection β
  have h (j : Fin (m+1)) :
      (c j • selectPathCoordinates (fun _ : Fin 1 => j) p) (t,0) = c j*p (t,j) := rfl
  change (∑ j, c j • selectPathCoordinates (fun _ : Fin 1 => j) p) (t,0) -
    β (Sum.inl 0)-(t:ℝ)*engleGrangerFitTime β = _
  rw [lp.coeFn_sum,Finset.sum_apply]
  simp_rw [h]
  simp only [Fin.sum_univ_succ,c,engleGrangerFitResidualDirection,Fin.cases_zero,Fin.cases_succ,
    one_mul,neg_mul,Finset.sum_neg_distrib,dotProduct,Fintype.sum_sum_type,engleGrangerFitFeature]
  have hDet : (∑ i : Fin (if trend then 2 else 1), β (Sum.inl i)*(if i.val = 0 then 1 else (t:ℝ))) =
      β (Sum.inl 0)+(t:ℝ)*engleGrangerFitTime β := by
    cases trend
    · change (∑ i : Fin 1, β (Sum.inl i)*(if i.val = 0 then 1 else (t:ℝ))) = β (Sum.inl 0)+_
      rw [Fin.sum_univ_one]
      simp [engleGrangerFitTime]
    · change (∑ i : Fin 2, β (Sum.inl i)*(if i.val = 0 then 1 else (t:ℝ))) = β (Sum.inl 0)+_
      rw [Fin.sum_univ_two]
      simp [engleGrangerFitTime,mul_comm]
  rw [hDet]
  ring

private theorem egWhitened_value {m : ℕ}
    (s : ℝ) (b : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (p : UnitPath (m+1)) (t : UnitTime) :
    let H := engleGrangerWhiteningMatrix s b T
    (brownianSpatialMap H p (t,0) = s*p (t,0)+∑ j : Fin m, -(s*b j)*p (t,j.succ)) ∧
    (∀ i : Fin m, brownianSpatialMap H p (t,i.succ) = ∑ j : Fin m, T i j*p (t,j.succ)) := by
  intro H
  constructor
  · change (∑ j : Fin (m+1), H 0 j*p (t,j)) = _
    rw [Fin.sum_univ_succ]
    rfl
  · intro i
    change (∑ j : Fin (m+1), H i.succ j*p (t,j)) = _
    rw [Fin.sum_univ_succ]
    simp only [H,engleGrangerWhiteningMatrix,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add]

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.20. A design-preserving whitening map rescales the
actual continuous first-stage residual by its positive outcome coefficient. -/
theorem engleGranger_brownian_residual_whitening_equivariant {m : ℕ} (trend : Bool)
    (p : UnitPath (m+1)) (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hG : IsUnit (engleGrangerFitLimit trend p).1.det)
    (s : ℝ) (b : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (hT : IsUnit T) :
    let H := engleGrangerWhiteningMatrix s b T
    engleGrangerBrownianResidualPath trend (brownianSpatialMap H p) =
      s • engleGrangerBrownianResidualPath trend p := by
  intro H
  let p' := brownianSpatialMap H p
  let A : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ :=
    Matrix.fromBlocks 1 0 0 T
  let w : EngleGrangerFitIndex m trend → ℝ := Sum.elim 0 (fun j => -(s*b j))
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (engleGranger_deterministic_regressor_recode_isUnit T hT)
  have hp' (j : Fin (m+1)) : Continuous (fun t : UnitTime => p' (t,j)) := by
    change Continuous (fun t : UnitTime => ∑ k : Fin (m+1), H j k*p (t,k))
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (hp k)
  have hD (t : UnitTime) : engleGrangerFitFeature trend p' t = A *ᵥ engleGrangerFitFeature trend p t := by
    funext j
    rcases j with i | i
    · simp [A,Matrix.fromBlocks_mulVec,engleGrangerFitFeature,Function.comp_def]
    · have he := (egWhitened_value s b T p t).2 i
      change p' (t,i.succ) = _
      rw [show p' (t,i.succ) = ∑ j : Fin m, T i j*p (t,j.succ) from he]
      simp [A,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,engleGrangerFitFeature]
  have hY (t : UnitTime) : p' (t,0) = s*p (t,0)+w ⬝ᵥ engleGrangerFitFeature trend p t := by
    rw [(egWhitened_value s b T p t).1]
    simp [w,dotProduct,Fintype.sum_sum_type,engleGrangerFitFeature]
  have he := engleGranger_fit_limit_recode trend p p' hp hp' A w s hD hY
  apply lp.ext
  funext t
  have ht : t.2 = 0 := Fin.eq_zero t.2
  have hval : t = (t.1,0) := Prod.ext rfl ht
  rw [hval]
  change engleGrangerFitResidualPath trend (p',engleGrangerFitSolve (engleGrangerFitLimit trend p')) (t.1,0) =
    s * engleGrangerFitResidualPath trend (p,engleGrangerFitSolve (engleGrangerFitLimit trend p)) (t.1,0)
  rw [egFitResidual_value,egFitResidual_value,he,hD,hY]
  exact engleGranger_recoded_residual_value _ A hG hA _ w _ s (p (t.1,0))

/-- A nonsingular feature recoding and an outcome shift along the
features preserve the projected path residual up to outcome scale. -/
theorem engleGranger_brownian_residual_of_feature_recode {m : ℕ} (trend : Bool)
    (p p' : UnitPath (m+1))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hp' : ∀ j, Continuous (fun t : UnitTime => p' (t,j)))
    (hG : IsUnit (engleGrangerFitLimit trend p).1.det)
    (A : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ)
    (hA : IsUnit A.det) (w : EngleGrangerFitIndex m trend → ℝ) (s : ℝ)
    (hD : ∀ t : UnitTime, engleGrangerFitFeature trend p' t = A *ᵥ engleGrangerFitFeature trend p t)
    (hY : ∀ t : UnitTime, p' (t,0) = s*p (t,0)+w ⬝ᵥ engleGrangerFitFeature trend p t) :
    engleGrangerBrownianResidualPath trend p' = s • engleGrangerBrownianResidualPath trend p := by
  have he := engleGranger_fit_limit_recode trend p p' hp hp' A w s hD hY
  apply lp.ext
  funext t
  have hval : t = (t.1,0) := Prod.ext rfl (Fin.eq_zero t.2)
  rw [hval]
  change engleGrangerFitResidualPath trend (p',engleGrangerFitSolve (engleGrangerFitLimit trend p')) (t.1,0) =
    s * engleGrangerFitResidualPath trend (p,engleGrangerFitSolve (engleGrangerFitLimit trend p)) (t.1,0)
  rw [egFitResidual_value,egFitResidual_value,he,hD,hY]
  exact engleGranger_recoded_residual_value _ A hG hA _ w _ s (p (t.1,0))

end Hansen_METRICS.Ch16
