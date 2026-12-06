import Hansen_METRICS.Ch16.EngleGrangerAffineProjectionMoments
import Hansen_METRICS.Ch16.EngleGrangerBrownianResidualRecode

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

private abbrev DeterministicIdx (trend : Bool) := Fin (if trend then 2 else 1)

private def egAffineCoeff {m : ℕ} (trend : Bool) (p : UnitPath m) : Matrix (DeterministicIdx trend) (Fin m) ℝ :=
  fun i j => if i.val = 0 then engleGrangerAffinePathIntercept trend p j else engleGrangerAffinePathSlope trend p j

private theorem egAffineCoeff_grid_read {m : ℕ} (trend : Bool) (p : UnitPath m) (j : Fin m) (t : UnitTime) :
    ∑ i : DeterministicIdx trend, egAffineCoeff trend p i j*(if i.val = 0 then 1 else (t:ℝ)) =
      engleGrangerAffinePathIntercept trend p j+(t:ℝ)*engleGrangerAffinePathSlope trend p j := by
  cases trend
  · change (∑ i : Fin 1, egAffineCoeff false p i j * (if i.val = 0 then 1 else (t:ℝ))) = _
    rw [Fin.sum_univ_one]
    simp [egAffineCoeff,engleGrangerAffinePathSlope]
  · change (∑ i : Fin 2, egAffineCoeff true p i j * (if i.val = 0 then 1 else (t:ℝ))) = _
    rw [Fin.sum_univ_two]
    simp [egAffineCoeff,mul_comm]

private theorem egAffine_cross_zero {m : ℕ} (trend : Bool) (p : UnitPath m)
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (i : DeterministicIdx trend) (j : Fin m) :
    unitPathCrossMoment (if i.val = 0 then (1:UnitPath 1) else clockPath 1 id)
      (selectPathCoordinates (fun _ : Fin 1 => j) (engleGrangerAffineResidualPath trend p)) 0 0 = 0 := by
  let v := engleGrangerAffineResidualPath trend p
  have h := engleGranger_affine_residual_normal_moments trend hp j
  unfold unitPathCrossMoment
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    calc
      _ = ∫ t in (0:ℝ)..1, unitPathCoordinate v j t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        simp only [unitPathCoordinate,dite_eq_left ht]
        change 1*v (⟨t,ht⟩,j) = _
        exact one_mul _
      _ = 0 := h.1
  · have ht' : trend = true := by
      cases trend
      · exact False.elim (hi (congrArg Fin.val (Fin.eq_zero i)))
      · rfl
    rw [ite_eq_right hi]
    calc
      _ = ∫ t in (0:ℝ)..1, t*unitPathCoordinate v j t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        simp only [unitPathCoordinate,dite_eq_left ht]
        rfl
      _ = 0 := h.2 ht'

private theorem egAffine_sel_cross {m a b : ℕ} (p : UnitPath m)
    (I : Fin a → Fin m) (J : Fin b → Fin m) (i : Fin a) (j : Fin b) :
    unitPathCrossMoment (selectPathCoordinates I p) (selectPathCoordinates J p) i j =
      unitPathCrossMoment p p (I i) (J j) := by
  unfold unitPathCrossMoment
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [unitPathCoordinate,dite_eq_left ht]
  rfl

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.20. Direct continuous least squares on the full
first-stage design gives the same residual as first removing deterministic
terms and then fitting the remaining regressors. -/
theorem engleGranger_brownian_fit_fwl {m : ℕ} (trend : Bool) (p : UnitPath (m+1))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hG : IsUnit (engleGrangerFitLimit trend p).1.det) :
    engleGrangerBrownianResidualPath trend p = (brownianCointegratingResidual trend p).2 ∧
    (∀ j : Fin m, (engleGrangerBrownianDirectionPath trend p).1 j.succ =
      -((brownianCointegratingResidual trend p).1 j)) := by
  let v := engleGrangerAffineResidualPath trend p
  let C := egAffineCoeff trend p
  let Cx : Matrix (DeterministicIdx trend) (Fin m) ℝ := fun i j => C i j.succ
  let C0 : DeterministicIdx trend → ℝ := fun i => C i 0
  let A : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ :=
    Matrix.fromBlocks 1 0 (-Cxᵀ) 1
  let w : EngleGrangerFitIndex m trend → ℝ := Sum.elim (-C0) 0
  have hA : IsUnit A.det := by
    simp only [A,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,isUnit_one]
  have hv (j : Fin (m+1)) : Continuous (fun t : UnitTime => v (t,j)) :=
    engleGranger_affine_residual_path_continuous_time trend hp j
  have hD (t : UnitTime) : engleGrangerFitFeature trend v t = A *ᵥ engleGrangerFitFeature trend p t := by
    funext j
    rcases j with i | i
    · simp [A,Matrix.fromBlocks_mulVec,engleGrangerFitFeature,Function.comp_def]
    · change p (t,i.succ)-engleGrangerAffinePathIntercept trend p i.succ-
        (t:ℝ)*engleGrangerAffinePathSlope trend p i.succ = _
      have h := egAffineCoeff_grid_read trend p i.succ t
      have he : (A *ᵥ engleGrangerFitFeature trend p t) (Sum.inr i) =
          -(∑ j : DeterministicIdx trend, C j i.succ*(if j.val = 0 then 1 else (t:ℝ)))+p (t,i.succ) := by
        rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
        simp only [A,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.neg_apply,
          Cx,engleGrangerFitFeature,neg_mul,Finset.sum_neg_distrib]
        rw [show (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j*p (t,j.succ)) =
          ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun j => p (t,j.succ)) i from rfl,Matrix.one_mulVec]
        rfl
      rw [he,h]
      ring
  have hY (t : UnitTime) : v (t,0) = 1*p (t,0)+w ⬝ᵥ engleGrangerFitFeature trend p t := by
    change p (t,0)-engleGrangerAffinePathIntercept trend p 0-(t:ℝ)*engleGrangerAffinePathSlope trend p 0 = _
    unfold w dotProduct
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
      one_mul,engleGrangerFitFeature,neg_mul,Finset.sum_neg_distrib,C0]
    rw [egAffineCoeff_grid_read]
    ring
  have hEq := engleGranger_fit_limit_recode trend p v hp hv A w 1 hD hY
  have hR := engleGranger_brownian_residual_of_feature_recode trend p v hp hv hG A hA w 1 hD hY
  rw [one_smul] at hR
  let M := (engleGrangerFitLimit trend v).1
  let d := (engleGrangerFitLimit trend v).2
  let xx := selectPathCoordinates Fin.succ v
  let yy := selectPathCoordinates (fun _ : Fin 1 => 0) v
  let B := unitPathCrossMoment xx xx
  let g (i : Fin m) := unitPathCrossMoment xx yy i 0
  let E : Matrix (DeterministicIdx trend) (DeterministicIdx trend) ℝ :=
    M.submatrix Sum.inl Sum.inl
  have hMll (i : DeterministicIdx trend) (j : Fin m) : M (Sum.inl i) (Sum.inr j) = 0 :=
    egAffine_cross_zero trend p hp i j.succ
  have hMrl (i : Fin m) (j : DeterministicIdx trend) : M (Sum.inr i) (Sum.inl j) = 0 := by
    have hs : M (Sum.inr i) (Sum.inl j) = M (Sum.inl j) (Sum.inr i) := by
      unfold M engleGrangerFitLimit
      dsimp only
      simp only [unitPathCrossMoment,mul_comm]
    rw [hs,hMll]
  have hMrr (i j : Fin m) : M (Sum.inr i) (Sum.inr j) = B i j := by
    change unitPathCrossMoment (selectPathCoordinates (fun _ : Fin 1 => i.succ) v)
      (selectPathCoordinates (fun _ : Fin 1 => j.succ) v) 0 0 = _
    rw [egAffine_sel_cross]
    exact (egAffine_sel_cross v Fin.succ Fin.succ i j).symm
  have hdL (i : DeterministicIdx trend) : d (Sum.inl i) = 0 := egAffine_cross_zero trend p hp i 0
  have hdR (i : Fin m) : d (Sum.inr i) = g i := by
    change unitPathCrossMoment (selectPathCoordinates (fun _ : Fin 1 => i.succ) v)
      (selectPathCoordinates (fun _ : Fin 1 => 0) v) 0 0 = _
    rw [egAffine_sel_cross]
    exact (egAffine_sel_cross v Fin.succ (fun _ : Fin 1 => 0) i 0).symm
  have hBlock : M = Matrix.fromBlocks E 0 0 B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact hMll i j
    · exact hMrl i j
    · exact hMrr i j
  have hVec : d = Sum.elim (0 : DeterministicIdx trend → ℝ) g := by
    funext i
    rcases i with i | i
    · exact hdL i
    · exact hdR i
  have hM : IsUnit M.det := by
    unfold M
    rw [hEq]
    change IsUnit (A*(engleGrangerFitLimit trend p).1*Aᵀ).det
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (hA.mul hG).mul hA
  have hB : IsUnit B.det := by
    rw [hBlock,Matrix.det_fromBlocks_zero₂₁] at hM
    exact isUnit_of_mul_isUnit_right hM
  let b := B⁻¹ *ᵥ g
  have hβ : engleGrangerFitSolve (engleGrangerFitLimit trend v) = Sum.elim (0 : DeterministicIdx trend → ℝ) b := by
    change M⁻¹ *ᵥ d = _
    have h : M *ᵥ (Sum.elim (0 : DeterministicIdx trend → ℝ) b) = d := by
      rw [hBlock,hVec,Matrix.fromBlocks_mulVec]
      simp [Matrix.zero_mulVec,Function.comp_def,b,Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hB,Matrix.one_mulVec]
      congr 1
      funext i
      simp [Matrix.mulVec,dotProduct]
    rw [← h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hM,Matrix.one_mulVec]
  have hResid : engleGrangerBrownianResidualPath trend v = (brownianCointegratingResidual trend p).2 := by
    apply lp.ext
    funext t
    have ht : t = (t.1,0) := Prod.ext rfl (Fin.eq_zero t.2)
    rw [ht]
    change engleGrangerFitResidualPath trend (v,engleGrangerFitSolve (engleGrangerFitLimit trend v)) (t.1,0) = _
    rw [hβ]
    have ht0 : engleGrangerFitTime (Sum.elim (0 : DeterministicIdx trend → ℝ) b) = 0 := by
      simp only [engleGrangerFitTime,Sum.elim_inl,Pi.zero_apply,dite_eq_ite,ite_self]
    let c := engleGrangerFitResidualDirection (Sum.elim (0 : DeterministicIdx trend → ℝ) b)
    change (∑ j, c j • selectPathCoordinates (fun _ : Fin 1 => j) v) (t.1,0)-0-
      (t.1:ℝ)*engleGrangerFitTime (Sum.elim (0 : DeterministicIdx trend → ℝ) b) = _
    rw [ht0,mul_zero,sub_zero,sub_zero,lp.coeFn_sum,Finset.sum_apply]
    have hE (j : Fin (m+1)) : (c j • selectPathCoordinates (fun _ : Fin 1 => j) v) (t.1,0) = c j*v (t.1,j) := rfl
    simp_rw [hE]
    simp only [Fin.sum_univ_succ,c,engleGrangerFitResidualDirection,Fin.cases_zero,Fin.cases_succ,Sum.elim_inr,
      one_mul,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
    cases trend <;> rfl
  refine ⟨hR.symm.trans hResid,fun j => ?_⟩
  have hf := engleGranger_projection_recode (engleGrangerFitLimit trend p).1 A hG hA
    (engleGrangerFitLimit trend p).2 w 1
  have hβeq : Aᵀ *ᵥ (Sum.elim (0 : DeterministicIdx trend → ℝ) b) =
      engleGrangerFitSolve (engleGrangerFitLimit trend p)+w := by
    rw [← hβ,hEq]
    simpa only [engleGrangerFitSolve,one_smul] using hf
  have hRight := congrFun hβeq (Sum.inr j)
  have hRightEval : (Aᵀ *ᵥ (Sum.elim (0 : DeterministicIdx trend → ℝ) b)) (Sum.inr j) = b j := by
    simp [A,Matrix.fromBlocks_transpose,Matrix.fromBlocks_mulVec,Function.comp_def]
  rw [hRightEval] at hRight
  change b j = engleGrangerFitSolve (engleGrangerFitLimit trend p) (Sum.inr j)+0 at hRight
  rw [add_zero] at hRight
  change -(engleGrangerFitSolve (engleGrangerFitLimit trend p) (Sum.inr j)) =
    -((brownianCointegratingResidual trend p).1 j)
  rw [← hRight]
  cases trend <;> rfl

end Hansen_METRICS.Ch16
