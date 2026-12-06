import Hansen_METRICS.Ch16.EngleGrangerBrownianWhitening
import Hansen_METRICS.Ch16.EngleGrangerProjectionRecoding

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

private theorem egFitGrid_recode {m : ℕ} (trend : Bool) (n : ℕ)
    (p p' : UnitPath (m+1))
    (A : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ)
    (w : EngleGrangerFitIndex m trend → ℝ) (s : ℝ)
    (hD : ∀ t : UnitTime, engleGrangerFitFeature trend p' t = A *ᵥ engleGrangerFitFeature trend p t)
    (hY : ∀ t : UnitTime, p' (t,0) = s*p (t,0)+w ⬝ᵥ engleGrangerFitFeature trend p t) :
    let G := (engleGrangerFitGrid n trend p).1
    let v := (engleGrangerFitGrid n trend p).2
    engleGrangerFitGrid n trend p' = (A*G*Aᵀ,A *ᵥ (s • v+G *ᵥ w)) := by
  intro G v
  let X : Matrix (Fin n) (EngleGrangerFitIndex m trend) ℝ :=
    fun i j => engleGrangerFitFeature trend p (cointegratingGridTime n i) j
  let X' : Matrix (Fin n) (EngleGrangerFitIndex m trend) ℝ :=
    fun i j => engleGrangerFitFeature trend p' (cointegratingGridTime n i) j
  let y (i : Fin n) := p (cointegratingGridTime n i,0)
  let y' (i : Fin n) := p' (cointegratingGridTime n i,0)
  let d := (n:ℝ)⁻¹
  have hX : X' = X*Aᵀ := by
    ext i j
    change engleGrangerFitFeature trend p' (cointegratingGridTime n i) j = _
    rw [hD,Matrix.mul_apply,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hY' : y' = s • y + X *ᵥ w := by
    funext i
    change p' (cointegratingGridTime n i,0) = _
    rw [hY]
    change s*p (cointegratingGridTime n i,0)+_ = s*p (cointegratingGridTime n i,0)+_
    congr 1
    exact dotProduct_comm _ _
  change (d • (X'ᵀ*X'),d • (X'ᵀ *ᵥ y')) =
    (A*(d • (Xᵀ*X))*Aᵀ,A *ᵥ (s • (d • (Xᵀ *ᵥ y))+(d • (Xᵀ*X)) *ᵥ w))
  apply Prod.ext
  · change d • (X'ᵀ*X') = A*(d • (Xᵀ*X))*Aᵀ
    simp only [hX,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_assoc]
  · change d • (X'ᵀ *ᵥ y') =
      A *ᵥ (s • (d • (Xᵀ *ᵥ y))+(d • (Xᵀ*X)) *ᵥ w)
    rw [hX,hY',Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_smul]
    congr 1
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,Matrix.mulVec_mulVec,
      Matrix.smul_mulVec,smul_comm d s]

/-- ECON Theorem 16.20. An exact finite-grid feature recoding passes
to the continuous first-stage Gram and score. -/
theorem engleGranger_fit_limit_recode {m : ℕ} (trend : Bool)
    (p p' : UnitPath (m+1))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hp' : ∀ j, Continuous (fun t : UnitTime => p' (t,j)))
    (A : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ)
    (w : EngleGrangerFitIndex m trend → ℝ) (s : ℝ)
    (hD : ∀ t : UnitTime, engleGrangerFitFeature trend p' t = A *ᵥ engleGrangerFitFeature trend p t)
    (hY : ∀ t : UnitTime, p' (t,0) = s*p (t,0)+w ⬝ᵥ engleGrangerFitFeature trend p t) :
    let G := (engleGrangerFitLimit trend p).1
    let v := (engleGrangerFitLimit trend p).2
    engleGrangerFitLimit trend p' = (A*G*Aᵀ,A *ᵥ (s • v+G *ᵥ w)) := by
  intro G v
  let P := Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
    (EngleGrangerFitIndex m trend → ℝ)
  let R (z : P) := (A*z.1*Aᵀ,A *ᵥ (s • z.2+z.1 *ᵥ w))
  have hRC : Continuous R := by
    apply Continuous.prodMk
    · exact ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const)
    · have hLin : Continuous (fun z : P => s • z.2) := continuous_snd.const_smul s
      have hMul : Continuous (fun z : P => z.1 *ᵥ w) := continuous_fst.matrix_mulVec continuous_const
      exact (continuous_const (y := A)).matrix_mulVec (hLin.add hMul)
  have hP := engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp
  have hP' := engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp'
  have hBoth := hRC.continuousAt.tendsto.comp hP
  apply tendsto_nhds_unique hP'
  exact hBoth.congr fun n => (egFitGrid_recode trend n p p' A w s hD hY).symm

end Hansen_METRICS.Ch16
