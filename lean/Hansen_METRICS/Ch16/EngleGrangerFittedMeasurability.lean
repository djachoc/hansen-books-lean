import Hansen_METRICS.Ch16.EngleGrangerFittedFirstStage
import Hansen_METRICS.Ch16.EngleGrangerFinitePredictor
import Hansen_METRICS.Ch16.EngleGrangerVectorInteriorLagL1
import Hansen_METRICS.Ch16.EngleGrangerSieveLimit

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

private theorem egMatrixInv_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]
  exact continuous_id.matrix_det.measurable.inv.mul
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)).measurable

private theorem egMeasurable_matrix_mul {Ω ι κ η : Type*} [MeasurableSpace Ω] [Fintype κ]
    {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ η ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω => A ω * B ω) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hB))

private theorem egMeasurable_matrix_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {A : Ω → Matrix ι κ ℝ} {v : Ω → κ → ℝ} (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun ω => A ω *ᵥ v ω) := by
  apply measurable_pi_iff.2
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp hv)

private theorem egMeasurable_dotProduct {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {x y : Ω → ι → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => x ω ⬝ᵥ y ω) := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hx).mul ((measurable_pi_apply i).comp hy)

theorem engleGranger_cointegrating_residual_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω (m+1)) (hY : ∀ t, Measurable (Y t)) (trend : Bool) (n : ℕ) (t : ℤ) :
    Measurable (fun ω => cointegratingResidual n trend (fun s => Y s ω) t) := by
  let J := Fin (if trend then 2 else 1) ⊕ Fin m
  let A (ω : Ω) : Matrix (Fin n) J ℝ := fun i => cointegratingDesign trend (fun t => Y t ω) ((i.val:ℤ)+1)
  let b (ω : Ω) (i : Fin n) : ℝ := (Y ((i.val:ℤ)+1) ω).ofLp 0
  have hObs (t : ℤ) (j : Fin (m+1)) : Measurable (fun ω => (Y t ω).ofLp j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp (hY t)
  have hDesign (t : ℤ) (j : J) : Measurable (fun ω => cointegratingDesign trend (fun t => Y t ω) t j) := by
    cases j with
    | inl k => exact measurable_const
    | inr k => exact hObs t k.succ
  have hA (i : Fin n) (j : J) : Measurable (fun ω => A ω i j) := hDesign _ _
  have hGram : Measurable (fun ω => (A ω)ᵀ*A ω) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun ω => ∑ k : Fin n, A ω k i * A ω k j)
    exact Finset.measurable_sum _ (fun k _ => (hA k i).mul (hA k j))
  have hInv : Measurable (fun ω => ((A ω)ᵀ*A ω)⁻¹) := egMatrixInv_measurable.comp hGram
  have hS : Measurable (fun ω => (A ω)ᵀ *ᵥ b ω) := by
    apply Measurable.of_eval
    intro j
    change Measurable (fun ω => ∑ i : Fin n, A ω i j * b ω i)
    exact Finset.measurable_sum _ (fun i _ => (hA i j).mul (hObs ((i.val:ℤ)+1) 0))
  have hCoef : Measurable (fun ω => cointegratingCoefficient n trend (fun t => Y t ω)) :=
    egMeasurable_matrix_mulVec hInv hS
  exact (hObs t 0).sub (egMeasurable_dotProduct (Measurable.of_eval (hDesign t)) hCoef)

theorem engleGranger_sample_schur_measurable {Ω : Type*} [MeasurableSpace Ω]
    (R : Ω → ℤ → ℝ) (hR : ∀ t, Measurable (fun ω => R ω t)) (N q : ℕ) (s : ℝ) :
    Measurable (fun ω => engleGrangerScalarMoments (n := N) (q := q) (R ω) s) := by
  let X (ω : Ω) := engleGrangerLagDesign q N (R ω)
  let y (ω : Ω) := adfResponse q N (R ω)
  let z (ω : Ω) : Matrix (Fin N) (Fin 1) ℝ := fun i _ => s*R ω ((i.val:ℤ)+q)
  let L (ω : Ω) := (z ω)ᵀ*(X ω)
  let I (ω : Ω) := ((X ω)ᵀ*(X ω))⁻¹
  let B (ω : Ω) := (X ω)ᵀ*(z ω)
  let d (ω : Ω) := (X ω)ᵀ *ᵥ y ω
  have hX : Measurable X := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (hR _).sub (hR _)
  have hy : Measurable y := Measurable.of_eval fun i => (hR _).sub (hR _)
  have hz : Measurable z := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    measurable_const.mul (hR _)
  have hTx : Measurable (fun ω => (X ω)ᵀ) := continuous_id.matrix_transpose.measurable.comp hX
  have hTz : Measurable (fun ω => (z ω)ᵀ) := continuous_id.matrix_transpose.measurable.comp hz
  have hL : Measurable L := egMeasurable_matrix_mul hTz hX
  have hI : Measurable I := egMatrixInv_measurable.comp (egMeasurable_matrix_mul hTx hX)
  have hB : Measurable B := egMeasurable_matrix_mul hTx hz
  have hd : Measurable d := egMeasurable_matrix_mulVec hTx hy
  have hZ : Measurable (fun ω => ((z ω)ᵀ*(z ω)) 0 0) :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp (egMeasurable_matrix_mul hTz hz))
  have hLI : Measurable (fun ω => L ω*I ω) := egMeasurable_matrix_mul hL hI
  have hLIB : Measurable (fun ω => (L ω*I ω*B ω) 0 0) :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp (egMeasurable_matrix_mul hLI hB))
  have hScore := (egMeasurable_matrix_mulVec hTz hy).sub (egMeasurable_matrix_mulVec hLI hd)
  have hV : Measurable (fun ω => (N:ℝ)⁻¹*(y ω ⬝ᵥ y ω)-(N:ℝ)⁻¹*(d ω ⬝ᵥ (I ω *ᵥ d ω))) :=
    (measurable_const.mul (egMeasurable_dotProduct hy hy)).sub
      (measurable_const.mul (egMeasurable_dotProduct hd (egMeasurable_matrix_mulVec hI hd)))
  exact (hZ.sub hLIB).prodMk (((measurable_pi_apply 0).comp hScore).prodMk hV)

theorem engleGranger_finite_predictor_measurable {Ω : Type*} [MeasurableSpace Ω] (γ : Ω → ℤ → ℝ)
    (hγ : ∀ h, Measurable (fun ω => γ ω h)) (q : ℕ) :
    Measurable (fun ω => engleGrangerFinitePredictor (γ ω) q) := by
  have hG : Measurable (fun ω => engleGrangerPopulationLagGram (γ ω) q) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hγ _
  exact egMeasurable_matrix_mulVec (egMatrixInv_measurable.comp hG) (Measurable.of_eval fun i => hγ _)

theorem engleGranger_direction_autocovariance_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (u : VectorSeries Ω m)
    (hu : ∀ t, Measurable (u t)) (h : ℕ) :
    Measurable (fun c : Fin m → ℝ => engleGrangerDirectionAutocovariance P u c h) := by
  let f (p : (Fin m → ℝ) × Ω) :=
    engleGrangerDirection p.1 (u 0 p.2)*engleGrangerDirection p.1 (u h p.2)
  have hv (t : ℤ) : Measurable (fun p : (Fin m → ℝ) × Ω => engleGrangerDirection p.1 (u t p.2)) := by
    unfold engleGrangerDirection
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul
      (((EuclideanSpace.proj i).continuous.measurable.comp (hu t)).comp measurable_snd)
  have hf : Measurable f := (hv 0).mul (hv h)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

end Hansen_METRICS.Ch16
