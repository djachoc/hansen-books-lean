import Hansen_METRICS.Ch15.VARIdentification
import Hansen_METRICS.Ch14.ErgodicAverages
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

open Filter Function MeasureTheory StatLean.TimeSeries
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch15

/-- ECON Theorem 15.11. A data matrix whose rows list consecutive
observations starting at date zero. -/
def varSample {Ω I : Type*} (Z : ℤ → Ω → I → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) I ℝ :=
  Matrix.of fun t i => Z (t.val : ℤ) ω i

/-- ECON Theorem 15.11. The normalized cross moment of two data matrices. -/
def varSampleMoment {Ω I J : Type*} (X : ℤ → Ω → I → ℝ) (Y : ℤ → Ω → J → ℝ)
    (n : ℕ) (ω : Ω) : Matrix I J ℝ :=
  (n : ℝ)⁻¹ • ((varSample X n ω)ᵀ * varSample Y n ω)

private def lagHistory {m p : ℕ} (history : ℕ → Fin m → ℝ) :
    Option (Fin p × Fin m) → ℝ
  | none => 1
  | some ⟨j, i⟩ => history (j.val + 1) i

private lemma lagHistory_apply {Ω : Type*} {m p : ℕ} (Y : ℤ → Ω → Fin m → ℝ)
    (t : ℤ) (ω : Ω) :
    lagHistory (p := p) (fun k : ℕ => Y (t - k) ω) = varLagRegressor Y p t ω := by
  funext i
  cases i with
  | none => rfl
  | some pair =>
    rcases pair with ⟨j, k⟩
    simp [lagHistory, varLagRegressor, Nat.cast_add]

private lemma measurable_lagHistory {m p : ℕ} :
    Measurable (lagHistory (m := m) (p := p)) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | none => exact measurable_const
  | some pair =>
    rcases pair with ⟨j, i⟩
    exact (measurable_pi_apply (j.val + 1)).eval (a := i)

/-- ECON Theorem 15.9. Sample cross moments of measurable coordinates are measurable. -/
theorem measurable_sampleMoment {Ω I J : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → I → ℝ} {Y : ℤ → Ω → J → ℝ}
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (varSampleMoment X Y n) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  change Measurable (fun ω => (n : ℝ)⁻¹ *
    ∑ k : Fin n, X (k.val : ℤ) ω i * Y (k.val : ℤ) ω j)
  exact measurable_const.mul
    (Finset.measurable_sum _ fun k _ => (hX _).eval.mul (hY _).eval)

/-- ECON Theorem 15.9. Cross moments of measurable history readouts converge by the ergodic theorem. -/
theorem sampleMoment_tendsto_ae {Ω I J E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype I] [Fintype J] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hErg : Ch14.ErgodicProcess P Y)
    {f : (ℕ → E) → I → ℝ} {g : (ℕ → E) → J → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hInt : ∀ i j, Integrable (fun ω =>
      f (fun k : ℕ => Y (0 - k) ω) i * g (fun k : ℕ => Y (0 - k) ω) j) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n => varSampleMoment (fun t a => f (fun k : ℕ => Y (t - k) a))
        (fun t a => g (fun k : ℕ => Y (t - k) a)) n ω) atTop
      (𝓝 (Matrix.of fun i j => ∫ a,
        f (fun k : ℕ => Y (0 - k) a) i * g (fun k : ℕ => Y (0 - k) a) j ∂P)) := by
  have hEntry (i : I) (j : J) := Ch14.ergodicSampleMean_ae
    (Y := fun t ω => f (fun k : ℕ => Y (t - k) ω) i * g (fun k : ℕ => Y (t - k) ω) j)
    (fun t => (hf.comp (measurable_pi_iff.mpr fun k => hY (t - k))).eval.mul
      (hg.comp (measurable_pi_iff.mpr fun k => hY (t - k))).eval)
    (Ch14.theorem_14_5 hY hErg (hf.eval.mul hg.eval)) (hInt i j)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with ω hω
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [varSampleMoment, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, varSample, Matrix.of_apply, ← Fin.sum_univ_eq_sum_range] using hω i j

/-- ECON Theorem 15.9. Orthogonality of the vector error gives the population normal equations. -/
theorem var_normalEquation {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} {X : Ω → I → ℝ} {Y e : Ω → J → ℝ} (A : Matrix I J ℝ)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (he : ∀ j, MemLp (fun ω => e ω j) 2 P)
    (hE : ∀ i j, (∫ ω, X ω i * e ω j ∂P) = 0)
    (hY : ∀ ω j, Y ω j = e ω j + ∑ k, X ω k * A k j) :
    Ch02.gramMatrix P X * A = Matrix.of (fun i j => ∫ ω, X ω i * Y ω j ∂P) := by
  ext i j
  simp only [Matrix.mul_apply, Ch02.gramMatrix, Matrix.of_apply]
  have hh (ω : Ω) : X ω i * Y ω j =
      X ω i * e ω j + ∑ k, (X ω i * X ω k) * A k j := by
    rw [hY, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  have heI : Integrable (fun ω => X ω i * e ω j) P := by
    change Integrable ((fun ω => X ω i) * fun ω => e ω j) P
    exact (hX i).integrable_mul (he j)
  have hcI (k : I) : Integrable (fun ω => (X ω i * X ω k) * A k j) P := by
    simpa only [Pi.mul_apply] using ((hX i).integrable_mul (hX k)).mul_const (A k j)
  simp_rw [hh]
  rw [integral_add heI (integrable_finsetSum Finset.univ fun k _ => hcI k),
    hE, zero_add, integral_finsetSum Finset.univ fun k _ => hcI k]
  simp only [integral_mul_const]

private lemma sampleResidualMoment_eq {n I J : Type*} [Fintype n] [Fintype I]
    (X : Matrix n I ℝ) (E : Matrix n J ℝ) (D : Matrix I J ℝ) (c : ℝ) :
    c • ((E - X * D)ᵀ * (E - X * D)) =
      c • (Eᵀ * E) - (c • (Eᵀ * X)) * D -
        Dᵀ * (c • (Xᵀ * E)) + Dᵀ * (c • (Xᵀ * X)) * D := by
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
  abel

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 15.9. Least squares and the residual covariance estimator are
consistent for a strictly stationary ergodic VAR with finite second moments and
positive definite innovation covariance. The sample includes its presample lags. -/
theorem theorem_15_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m p : ℕ} {Y : ℤ → Ω → Fin m → ℝ} (A : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)
    (hY : ∀ t, Measurable (Y t)) (hErg : Ch14.ErgodicProcess P Y)
    (h₂ : ∀ t i, MemLp (fun ω => Y t ω i) 2 P)
    (hInnov : PositiveVectorInnovations P Y
      (fun t ω => Y t ω - Aᵀ *ᵥ varLagRegressor Y p t ω)) :
    let X := varLagRegressor Y p
    let e := fun t ω => Y t ω - Aᵀ *ᵥ X t ω
    let Ahat := fun n ω => (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Y n ω
    let ehat := fun n ω => varSample Y n ω - varSample X n ω * Ahat n ω
    TendstoInMeasure P Ahat atTop (fun _ => A) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((ehat n ω)ᵀ * ehat n ω))
        atTop (fun _ => Ch02.gramMatrix P (e 0)) := by
  intro X e Ahat ehat
  let readY := fun (hist : ℕ → Fin m → ℝ) => hist 0
  let readX := lagHistory (m := m) (p := p)
  let readE := fun (hist : ℕ → Fin m → ℝ) => readY hist - Aᵀ *ᵥ readX hist
  have hmY : Measurable readY := measurable_pi_apply 0
  have hmX : Measurable readX := measurable_lagHistory
  have hmE : Measurable readE := by
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun hist => readY hist j -
      ∑ i : Option (Fin p × Fin m), A i j * readX hist i)
    exact (hmY.eval (a := j)).sub (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_const (a := A i j)).mul (hmX.eval (a := i)))
  have hReadY (t : ℤ) (ω : Ω) : readY (fun k : ℕ => Y (t - k) ω) = Y t ω := by
    simp [readY]
  have hReadX (t : ℤ) (ω : Ω) : readX (fun k : ℕ => Y (t - k) ω) = X t ω :=
    lagHistory_apply Y t ω
  have hReadE (t : ℤ) (ω : Ω) : readE (fun k : ℕ => Y (t - k) ω) = e t ω := by
    simp only [readE, hReadY, hReadX, e]
  have hXLp (t : ℤ) (i : Option (Fin p × Fin m)) : MemLp (fun ω => X t ω i) 2 P := by
    cases i with
    | none => exact memLp_const 1
    | some pair => exact h₂ _ _
  let Q := Ch02.gramMatrix P (X 0)
  let R := Matrix.of fun i j => ∫ ω, X 0 ω i * Y 0 ω j ∂P
  let T := Matrix.of fun i j => ∫ ω, X 0 ω i * e 0 ω j ∂P
  let S := Ch02.gramMatrix P (e 0)
  have hQ : Q.PosDef := (theorem_15_8 h₂ hInnov p 0).1
  have hT0 (i : Option (Fin p × Fin m)) (j : Fin m) : (∫ ω, X 0 ω i * e 0 ω j ∂P) = 0 := by
    cases i with
    | none => simpa [X, e, varLagRegressor, Pi.sub_apply] using hInnov.mean_zero 0 j
    | some pair =>
      rcases pair with ⟨k, i⟩
      have hk : 0 < (k : ℤ) + 1 := by omega
      exact hInnov.past_orthogonal _ _ (by omega) i j
  have hR : Q * A = R := by
    apply var_normalEquation A (hXLp 0) (hInnov.memLp 0) hT0
    intro ω j
    simp only [Pi.sub_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    rw [show ∑ k, A k j * X 0 ω k = ∑ k, X 0 ω k * A k j by simp only [mul_comm]]
    ring
  have hQae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X X n ω) atTop (𝓝 Q) := by
    simpa only [Q, Ch02.gramMatrix, hReadX] using
      sampleMoment_tendsto_ae hY hErg hmX hmX
        (fun i j => by
          simp_rw [hReadX]
          change Integrable ((fun ω => X 0 ω i) * fun ω => X 0 ω j) P
          exact (hXLp 0 i).integrable_mul (hXLp 0 j))
  have hRae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X Y n ω) atTop (𝓝 R) := by
    simpa only [R, hReadX, hReadY] using
      sampleMoment_tendsto_ae hY hErg hmX hmY
        (fun i j => by
          simp_rw [hReadX, hReadY]
          change Integrable ((fun ω => X 0 ω i) * fun ω => Y 0 ω j) P
          exact (hXLp 0 i).integrable_mul (h₂ 0 j))
  have hTae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X e n ω) atTop (𝓝 T) := by
    simpa only [T, hReadX, hReadE] using
      sampleMoment_tendsto_ae hY hErg hmX hmE
        (fun i j => by
          simp_rw [hReadX, hReadE]
          change Integrable ((fun ω => X 0 ω i) * fun ω => e 0 ω j) P
          exact (hXLp 0 i).integrable_mul (hInnov.memLp 0 j))
  have hSae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment e e n ω) atTop (𝓝 S) := by
    simpa only [S, Ch02.gramMatrix, hReadE] using
      sampleMoment_tendsto_ae hY hErg hmE hmE
        (fun i j => by
          simp_rw [hReadE]
          change Integrable ((fun ω => e 0 ω i) * fun ω => e 0 ω j) P
          exact (hInnov.memLp 0 i).integrable_mul (hInnov.memLp 0 j))
  have hInv : ContinuousAt Inv.inv Q := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hQ.det_pos.ne'
  have hMul {I J K : Type} [Fintype J] :
      Continuous (fun B : Matrix I J ℝ × Matrix J K ℝ => B.1 * B.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hTrans {I J : Type} : Continuous (fun B : Matrix I J ℝ => Bᵀ) :=
    continuous_id.matrix_transpose
  have hAae : ∀ᵐ ω ∂P, Tendsto (fun n => Ahat n ω) atTop (𝓝 A) := by
    filter_upwards [hQae, hRae] with ω hq hr
    have ht : Tendsto (fun n => (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Y n ω)
        atTop (𝓝 (Q⁻¹ * R)) :=
      hMul.continuousAt.tendsto.comp ((hInv.tendsto.comp hq).prodMk_nhds hr)
    simpa only [comp_def, Ahat, ← hR,
      Matrix.nonsing_inv_mul_cancel_left Q A ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)] using ht
  have heq (n : ℕ) (ω : Ω) : varSample e n ω = varSample Y n ω - varSample X n ω * A := by
    ext i j
    simp only [varSample, Matrix.of_apply, e, Pi.sub_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hσeq (n : ℕ) (ω : Ω) :
      (n : ℝ)⁻¹ • ((ehat n ω)ᵀ * ehat n ω) =
        varSampleMoment e e n ω - (varSampleMoment X e n ω)ᵀ * (Ahat n ω - A) -
        (Ahat n ω - A)ᵀ * varSampleMoment X e n ω +
        (Ahat n ω - A)ᵀ * varSampleMoment X X n ω * (Ahat n ω - A) := by
    have h : ehat n ω = varSample e n ω - varSample X n ω * (Ahat n ω - A) := by
      simp only [ehat, heq, Matrix.mul_sub]
      abel
    rw [h, sampleResidualMoment_eq]
    simp only [varSampleMoment, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hCovAe : ∀ᵐ ω ∂P, Tendsto
      (fun (n : ℕ) => (n : ℝ)⁻¹ • ((ehat n ω)ᵀ * ehat n ω)) atTop (𝓝 S) := by
    filter_upwards [hQae, hTae, hSae, hAae] with ω hq ht hs ha
    have hd : Tendsto (fun n => Ahat n ω - A) atTop (𝓝 0) := by
      simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := A))
    let D := fun n => Ahat n ω - A
    let C := fun n => varSampleMoment X e n ω
    let G := fun n => varSampleMoment X X n ω
    have hdt : Tendsto (fun n => (D n)ᵀ) atTop (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ)) :=
      hTrans.continuousAt.tendsto.comp hd
    have hct : Tendsto (fun n => (C n)ᵀ) atTop (𝓝 Tᵀ) :=
      hTrans.continuousAt.tendsto.comp ht
    have ht₁ : Tendsto (fun n => (C n)ᵀ * D n) atTop (𝓝 (Tᵀ * (0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ))) :=
      hMul.continuousAt.tendsto.comp (hct.prodMk_nhds hd)
    have ht₂ : Tendsto (fun n => (D n)ᵀ * C n) atTop (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ * T)) :=
      hMul.continuousAt.tendsto.comp (hdt.prodMk_nhds ht)
    have hdg : Tendsto (fun n => (D n)ᵀ * G n) atTop (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ * Q)) :=
      hMul.continuousAt.tendsto.comp (hdt.prodMk_nhds hq)
    have ht₃ : Tendsto (fun n => (D n)ᵀ * G n * D n) atTop
        (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ * Q *
          (0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ))) :=
      hMul.continuousAt.tendsto.comp (hdg.prodMk_nhds hd)
    simpa only [comp_def, D, C, G, ← hσeq, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, add_zero] using ((hs.sub ht₁).sub ht₂).add ht₃
  have hmX' (t : ℤ) : Measurable (X t) := by
    simpa only [comp_def, hReadX] using hmX.comp (measurable_pi_iff.mpr fun k : ℕ => hY (t - k))
  have hmA (n : ℕ) : Measurable (Ahat n) := by
    have hq := measurable_sampleMoment hmX' hmX' n
    have hr := measurable_sampleMoment hmX' hY n
    have hi : Measurable (Inv.inv : Matrix (Option (Fin p × Fin m))
        (Option (Fin p × Fin m)) ℝ → Matrix (Option (Fin p × Fin m))
          (Option (Fin p × Fin m)) ℝ) := by
      have h := continuous_id.matrix_det.measurable.inv.smul
        (continuous_id.matrix_adjugate.measurable :
          Measurable (fun B : Matrix (Option (Fin p × Fin m)) (Option (Fin p × Fin m)) ℝ => B.adjugate))
      have hh : (Inv.inv : Matrix (Option (Fin p × Fin m)) (Option (Fin p × Fin m)) ℝ → _) =
          fun B => B.det⁻¹ • B.adjugate := funext fun B => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      exact hh ▸ h
    exact hMul.measurable.comp ((hi.comp hq).prodMk hr)
  refine ⟨tendstoInMeasure_of_tendsto_ae (fun n => (hmA n).aestronglyMeasurable) hAae, ?_⟩
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) hCovAe
  apply Measurable.aestronglyMeasurable
  have hSample {I : Type} {Z : ℤ → Ω → I → ℝ} (hm : ∀ t, Measurable (Z t)) :
      Measurable (varSample Z n) :=
    Matrix.measurable_iff.mpr fun i j => (hm _).eval
  have hEhat : Measurable (ehat n) := by
    have hYmat : Measurable (varSample Y n) := hSample (Z := Y) hY
    have hXmat : Measurable (varSample X n) := hSample (Z := X) hmX'
    have hFit : Measurable (fun ω => varSample X n ω * Ahat n ω) :=
      (hMul (I := Fin n) (J := Option (Fin p × Fin m)) (K := Fin m)).measurable.comp
        (hXmat.prodMk (hmA n))
    change Measurable (varSample Y n - fun ω => varSample X n ω * Ahat n ω)
    exact hYmat.sub hFit
  have hGram : Measurable (fun ω => (ehat n ω)ᵀ * ehat n ω) :=
    (hMul (I := Fin m) (J := Fin n) (K := Fin m)).measurable.comp
      (((hTrans (I := Fin n) (J := Fin m)).measurable.comp hEhat).prodMk hEhat)
  change Measurable ((n : ℝ)⁻¹ • fun ω => (ehat n ω)ᵀ * ehat n ω)
  exact hGram.const_smul _

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 15.9.
Projection-VAR form: least squares and the residual covariance estimator are consistent
when the error is only the VAR(p) projection error (orthogonal to the constant and the
`p` regressor lags), as in the book, which allows a misspecified VAR. -/
theorem theorem_15_9_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m p : ℕ} {Y : ℤ → Ω → Fin m → ℝ} (A : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)
    (hY : ∀ t, Measurable (Y t)) (hErg : Ch14.ErgodicProcess P Y)
    (h₂ : ∀ t i, MemLp (fun ω => Y t ω i) 2 P)
    (hInnov : PositiveVectorInnovations_window P Y
      (fun t ω => Y t ω - Aᵀ *ᵥ varLagRegressor Y p t ω) p) :
    let X := varLagRegressor Y p
    let e := fun t ω => Y t ω - Aᵀ *ᵥ X t ω
    let Ahat := fun n ω => (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Y n ω
    let ehat := fun n ω => varSample Y n ω - varSample X n ω * Ahat n ω
    TendstoInMeasure P Ahat atTop (fun _ => A) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((ehat n ω)ᵀ * ehat n ω))
        atTop (fun _ => Ch02.gramMatrix P (e 0)) := by
  intro X e Ahat ehat
  let readY := fun (hist : ℕ → Fin m → ℝ) => hist 0
  let readX := lagHistory (m := m) (p := p)
  let readE := fun (hist : ℕ → Fin m → ℝ) => readY hist - Aᵀ *ᵥ readX hist
  have hmY : Measurable readY := measurable_pi_apply 0
  have hmX : Measurable readX := measurable_lagHistory
  have hmE : Measurable readE := by
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun hist => readY hist j -
      ∑ i : Option (Fin p × Fin m), A i j * readX hist i)
    exact (hmY.eval (a := j)).sub (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_const (a := A i j)).mul (hmX.eval (a := i)))
  have hReadY (t : ℤ) (ω : Ω) : readY (fun k : ℕ => Y (t - k) ω) = Y t ω := by
    simp [readY]
  have hReadX (t : ℤ) (ω : Ω) : readX (fun k : ℕ => Y (t - k) ω) = X t ω :=
    lagHistory_apply Y t ω
  have hReadE (t : ℤ) (ω : Ω) : readE (fun k : ℕ => Y (t - k) ω) = e t ω := by
    simp only [readE, hReadY, hReadX, e]
  have hXLp (t : ℤ) (i : Option (Fin p × Fin m)) : MemLp (fun ω => X t ω i) 2 P := by
    cases i with
    | none => exact memLp_const 1
    | some pair => exact h₂ _ _
  let Q := Ch02.gramMatrix P (X 0)
  let R := Matrix.of fun i j => ∫ ω, X 0 ω i * Y 0 ω j ∂P
  let T := Matrix.of fun i j => ∫ ω, X 0 ω i * e 0 ω j ∂P
  let S := Ch02.gramMatrix P (e 0)
  have hQ : Q.PosDef := (theorem_15_8_window h₂ p hInnov 0).1
  have hT0 (i : Option (Fin p × Fin m)) (j : Fin m) : (∫ ω, X 0 ω i * e 0 ω j ∂P) = 0 := by
    cases i with
    | none => simpa [X, e, varLagRegressor, Pi.sub_apply] using hInnov.mean_zero 0 j
    | some pair =>
      rcases pair with ⟨k, i⟩
      have hk : 0 < (k : ℤ) + 1 := by omega
      have hkp : (k : ℤ) < p := by exact_mod_cast k.isLt
      exact hInnov.past_orthogonal _ _ (by omega) (by omega) i j
  have hR : Q * A = R := by
    apply var_normalEquation A (hXLp 0) (hInnov.memLp 0) hT0
    intro ω j
    simp only [Pi.sub_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    rw [show ∑ k, A k j * X 0 ω k = ∑ k, X 0 ω k * A k j by simp only [mul_comm]]
    ring
  have hQae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X X n ω) atTop (𝓝 Q) := by
    simpa only [Q, Ch02.gramMatrix, hReadX] using
      sampleMoment_tendsto_ae hY hErg hmX hmX
        (fun i j => by
          simp_rw [hReadX]
          change Integrable ((fun ω => X 0 ω i) * fun ω => X 0 ω j) P
          exact (hXLp 0 i).integrable_mul (hXLp 0 j))
  have hRae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X Y n ω) atTop (𝓝 R) := by
    simpa only [R, hReadX, hReadY] using
      sampleMoment_tendsto_ae hY hErg hmX hmY
        (fun i j => by
          simp_rw [hReadX, hReadY]
          change Integrable ((fun ω => X 0 ω i) * fun ω => Y 0 ω j) P
          exact (hXLp 0 i).integrable_mul (h₂ 0 j))
  have hTae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X e n ω) atTop (𝓝 T) := by
    simpa only [T, hReadX, hReadE] using
      sampleMoment_tendsto_ae hY hErg hmX hmE
        (fun i j => by
          simp_rw [hReadX, hReadE]
          change Integrable ((fun ω => X 0 ω i) * fun ω => e 0 ω j) P
          exact (hXLp 0 i).integrable_mul (hInnov.memLp 0 j))
  have hSae : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment e e n ω) atTop (𝓝 S) := by
    simpa only [S, Ch02.gramMatrix, hReadE] using
      sampleMoment_tendsto_ae hY hErg hmE hmE
        (fun i j => by
          simp_rw [hReadE]
          change Integrable ((fun ω => e 0 ω i) * fun ω => e 0 ω j) P
          exact (hInnov.memLp 0 i).integrable_mul (hInnov.memLp 0 j))
  have hInv : ContinuousAt Inv.inv Q := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hQ.det_pos.ne'
  have hMul {I J K : Type} [Fintype J] :
      Continuous (fun B : Matrix I J ℝ × Matrix J K ℝ => B.1 * B.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hTrans {I J : Type} : Continuous (fun B : Matrix I J ℝ => Bᵀ) :=
    continuous_id.matrix_transpose
  have hAae : ∀ᵐ ω ∂P, Tendsto (fun n => Ahat n ω) atTop (𝓝 A) := by
    filter_upwards [hQae, hRae] with ω hq hr
    have ht : Tendsto (fun n => (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Y n ω)
        atTop (𝓝 (Q⁻¹ * R)) :=
      hMul.continuousAt.tendsto.comp ((hInv.tendsto.comp hq).prodMk_nhds hr)
    simpa only [comp_def, Ahat, ← hR,
      Matrix.nonsing_inv_mul_cancel_left Q A ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)] using ht
  have heq (n : ℕ) (ω : Ω) : varSample e n ω = varSample Y n ω - varSample X n ω * A := by
    ext i j
    simp only [varSample, Matrix.of_apply, e, Pi.sub_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hσeq (n : ℕ) (ω : Ω) :
      (n : ℝ)⁻¹ • ((ehat n ω)ᵀ * ehat n ω) =
        varSampleMoment e e n ω - (varSampleMoment X e n ω)ᵀ * (Ahat n ω - A) -
        (Ahat n ω - A)ᵀ * varSampleMoment X e n ω +
        (Ahat n ω - A)ᵀ * varSampleMoment X X n ω * (Ahat n ω - A) := by
    have h : ehat n ω = varSample e n ω - varSample X n ω * (Ahat n ω - A) := by
      simp only [ehat, heq, Matrix.mul_sub]
      abel
    rw [h, sampleResidualMoment_eq]
    simp only [varSampleMoment, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hCovAe : ∀ᵐ ω ∂P, Tendsto
      (fun (n : ℕ) => (n : ℝ)⁻¹ • ((ehat n ω)ᵀ * ehat n ω)) atTop (𝓝 S) := by
    filter_upwards [hQae, hTae, hSae, hAae] with ω hq ht hs ha
    have hd : Tendsto (fun n => Ahat n ω - A) atTop (𝓝 0) := by
      simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := A))
    let D := fun n => Ahat n ω - A
    let C := fun n => varSampleMoment X e n ω
    let G := fun n => varSampleMoment X X n ω
    have hdt : Tendsto (fun n => (D n)ᵀ) atTop (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ)) :=
      hTrans.continuousAt.tendsto.comp hd
    have hct : Tendsto (fun n => (C n)ᵀ) atTop (𝓝 Tᵀ) :=
      hTrans.continuousAt.tendsto.comp ht
    have ht₁ : Tendsto (fun n => (C n)ᵀ * D n) atTop (𝓝 (Tᵀ * (0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ))) :=
      hMul.continuousAt.tendsto.comp (hct.prodMk_nhds hd)
    have ht₂ : Tendsto (fun n => (D n)ᵀ * C n) atTop (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ * T)) :=
      hMul.continuousAt.tendsto.comp (hdt.prodMk_nhds ht)
    have hdg : Tendsto (fun n => (D n)ᵀ * G n) atTop (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ * Q)) :=
      hMul.continuousAt.tendsto.comp (hdt.prodMk_nhds hq)
    have ht₃ : Tendsto (fun n => (D n)ᵀ * G n * D n) atTop
        (𝓝 ((0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ)ᵀ * Q *
          (0 : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ))) :=
      hMul.continuousAt.tendsto.comp (hdg.prodMk_nhds hd)
    simpa only [comp_def, D, C, G, ← hσeq, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, add_zero] using ((hs.sub ht₁).sub ht₂).add ht₃
  have hmX' (t : ℤ) : Measurable (X t) := by
    simpa only [comp_def, hReadX] using hmX.comp (measurable_pi_iff.mpr fun k : ℕ => hY (t - k))
  have hmA (n : ℕ) : Measurable (Ahat n) := by
    have hq := measurable_sampleMoment hmX' hmX' n
    have hr := measurable_sampleMoment hmX' hY n
    have hi : Measurable (Inv.inv : Matrix (Option (Fin p × Fin m))
        (Option (Fin p × Fin m)) ℝ → Matrix (Option (Fin p × Fin m))
          (Option (Fin p × Fin m)) ℝ) := by
      have h := continuous_id.matrix_det.measurable.inv.smul
        (continuous_id.matrix_adjugate.measurable :
          Measurable (fun B : Matrix (Option (Fin p × Fin m)) (Option (Fin p × Fin m)) ℝ => B.adjugate))
      have hh : (Inv.inv : Matrix (Option (Fin p × Fin m)) (Option (Fin p × Fin m)) ℝ → _) =
          fun B => B.det⁻¹ • B.adjugate := funext fun B => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      exact hh ▸ h
    exact hMul.measurable.comp ((hi.comp hq).prodMk hr)
  refine ⟨tendstoInMeasure_of_tendsto_ae (fun n => (hmA n).aestronglyMeasurable) hAae, ?_⟩
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) hCovAe
  apply Measurable.aestronglyMeasurable
  have hSample {I : Type} {Z : ℤ → Ω → I → ℝ} (hm : ∀ t, Measurable (Z t)) :
      Measurable (varSample Z n) :=
    Matrix.measurable_iff.mpr fun i j => (hm _).eval
  have hEhat : Measurable (ehat n) := by
    have hYmat : Measurable (varSample Y n) := hSample (Z := Y) hY
    have hXmat : Measurable (varSample X n) := hSample (Z := X) hmX'
    have hFit : Measurable (fun ω => varSample X n ω * Ahat n ω) :=
      (hMul (I := Fin n) (J := Option (Fin p × Fin m)) (K := Fin m)).measurable.comp
        (hXmat.prodMk (hmA n))
    change Measurable (varSample Y n - fun ω => varSample X n ω * Ahat n ω)
    exact hYmat.sub hFit
  have hGram : Measurable (fun ω => (ehat n ω)ᵀ * ehat n ω) :=
    (hMul (I := Fin m) (J := Fin n) (K := Fin m)).measurable.comp
      (((hTrans (I := Fin n) (J := Fin m)).measurable.comp hEhat).prodMk hEhat)
  change Measurable ((n : ℝ)⁻¹ • fun ω => (ehat n ω)ᵀ * ehat n ω)
  exact hGram.const_smul _

end Hansen_METRICS.Ch15
