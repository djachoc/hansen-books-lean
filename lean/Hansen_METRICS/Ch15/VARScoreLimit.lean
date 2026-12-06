import Hansen_METRICS.Ch15.VARConsistency
import Hansen_METRICS.Ch14.OLSScoreLimit
import Hansen_METRICS.Ch16.GaussianCovarianceTransforms

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open Hansen_PSE.Common Hansen_METRICS.Ch14
open scoped ENNReal Topology Matrix Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch15

/-- ECON Theorem 15.11. Equation-wise action of the inverse design moment
on the column-stacked score. -/
def varScoreBread {I J : Type*} [DecidableEq J] (B : Matrix I I ℝ) :
    Matrix (J × I) (J × I) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then B i.2 j.2 else 0

private lemma varScoreBread_transpose {I J : Type*} [DecidableEq J] (B : Matrix I I ℝ) :
    (varScoreBread (J := J) B)ᵀ = varScoreBread Bᵀ := by
  ext i j
  simp only [varScoreBread, Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := j.1)]

private lemma varScoreBread_action {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B : Matrix I I ℝ) (S : Matrix I J ℝ) :
    varScoreBread B *ᵥ (fun q => S q.2 q.1) = (fun q => (B * S) q.2 q.1) := by
  ext q
  simp [varScoreBread, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type]

/-- ECON Theorem 15.11. The rectangular sample normal equation on the
event of an invertible Gram matrix. -/
theorem varSample_coefficient_error {Ω I J : Type*} [Fintype I] [DecidableEq I]
    (X : ℤ → Ω → I → ℝ) (Z : ℤ → Ω → J → ℝ) (A : Matrix I J ℝ) (n : ℕ) (ω : Ω)
    (hdet : IsUnit (varSampleMoment X X n ω).det) :
    let E := fun t w => Z t w - Aᵀ *ᵥ X t w
    (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Z n ω - A =
      (varSampleMoment X X n ω)⁻¹ * varSampleMoment X E n ω := by
  intro E
  have hS : varSample E n ω = varSample Z n ω - varSample X n ω * A := by
    ext i j
    simp only [varSample, Matrix.of_apply, E, Pi.sub_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hCross : varSampleMoment X E n ω = varSampleMoment X Z n ω - varSampleMoment X X n ω * A := by
    simp only [varSampleMoment, hS, Matrix.mul_sub, ← Matrix.mul_assoc, smul_sub, Matrix.smul_mul]
  rw [hCross, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma varScore_normalized {Ω I J : Type*} [Fintype I] [Fintype J]
    (X : ℤ → Ω → I → ℝ) (E : ℤ → Ω → J → ℝ) (n : ℕ) (ω : Ω) :
    normalizedSampleSum14 (fun t w =>
      (WithLp.toLp 2 fun p : J × I => X t w p.2 * E t w p.1)) n ω =
    Real.sqrt (n : ℝ) •
      (WithLp.toLp 2 fun p : J × I => varSampleMoment X E n ω p.2 p.1) := by
  have hScale : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    have hn' := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    calc
      Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ =
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) ^ 2)⁻¹ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = _ := by field_simp [hn'.ne']
  ext p
  let f (k : ℕ) : EuclideanSpace ℝ (J × I) :=
    WithLp.toLp 2 fun q => X (k : ℤ) ω q.2 * E (k : ℤ) ω q.1
  let L : EuclideanSpace ℝ (J × I) →L[ℝ] ℝ := EuclideanSpace.proj p
  change (Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, f k) p =
    Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, X (k.val : ℤ) ω p.2 * E (k.val : ℤ) ω p.1)
  rw [show (∑ k ∈ Finset.range n, f k) p = ∑ k ∈ Finset.range n, f k p from
      map_sum L f (Finset.range n),
    Fin.sum_univ_eq_sum_range (fun k : ℕ => X (k : ℤ) ω p.2 * E (k : ℤ) ω p.1),
    ← mul_assoc, hScale]

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 15.11. A checked Gaussian limit for the score transfers to
the fitted VAR with the block action of the inverse design moment. -/
theorem var_limit_of_score_limit {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : ℤ → Ω → I → ℝ} {Z : ℤ → Ω → J → ℝ}
    (hX : ∀ t, Measurable (X t)) (hZ : ∀ t, Measurable (Z t)) (A : Matrix I J ℝ)
    {Q : Matrix I I ℝ} (hQ : Q.PosDef) {V : Matrix (J × I) (J × I) ℝ} (hV : V.PosSemidef)
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X X n ω) atTop (𝓝 Q))
    (hScore : TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (normalizedSampleSum14 (fun t ω => WithLp.toLp 2 fun p : J × I =>
        X t ω p.2 * (Z t ω - Aᵀ *ᵥ X t ω) p.1))
      atTop id (fun _ => P) (multivariateGaussian 0 V)) :
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun n ω => Real.sqrt (n : ℝ) • (WithLp.toLp 2 fun p : J × I =>
        ((varSampleMoment X X n ω)⁻¹ * varSampleMoment X Z n ω - A) p.2 p.1))
      atTop id (fun _ => P) (multivariateGaussian 0
        (varScoreBread Q⁻¹ * V * varScoreBread Q⁻¹)) := by
  let E := fun t ω => Z t ω - Aᵀ *ᵥ X t ω
  let q := varSampleMoment X X
  let s := normalizedSampleSum14 (fun t ω => WithLp.toLp 2 fun p : J × I => X t ω p.2 * E t ω p.1)
  let b := fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (WithLp.toLp 2 fun p : J × I =>
    ((q n ω)⁻¹ * varSampleMoment X Z n ω - A) p.2 p.1)
  let act := fun w : EuclideanSpace ℝ (J × I) × Matrix I I ℝ =>
    WithLp.toLp 2 (varScoreBread w.2 *ᵥ w.1.ofLp)
  let z := fun n ω => act (s n ω, (q n ω)⁻¹)
  let rem := fun n ω => b n ω - z n ω
  have hInvMeas : Measurable (Inv.inv : Matrix I I ℝ → Matrix I I ℝ) := by
    rw [show (Inv.inv : Matrix I I ℝ → Matrix I I ℝ) =
      fun B => B.det⁻¹ • B.adjugate from funext fun B => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv]]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hInvA n : Measurable (fun ω => (q n ω)⁻¹) :=
    hInvMeas.comp (measurable_sampleMoment hX hX n)
  have hInvCont : ContinuousAt (Inv.inv : Matrix I I ℝ → Matrix I I ℝ) Q := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hQ.det_pos.ne'
  let vec := fun M : Matrix I I ℝ => WithLp.toLp 2 fun p : I × I => M p.1 p.2
  let unvec := fun v : EuclideanSpace ℝ (I × I) => Matrix.of fun i j => v (i,j)
  have hVec : Continuous vec :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))
  have hVecA n : AEMeasurable (fun ω => vec ((q n ω)⁻¹)) P := by
    exact (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p : I × I => (Matrix.measurable_iff.mp (hInvA n) p.1 p.2).aemeasurable)
  have hInv : TendstoInMeasure P (fun n ω => vec ((q n ω)⁻¹)) atTop (fun _ => vec Q⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hVecA n).aestronglyMeasurable)
    filter_upwards [hGram] with ω hω
    exact hVec.continuousAt.tendsto.comp (hInvCont.tendsto.comp hω)
  have hBread : Continuous (varScoreBread (I := I) (J := J)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun M : Matrix I I ℝ => if i.1 = j.1 then M i.2 j.2 else 0)
    by_cases h : i.1 = j.1
    · simp only [ite_eq_left h]
      exact ((continuous_apply j.2).comp (continuous_apply i.2) :
        Continuous (fun B : Matrix I I ℝ => B i.2 j.2))
    · simp only [ite_eq_right h]
      exact continuous_const
  have hAct : Continuous act := (PiLp.continuous_toLp 2 _).comp
    ((hBread.comp continuous_snd).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_fst))
  let action := fun v : EuclideanSpace ℝ (J × I) × EuclideanSpace ℝ (I × I) =>
    act (v.1, unvec v.2)
  have hUnvec : Continuous unvec := continuous_matrix fun i j => PiLp.continuous_apply 2 _ (i,j)
  have hAction : Continuous action := hAct.comp (continuous_fst.prodMk (hUnvec.comp continuous_snd))
  have hz : TendstoInDistribution (m := fun _ : ℕ => mΩ) z atTop
      (fun v => act (v, Q⁻¹)) (fun _ : ℕ => P) (multivariateGaussian 0 V) :=
    hScore.continuous_comp_prodMk_of_tendstoInMeasure_const hAction hInv hVecA
  have hb n : AEMeasurable (b n) P := by
    have hmat (i : I) (j : J) :
        Measurable (fun ω => ((q n ω)⁻¹ * varSampleMoment X Z n ω - A) i j) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact (Finset.measurable_sum _ (fun k _ =>
        (Matrix.measurable_iff.mp (hInvA n) i k).mul
          (Matrix.measurable_iff.mp (measurable_sampleMoment hX hZ n) k j))).sub_const _
    have hb0 : AEMeasurable (fun ω => (WithLp.toLp 2 fun p : J × I =>
        ((q n ω)⁻¹ * varSampleMoment X Z n ω - A) p.2 p.1)) P :=
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun p : J × I => hmat p.2 p.1)).aemeasurable
    exact hb0.const_smul (Real.sqrt (n : ℝ))
  have hremM n : AEMeasurable (rem n) P := (hb n).sub (hz.forall_aemeasurable n)
  have hrem : TendstoInMeasure P rem atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hremM n).aestronglyMeasurable)
    filter_upwards [hGram] with ω hω
    apply (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (J × I)))).congr'
    have hdet : Tendsto (fun n => (q n ω).det) atTop (𝓝 Q.det) :=
      continuous_id.matrix_det.continuousAt.tendsto.comp hω
    filter_upwards [hdet.eventually (lt_mem_nhds hQ.det_pos)] with n hn
    have hd : IsUnit (q n ω).det := Ne.isUnit (ne_of_gt hn)
    have heq := varSample_coefficient_error X Z A n ω hd
    change 0 = b n ω - z n ω
    symm
    rw [sub_eq_zero]
    change Real.sqrt (n : ℝ) • (WithLp.toLp 2 fun p : J × I =>
      ((q n ω)⁻¹ * varSampleMoment X Z n ω - A) p.2 p.1) = act (s n ω, (q n ω)⁻¹)
    rw [heq, show s n ω = _ from varScore_normalized X E n ω]
    ext i
    change Real.sqrt (n : ℝ) * ((q n ω)⁻¹ * varSampleMoment X E n ω) i.2 i.1 =
      (varScoreBread (q n ω)⁻¹ *ᵥ
        (Real.sqrt (n : ℝ) • (fun p : J × I => varSampleMoment X E n ω p.2 p.1))) i
    rw [Matrix.mulVec_smul, varScoreBread_action, Pi.smul_apply, smul_eq_mul]
  have hsum := hz.add_of_tendstoInMeasure_const hrem hremM
  have hb' : TendstoInDistribution (m := fun _ : ℕ => mΩ) b atTop
      (fun v => act (v, Q⁻¹)) (fun _ => P) (multivariateGaussian 0 V) :=
    hsum.congr (fun n => .of_forall fun ω => by
      change z n ω + (b n ω - z n ω) = b n ω
      abel) (.of_forall fun v => add_zero _)
  let D := varScoreBread (J := J) Q⁻¹
  let L := (Matrix.toEuclideanLin D).toContinuousLinearMap
  have hSym : Qᵀ = Q := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hD : Dᵀ = D := by
    rw [show D = varScoreBread (J := J) Q⁻¹ from rfl, varScoreBread_transpose, Matrix.transpose_nonsing_inv, hSym]
  have hLaw : (multivariateGaussian 0 V).map (fun v => act (v, Q⁻¹)) =
      multivariateGaussian 0 (D * V * D) := by
    change (multivariateGaussian 0 V).map L = _
    rw [Ch16.multivariateGaussian_zero_map_matrix hV D, hD]
  refine ⟨hb'.forall_aemeasurable, aemeasurable_id, ?_⟩
  have heq : (⟨(multivariateGaussian 0 V).map (fun v => act (v, Q⁻¹)),
    isProbabilityMeasure_map_of_aemeasurable hb'.aemeasurable_limit⟩ : ProbabilityMeasure _) =
      ⟨(multivariateGaussian 0 (D * V * D)).map id, inferInstance⟩ :=
    Subtype.ext (by simpa only [Measure.map_id] using hLaw)
  rw [← heq]
  exact hb'.tendsto

end Hansen_METRICS.Ch15
