import Hansen_METRICS.Ch07.ConsistencyAndCLT
import Hansen_METRICS.Ch14.StationarySums
import Hansen_PSE.Common.MultivariateGaussian

/-! # ECON Chapter 14: Transfer of a Score Limit to Least Squares -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open Hansen_PSE.Common
open scoped Matrix Matrix.Norms.Frobenius ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Hansen_METRICS.Ch14

private lemma elm_range_sum {k : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (j : Fin k) :
    (∑ t ∈ Finset.range n, f t) j = ∑ t ∈ Finset.range n, f t j := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Finset.sum_range_succ, PiLp.add_apply, ih]

private lemma ols_cross_decomposition {Ω : Type*} {k : ℕ} (Y : ℕ → Ω → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    (Ch07.sampleCross X Y n ω).ofLp =
      Ch07.sampleGram X n ω *ᵥ β.ofLp +
        (Ch07.sampleCross X (fun i w => Y i w - ⟪X i w, β⟫) n ω).ofLp := by
  ext j
  simp only [Ch07.sampleCross, Ch07.sampleGram, PiLp.smul_apply, elm_range_sum,
    Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, PiLp.inner_apply]
  rw [Finset.sum_comm]
  have hMain :
      (∑ i ∈ Finset.range n, ∑ k : Fin k, (n : ℝ)⁻¹ * (X i ω j * X i ω k) * β k) +
        (∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * ((Y i ω - ∑ k : Fin k, β k * X i ω k) * X i ω j)) =
        ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (Y i ω * X i ω j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTerm : (∑ l : Fin k, (n : ℝ)⁻¹ * (X i ω j * X i ω l) * β l) =
        (n : ℝ)⁻¹ * ((∑ l : Fin k, β l * X i ω l) * X i ω j) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hTerm]
    ring
  exact hMain.symm

/-- ECON Theorem 14.30. The sample Gram matrix is measurable up to a null set. -/
theorem aemeasurable_sampleGram14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (Ch07.sampleGram X n) P := by
  refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
  simp only [Ch07.sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  refine (Finset.aemeasurable_fun_sum (Finset.range n) fun t _ => ?_).const_mul _
  exact ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX t)).mul
    ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hX t))

/-- ECON Theorem 14.30. The total inverse of a real matrix is measurable. -/
theorem measurable_matrix_total_inverse {k : ℕ} :
    Measurable (Inv.inv : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  exact continuous_id.matrix_det.measurable.inv.mul
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)).measurable

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 14.30.
A Gaussian limit for the scaled regression score and convergence of the
sample Gram matrix transfer to the usual least-squares coefficient limit. -/
theorem ols_limit_of_score_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℤ → Ω → ℝ} {X : ℤ → Ω → EuclideanSpace ℝ (Fin k)}
    (hY : ∀ t, Measurable (Y t)) (hX : ∀ t, Measurable (X t))
    (β : EuclideanSpace ℝ (Fin k)) {Q scoreCov : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.PosDef) (hCov : scoreCov.PosSemidef)
    (hGram : TendstoInMeasure P (Ch07.sampleGram (fun i : ℕ => X i)) atTop (fun _ => Q))
    (hScore : TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (normalizedSampleSum14 (fun t ω => (Y t ω - ⟪X t ω, β⟫) • X t ω))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 scoreCov)) :
    TendstoInDistribution (m := fun _ : ℕ => mΩ) (fun n ω => Real.sqrt (n : ℝ) •
      (Ch07.olsEstimator (fun i : ℕ => Y i) (fun i : ℕ => X i) n ω - β))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (Q⁻¹ * scoreCov * Q⁻¹)) := by
  let x := fun i : ℕ => X (i : ℤ)
  let y := fun i : ℕ => Y (i : ℤ)
  let q := Ch07.sampleGram x
  let e := fun i ω => y i ω - ⟪x i ω, β⟫
  let s := normalizedSampleSum14 (fun t ω => (Y t ω - ⟪X t ω, β⟫) • X t ω)
  let b := fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator y x n ω - β)
  let act := fun w : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin k) ℝ =>
    WithLp.toLp 2 (w.2 *ᵥ w.1.ofLp)
  let z := fun n ω => act (s n ω, (q n ω)⁻¹)
  let r := fun n ω => b n ω - z n ω
  have hAct : Continuous act := (PiLp.continuous_toLp 2 _).comp
    (continuous_snd.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_fst))
  have hQinv : TendstoInMeasure P (fun n ω => (q n ω)⁻¹) atTop (fun _ => Q⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv) (Z := q) (c := Q)
      (Ch07.continuousAt_inv_of_posDef hQ) hGram
  have hQA (n : ℕ) : AEMeasurable (q n) P := aemeasurable_sampleGram14 (fun i => (hX i).aemeasurable) n
  have hInvA (n : ℕ) : AEMeasurable (fun ω => (q n ω)⁻¹) P := measurable_matrix_total_inverse.comp_aemeasurable (hQA n)
  let vec := fun M : Matrix (Fin k) (Fin k) ℝ => WithLp.toLp 2 fun p : Fin k × Fin k => M p.1 p.2
  let unvec := fun v : EuclideanSpace ℝ (Fin k × Fin k) => Matrix.of fun i j => v (i,j)
  let action := fun w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k × Fin k) =>
    act (w.1, unvec w.2)
  have hunvec : Continuous unvec := continuous_matrix fun i j => PiLp.continuous_apply 2 _ (i,j)
  have hAction : Continuous action := hAct.comp (continuous_fst.prodMk (hunvec.comp continuous_snd))
  have hVecA (n : ℕ) : AEMeasurable (fun ω => vec ((q n ω)⁻¹)) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun p =>
      ((hInvA n).eval p.1).eval p.2)
  have hVec : TendstoInMeasure P (fun n ω => vec ((q n ω)⁻¹)) atTop (fun _ => vec Q⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    exact fun p => (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQinv) p.1 p.2
  have hz : TendstoInDistribution (m := fun _ : ℕ => mΩ) z atTop
      (fun v => act (v, Q⁻¹)) (fun _ : ℕ => P) (multivariateGaussian 0 scoreCov) :=
    hScore.continuous_comp_prodMk_of_tendstoInMeasure_const hAction hVec hVecA
  have hZero (n : ℕ) (ω : Ω) (hd : IsUnit (q n ω).det) : r n ω = 0 := by
    have hCross := ols_cross_decomposition y x β n ω
    have hDiff : Ch07.olsEstimator y x n ω - β =
        WithLp.toLp 2 ((q n ω)⁻¹ *ᵥ (Ch07.sampleCross x e n ω).ofLp) := by
      ext i
      change ((q n ω)⁻¹ *ᵥ (Ch07.sampleCross x y n ω).ofLp) i - β i = _
      rw [hCross, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec, Pi.add_apply, add_sub_cancel_left]
    have hScale : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have hP : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ =
              Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) ^ 2)⁻¹ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
          _ = _ := by field_simp [hP.ne']
    have hNorm : Real.sqrt (n : ℝ) • Ch07.sampleCross x e n ω = s n ω := by
      change Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, e i ω • x i ω) = _
      rw [smul_smul, hScale]
      rfl
    apply sub_eq_zero.mpr
    change Real.sqrt (n : ℝ) • (Ch07.olsEstimator y x n ω - β) = act (s n ω, (q n ω)⁻¹)
    rw [hDiff, ← hNorm]
    ext i
    change Real.sqrt (n : ℝ) * ((q n ω)⁻¹ *ᵥ (Ch07.sampleCross x e n ω).ofLp) i =
      ((q n ω)⁻¹ *ᵥ (Real.sqrt (n : ℝ) • (Ch07.sampleCross x e n ω).ofLp)) i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hDet : TendstoInMeasure P (fun n ω => (q n ω).det) atTop (fun _ => Q.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det) (Z := q) (c := Q)
      continuous_id.matrix_det.continuousAt hGram
  have hr : TendstoInMeasure P r atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hDet ⊢
    intro ε hε
    have hlim := hDet (Q.det / 2) (half_pos hQ.det_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) ?_
    intro n
    apply measure_mono
    intro ω hω
    by_contra hFar
    have hNear : |(q n ω).det - Q.det| < Q.det / 2 := by
      simpa only [Real.norm_eq_abs] using not_le.mp hFar
    have hU : IsUnit (q n ω).det := Ne.isUnit (by linarith [(abs_lt.mp hNear).1, hQ.det_pos])
    have hContr : ε ≤ ‖r n ω - 0‖ := hω
    rw [hZero n ω hU, sub_self, norm_zero] at hContr
    exact hε.not_ge hContr
  have hC (n : ℕ) : AEMeasurable (Ch07.sampleCross x y n) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hY i).aemeasurable.smul (hX i).aemeasurable).const_smul (n : ℝ)⁻¹
  have hb (n : ℕ) : AEMeasurable (b n) P := by
    have hEst : AEMeasurable (Ch07.olsEstimator y x n) P :=
      hAction.measurable.comp_aemeasurable ((hC n).prodMk (hVecA n))
    exact (hEst.sub_const β).const_smul (Real.sqrt (n : ℝ))
  have hrA (n : ℕ) : AEMeasurable (r n) P := (hb n).sub (hz.forall_aemeasurable n)
  have hSum := hz.add_of_tendstoInMeasure_const hr hrA
  have hSeq : (fun n => z n + r n) = b := by
    funext n ω
    change z n ω + (b n ω - z n ω) = b n ω
    abel
  rw [hSeq] at hSum
  let L := ProbabilityTheory.matrixToEuclideanCLMRect Q⁻¹
  have hLimit : (fun v : EuclideanSpace ℝ (Fin k) => act (v, Q⁻¹) + 0) = L := by
    funext v
    rw [add_zero]
    ext i
    rfl
  rw [hLimit] at hSum
  have hSym : Qᵀ = Q := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hInvSym : (Q⁻¹)ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSym]
  have hLaw : (multivariateGaussian 0 scoreCov).map L = multivariateGaussian 0 (Q⁻¹ * scoreCov * Q⁻¹) := by
    rw [multivariateGaussian_map_clm L 0 hCov, map_zero, clmToMatrix_matrixToEuclideanCLMRect, hInvSym]
  refine ⟨hSum.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hProb : IsProbabilityMeasure ((multivariateGaussian 0 scoreCov).map L) :=
    isProbabilityMeasure_map_of_aemeasurable hSum.aemeasurable_limit
  have hEq : (⟨(multivariateGaussian 0 scoreCov).map L, hProb⟩ : ProbabilityMeasure _) =
      ⟨(multivariateGaussian 0 (Q⁻¹ * scoreCov * Q⁻¹)).map id, inferInstance⟩ :=
    Subtype.ext (by simpa only [Measure.map_id] using hLaw)
  rw [← hEq]
  exact hSum.tendsto

end Hansen_METRICS.Ch14
