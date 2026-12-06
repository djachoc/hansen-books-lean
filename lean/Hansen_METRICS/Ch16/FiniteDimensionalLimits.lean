import Hansen_METRICS.Ch16.MartingaleIncrementArray

/-! Finite-dimensional Gaussian limits for the partial sums of stationary martingale differences. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_METRICS.Ch14 Hansen_PSE.Common
open scoped Topology Matrix RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- The lag-zero second moment matrix of a martingale difference is its covariance matrix. -/
theorem stationaryMDS_lagZero_eq_covMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ ‹MeasurableSpace Ω›} (hM : StationaryErgodicMDS P e F) :
    seriesLagCovariance P e 0 = covMatrix (e 0) P := by
  have hMean : (∫ ω, e 0 ω ∂P) = 0 := by
    rw [← integral_condExp (F.le (0-1)) (f := e 0),
      integral_congr_ae (hM.zero_conditional_mean 0)]
    simp only [Pi.zero_apply, integral_zero]
  have hMeanCoord (i : Fin m) : (∫ ω, e 0 ω i ∂P) = 0 := by
    change (∫ ω, (EuclideanSpace.proj i) (e 0 ω) ∂P) = 0
    rw [(EuclideanSpace.proj i).integral_comp_comm ((hM.square_integrable 0).integrable (by norm_num)),
      hMean, map_zero]
  rw [covMatrix_eq_integral_outer]
  ext a b
  simp [seriesLagCovariance, hMeanCoord]

/-- The innovation covariance of a stationary martingale difference is positive semidefinite. -/
theorem stationaryMDS_lagZero_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ ‹MeasurableSpace Ω›} (hM : StationaryErgodicMDS P e F) :
    (seriesLagCovariance P e 0).PosSemidef := by
  rw [stationaryMDS_lagZero_eq_covMatrix hM]
  exact covMatrix_posSemidef (hM.square_integrable 0)

/-- ECON Result (16.2 Functional Central Limit Theorem). The quadratic form of a block-diagonal covariance is the sum of its block forms. -/
theorem block_quadratic {k m : ℕ} (l : Fin k → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin k × Fin m → ℝ) :
    let V : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
      fun ij ab => if ij.1 = ab.1 then l ij.1 * S ij.2 ab.2 else 0
    v ⬝ᵥ V *ᵥ v = ∑ j, l j * ((fun a => v (j,a)) ⬝ᵥ S *ᵥ (fun a => v (j,a))) := by
  classical
  intro V
  have hv (j : Fin k) (a : Fin m) : (V *ᵥ v) (j,a) = l j * (S *ᵥ (fun b => v (j,b))) a := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, V]
    rw [Finset.sum_eq_single j]
    · simp only [eq_self, ite_true, Finset.mul_sum, mul_assoc]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [dotProduct, Fintype.sum_prod_type, hv]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- A block-diagonal matrix of nonnegative multiples of a PSD matrix is PSD. -/
theorem weightedBlockCovariance_posSemidef {k m : ℕ} (l : Fin k → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (hl : ∀ j, 0 ≤ l j) (hS : S.PosSemidef) :
    let V : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
      fun ij ab => if ij.1 = ab.1 then l ij.1 * S ij.2 ab.2 else 0
    V.PosSemidef := by
  classical
  intro V
  apply Matrix.posSemidef_iff_dotProduct_mulVec.2
  constructor
  · change Vᴴ = V
    ext a b
    rw [Matrix.conjTranspose_apply, star_trivial]
    change (if b.1 = a.1 then l b.1 * S b.2 a.2 else 0) = if a.1 = b.1 then l a.1 * S a.2 b.2 else 0
    by_cases h : a.1 = b.1
    · have hS' : S b.2 a.2 = S a.2 b.2 := by
        have hs : Sᴴ = S := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hS).1
        have he := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A a.2 b.2) hs
        simpa only [Matrix.conjTranspose_apply, star_trivial] using he
      simp only [h.symm, eq_self, ite_true, hS']
    · simp only [h, Ne.symm h, ite_false]
  · intro v
    simp only [star_trivial]
    rw [show v ⬝ᵥ V *ᵥ v = _ from block_quadratic l S v]
    apply Finset.sum_nonneg
    intro j _
    simpa only [Pi.star_apply, star_trivial] using
      mul_nonneg (hl j) (hS.dotProduct_mulVec_nonneg (fun a => v (j,a)))

private theorem sum_between_prefixes {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ i : Fin b, f i.val) - (∑ i : Fin a, f i.val) = ∑ i ∈ Finset.Ico a b, f i := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, Finset.sum_range_sub_sum_range hab]
  apply Finset.sum_congr
  · ext i
    simp [and_comm]
  · simp

set_option maxHeartbeats 3800000 in
/-- ECON Result (16.2 finite-dimensional limit distributions of partial sum process).
The martingale increment vector converges to independent centered Gaussian
blocks scaled by the length of each time interval. -/
theorem result_16_2_finite_dimensional_limit_distributions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m k : ℕ} (e : VectorSeries Ω m)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    (r : Fin (k+1) → UnitTime) (hr : StrictMono r) :
    let S := seriesLagCovariance P e 0
    let V : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
      fun ij ab => if ij.1 = ab.1 then ((r ij.1.succ : ℝ) - (r ij.1.castSucc : ℝ)) * S ij.2 ab.2 else 0
    TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 (fun ij : Fin k × Fin m =>
        (Real.sqrt n)⁻¹ *
          ((vectorPartialSum e (seriesGridIndex n (r ij.1.succ)) ω).ofLp ij.2 -
           (vectorPartialSum e (seriesGridIndex n (r ij.1.castSucc)) ω).ofLp ij.2)))
      atTop id (fun _ => P) (multivariateGaussian 0 V) := by
  classical
  intro S V
  let l (j : Fin k) := (r j.succ : ℝ) - (r j.castSucc : ℝ)
  have hl (j : Fin k) : 0 ≤ l j := sub_nonneg.mpr (hr.monotone j.castSucc_le_succ)
  let Y (t : ℤ) (ω : Ω) := (e t ω).ofLp
  have hY (t : ℤ) : Measurable (Y t) := Measurable.of_eval fun a =>
    ((PiLp.continuous_apply 2 _ a).measurable.comp (hM.measurable t))
  have hE : ErgodicProcess P Y := hM.ergodic
  have hPast (t : ℤ) : pastSigma Y t ≤ F t := by
    apply iSup_le
    intro i
    have hi : Measurable[F t] (e i.val) := (hM.adapted i.val).mono (F.mono i.2) le_rfl
    have hm : Measurable[F t] (Y i.val) := by
      let _ : MeasurableSpace Ω := F t
      refine Measurable.of_eval fun a => ?_
      exact (PiLp.continuous_apply 2 _ a).measurable.comp hi
    exact hm.comap_le
  have hMean : (∫ ω, e 0 ω ∂P) = 0 := by
    rw [← integral_condExp (F.le (0-1)) (f := e 0),
      integral_congr_ae (hM.zero_conditional_mean 0)]
    simp only [Pi.zero_apply, integral_zero]
  have hS : S = covMatrix (e 0) P := stationaryMDS_lagZero_eq_covMatrix hM
  have hSpos : S.PosSemidef := stationaryMDS_lagZero_posSemidef hM
  have hVpos : V.PosSemidef := weightedBlockCovariance_posSemidef l S hl hSpos
  let Z (n : ℕ) (ω : Ω) := WithLp.toLp 2 (fun ij : Fin k × Fin m => (Real.sqrt n)⁻¹ *
    ((vectorPartialSum e (seriesGridIndex n (r ij.1.succ)) ω).ofLp ij.2 -
      (vectorPartialSum e (seriesGridIndex n (r ij.1.castSucc)) ω).ofLp ij.2))
  have hZ (n : ℕ) : Measurable (Z n) := by
    have hPartial (a : ℕ) : Measurable (vectorPartialSum e a) :=
      Finset.measurable_fun_sum _ (fun i _ => hM.measurable ((i.val : ℤ)+1))
    refine (MeasurableEquiv.toLp 2 (Fin k × Fin m → ℝ)).measurable.comp
      (Measurable.of_eval fun ij => ?_)
    have p : Measurable (fun z : EuclideanSpace ℝ (Fin m) => z ij.2) :=
      (PiLp.continuous_apply 2 _ ij.2).measurable
    exact ((p.comp (hPartial _)).sub (p.comp (hPartial _))).const_mul _
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hZ n).aemeasurable) measurable_id.aemeasurable
  intro v
  let vb (j : Fin k) := WithLp.toLp 2 (fun a : Fin m => v.ofLp (j,a))
  let B (j : Fin k) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := innerSL ℝ (vb j)
  let g (j : Fin k) (z : Fin m → ℝ) := B j (WithLp.toLp 2 z)
  have hg (j : Fin k) : Measurable (g j) :=
    (B j).continuous.measurable.comp ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable)
  have hLp (j : Fin k) (t : ℤ) : MemLp (g j ∘ Y t) 2 P :=
    (B j).comp_memLp' (hM.square_integrable t)
  have hZero (j : Fin k) (t : ℤ) : P[g j ∘ Y (t+1) | pastSigma Y t] =ᵐ[P] 0 := by
    have hVec : P[e (t+1) | F t] =ᵐ[P] 0 := by simpa only [add_sub_cancel_right] using hM.zero_conditional_mean (t+1)
    have hC : P[g j ∘ Y (t+1) | F t] =ᵐ[P] 0 := by
      have h := ((B j).comp_condExp_comm (m := F t)
        ((hM.square_integrable (t+1)).integrable (by norm_num))).symm
      refine h.trans ?_
      filter_upwards [hVec] with ω hw
      change B j ((P[e (t+1) | F t]) ω) = 0
      rw [hw, Pi.zero_apply, map_zero]
    exact (condExp_condExp_of_le (f := g j ∘ Y (t+1)) (hPast t) (F.le t)).symm.trans
      ((condExp_congr_ae hC).trans (EventuallyEq.of_eq condExp_zero))
  have hArray := grid_martingale_charFun hY hE hr.monotone g hg hLp hZero 1
  let σ := ∑ j, l j * ∫ ω, (g j (Y 0 ω))^2 ∂P
  have hMom (j : Fin k) : (∫ ω, (g j (Y 0 ω))^2 ∂P) = (vb j).ofLp ⬝ᵥ S *ᵥ (vb j).ofLp := by
    have hz : (∫ ω, g j (Y 0 ω) ∂P) = 0 := by
      change (∫ ω, B j (e 0 ω) ∂P) = 0
      rw [(B j).integral_comp_comm ((hM.square_integrable 0).integrable (by norm_num)), hMean, map_zero]
    change (∫ ω, ((g j ∘ Y 0) ω)^2 ∂P) = _
    rw [← variance_of_integral_eq_zero ((hg j).comp (hY 0)).aemeasurable hz, hS]
    exact variance_inner_eq_dotProduct_covMatrix (hM.square_integrable 0) (vb j)
  have hQ : v.ofLp ⬝ᵥ V *ᵥ v.ofLp = σ := by
    rw [show v.ofLp ⬝ᵥ V *ᵥ v.ofLp = _ from block_quadratic l S v.ofLp]
    simp only [σ, hMom, vb]
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun j _ => mul_nonneg (hl j) (integral_nonneg fun _ => sq_nonneg _)
  have hRhs : charFun (gaussianReal 0 σ.toNNReal) 1 = charFun (multivariateGaussian 0 V) v := by
    rw [charFun_multivariateGaussian hVpos, charFun_gaussianReal, hQ]
    simp [max_eq_left hσ]
  have hSplit (n : ℕ) (ω : Ω) (j : Fin k) :
      B j (vectorPartialSum e (seriesGridIndex n (r j.succ)) ω -
        vectorPartialSum e (seriesGridIndex n (r j.castSucc)) ω) =
      ∑ i ∈ Finset.Ico (seriesGridIndex n (r j.castSucc)).val
        (seriesGridIndex n (r j.succ)).val, g j (Y ((i : ℤ)+1) ω) := by
    simp only [map_sub, vectorPartialSum, map_sum]
    exact sum_between_prefixes (seriesGridIndex_mono n (hr.monotone j.castSucc_le_succ))
      (fun i => g j (Y ((i : ℤ)+1) ω))
  have hLhs (n : ℕ) : charFun (P.map (Z n)) v = charFun (P.map (fun ω => (Real.sqrt n)⁻¹ *
      ∑ j, ∑ i ∈ Finset.Ico (seriesGridIndex n (r j.castSucc)).val
        (seriesGridIndex n (r j.succ)).val, g j (Y ((i : ℤ)+1) ω))) 1 := by
    rw [charFun_map_eq_charFun_map_inner_one (hZ n).aemeasurable]
    congr 1
    apply congrArg (fun f : Ω → ℝ => P.map f)
    funext ω
    rw [real_inner_comm v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fintype.sum_prod_type, Z, Pi.star_apply,
      star_trivial]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hSplit n ω j]
    change (∑ a, ((Real.sqrt n)⁻¹ *
      ((vectorPartialSum e (seriesGridIndex n (r j.succ)) ω).ofLp a -
       (vectorPartialSum e (seriesGridIndex n (r j.castSucc)) ω).ofLp a)) * v.ofLp (j,a)) = _
    rw [show B j _ = ∑ a, (((vectorPartialSum e (seriesGridIndex n (r j.succ)) ω).ofLp a -
        (vectorPartialSum e (seriesGridIndex n (r j.castSucc)) ω).ofLp a)) * v.ofLp (j,a) by rfl,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simpa only [← hLhs, Measure.map_id, hRhs, σ, l] using hArray

end Hansen_METRICS.Ch16

