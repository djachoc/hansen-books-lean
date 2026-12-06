import Hansen_METRICS.Ch16.VARJointScoreVersion
import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch16.MartingaleFunctionalLimit
import Mathlib.Analysis.Matrix.Order

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Hansen_METRICS.Ch14 Matrix
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

abbrev VectorVARShortIndex (m p : ℕ) := Fin m × (Fin p × Fin m)

abbrev VectorVARJointLength (m p : ℕ) := Fintype.card (VectorVARScoreIndex m p)

private def vectorVARInnovationIndex (m p : ℕ) (i : Fin m) : Fin (VectorVARJointLength m p) :=
  Fintype.equivFin (VectorVARScoreIndex m p) (Sum.inl i)

private def vectorVARLagScoreIndex (m p : ℕ) (i : VectorVARShortIndex m p) :
    Fin (VectorVARJointLength m p) :=
  Fintype.equivFin (VectorVARScoreIndex m p) (Sum.inr i)

private def coordinateRestriction {ι κ : Type*} [DecidableEq κ] (f : ι → κ) :
    Matrix ι κ ℝ := fun i j => if j = f i then 1 else 0

private theorem coordinateRestriction_mul {ι κ τ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (M : Matrix κ τ ℝ) :
    coordinateRestriction f * M = M.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply,coordinateRestriction,ite_mul]

private theorem mul_coordinateRestriction_transpose {ι κ τ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (M : Matrix τ κ ℝ) :
    M * (coordinateRestriction f)ᵀ = M.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply,coordinateRestriction,mul_ite]

private theorem coordinateRestriction_mulVec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (v : κ → ℝ) :
    coordinateRestriction f *ᵥ v = v ∘ f := by
  funext i
  simp [Matrix.mulVec,dotProduct,coordinateRestriction,ite_mul]

private theorem coordinateRestriction_covariance {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (M : Matrix κ κ ℝ) :
    coordinateRestriction f * M * (coordinateRestriction f)ᵀ = M.submatrix f f := by
  rw [coordinateRestriction_mul,mul_coordinateRestriction_transpose]
  rfl

private theorem vectorVAR_score_coord_innovation {Ω : Type*} {m p : ℕ} (Y e : VectorSeries Ω m)
    (t : ℤ) (ω : Ω) (i : Fin m) :
    (vectorVARInnovationScore p Y e t ω).ofLp (vectorVARInnovationIndex m p i) = (e t ω).ofLp i := by
  let η := Fintype.equivFin (VectorVARScoreIndex m p)
  change Sum.elim (e t ω).ofLp (fun j => vectorDifferenceLag Y t ω j.2 * (e t ω).ofLp j.1)
    (η.symm (η (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem vectorVAR_score_coord_lag {Ω : Type*} {m p : ℕ} (Y e : VectorSeries Ω m)
    (t : ℤ) (ω : Ω) (i : VectorVARShortIndex m p) :
    (vectorVARInnovationScore p Y e t ω).ofLp (vectorVARLagScoreIndex m p i) =
      vectorDifferenceLag Y t ω i.2 * (e t ω).ofLp i.1 := by
  let η := Fintype.equivFin (VectorVARScoreIndex m p)
  change Sum.elim (e t ω).ofLp (fun j => vectorDifferenceLag Y t ω j.2 * (e t ω).ofLp j.1)
    (η.symm (η (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- ECON Theorem 16.16. The instantaneous covariance of the stationary innovation-lag score. -/
def vectorVARLagScoreCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (p : ℕ) (Y e : VectorSeries Ω m) :
    Matrix (VectorVARShortIndex m p) (VectorVARShortIndex m p) ℝ :=
  fun i j => ∫ ω, vectorDifferenceLag Y 0 ω i.2 * (e 0 ω).ofLp i.1 *
    (vectorDifferenceLag Y 0 ω j.2 * (e 0 ω).ofLp j.1) ∂P

/-- ECON Theorem 16.16. The normalized stationary lag score before multiplication by the inverse Gram. -/
def vectorVARLagScore {Ω : Type*} {m : ℕ} (p : ℕ) (Y e : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (VectorVARShortIndex m p) :=
  WithLp.toLp 2 (fun i => (Real.sqrt n)⁻¹ * ∑ t : Fin n,
    vectorDifferenceLag Y ((t.val:ℤ)+p+1) ω i.2 * (e ((t.val:ℤ)+p+1) ω).ofLp i.1)

/-- ECON Theorem 16.16. Every finite real matrix preserves the stationary
ergodic martingale-difference property. -/
theorem vectorVAR_mds_linear_map {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m k : ℕ} {e : VectorSeries Ω m} {F : Filtration ℤ mΩ}
    (h : StationaryErgodicMDS P e F) (A : Matrix (Fin k) (Fin m) ℝ) :
    StationaryErgodicMDS P (fun t ω => (Matrix.toEuclideanLin A).toContinuousLinearMap (e t ω)) F := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hE : ErgodicProcess P (fun t ω => (e t ω).ofLp) := h.ergodic
  let f (z : ℕ → Fin m → ℝ) := (L (WithLp.toLp 2 (z 0))).ofLp
  have hf : Measurable f := (PiLp.continuous_ofLp 2 _).measurable.comp
    (L.continuous.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply 0)))
  have hV := theorem_14_5 (fun t => (PiLp.continuous_ofLp 2 _).measurable.comp (h.measurable t)) hE hf
  have hErg : Ergodic seriesTimeShift (timeSeriesLaw P (fun t ω => L (e t ω))) := by
    change ErgodicProcess P (fun t ω => (L (e t ω)).ofLp)
    simpa only [f,Nat.cast_zero,sub_zero,Function.comp_apply,WithLp.toLp_ofLp] using hV
  refine ⟨fun t => L.continuous.measurable.comp (h.measurable t),
    fun t => L.continuous.measurable.comp (h.adapted t),
    fun t => L.comp_memLp' (h.square_integrable t),?_,hErg.toMeasurePreserving,hErg⟩
  intro t
  refine (L.comp_condExp_comm (m := F (t-1)) ((h.square_integrable t).integrable (by norm_num))).symm.trans ?_
  filter_upwards [h.zero_conditional_mean t] with ω hw
  change L ((P[e t | F (t-1)]) ω) = 0
  rw [hw,Pi.zero_apply,map_zero]

/-- ECON Theorem 16.16. Applying a matrix to every innovation maps the
normalized partial-sum path by the same spatial transformation. -/
theorem vectorVAR_normalized_path_map {Ω : Type*} {m k : ℕ} (e : VectorSeries Ω m)
    (A : Matrix (Fin k) (Fin m) ℝ) (n : ℕ) (ω : Ω) :
    normalizedPartialSumPath (fun t w => (Matrix.toEuclideanLin A).toContinuousLinearMap (e t w)) n ω =
      brownianSpatialMap A (normalizedPartialSumPath e n ω) := by
  apply lp.ext
  funext x
  let i := (seriesGridIndex n x.1).val
  let Make := (Matrix.toEuclideanLin A).toContinuousLinearMap
  change ((Real.sqrt n)⁻¹ • (∑ t : Fin i, Make (e ((t.val:ℤ)+1) ω))).ofLp x.2 =
    ∑ j : Fin m, A x.2 j * ((Real.sqrt n)⁻¹ • vectorPartialSum e i ω).ofLp j
  rw [← map_sum Make, ← map_smul]
  rfl

/-- ECON Theorem 16.16. Positive definite covariance is whitened by the
inverse of its symmetric positive square root. -/
theorem vectorVAR_covariance_whiten {m : ℕ} {Sigma : Matrix (Fin m) (Fin m) ℝ} (hSigma : Sigma.PosDef) :
    let S := CFC.sqrt Sigma
    IsUnit S ∧ Sᵀ = S ∧ S*S = Sigma ∧ S⁻¹*Sigma*S⁻¹ᵀ = 1 := by
  intro S
  have hSquare : S*S = Sigma := CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg
  have hSymm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg Sigma).isSelfAdjoint.star_eq
  have hU : IsUnit S := isUnit_of_mul_isUnit_left (hSquare.symm ▸ hSigma.isUnit)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨hU,hSymm,hSquare,?_⟩
  rw [Matrix.transpose_nonsing_inv,hSymm,← hSquare,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,
    Matrix.one_mul,Matrix.mul_nonsing_inv _ hd]

private theorem vectorVAR_brownian_terminal_linearLaw {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix (Fin m) (Fin m) ℝ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw Sigma ν) (hSigma : Sigma.PosSemidef)
    (A : Matrix ι (Fin m) ℝ) :
    ν.map (fun p => WithLp.toLp 2 (A *ᵥ fun i => brownianTerminal i p)) =
      multivariateGaussian 0 (A*Sigma*Aᵀ) := by
  let f : UnitPath m → EuclideanSpace ℝ (Fin m) := fun p => WithLp.toLp 2 (fun i => brownianTerminal i p)
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_brownianTerminal i)
  let l := (Matrix.toEuclideanLin A).toContinuousLinearMap
  change ν.map (l ∘ f) = _
  rw [← Measure.map_map l.continuous.measurable hf]
  have hI := brownian_terminal_linearLaw hB hSigma (1 : Matrix (Fin m) (Fin m) ℝ)
  simp only [Matrix.one_mulVec,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one] at hI
  rw [hI]
  exact multivariateGaussian_zero_map_matrix hSigma A



/-- ECON Theorem 16.16. The shifted innovations prewhitened by the
inverse symmetric square root of the innovation covariance. -/
def vectorVARStandardInnovation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (p : ℕ) (e : VectorSeries Ω m) : VectorSeries Ω m :=
  fun t ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (seriesLagCovariance P e 0))⁻¹
    (e (t+(p:ℤ)) ω)

private theorem normalizedPath_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {e w : VectorSeries Ω m} (he : ∀ t, e t =ᵐ[P] w t) (n : ℕ) :
    normalizedPartialSumPath e n =ᵐ[P] normalizedPartialSumPath w n := by
  filter_upwards [ae_all_iff.mpr he] with ω hw
  unfold normalizedPartialSumPath vectorPartialSum
  simp_rw [hw]

/-- ECON Theorem 16.16. The standardized innovation path and raw lag
score have a joint limit with standard Brownian and centered Gaussian marginals. -/
theorem vectorVAR_joint_innovation_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hFourth : MemLp (e 0) 4 P) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (hS : (seriesLagCovariance P e 0).PosDef) :
    ∃ ν : Measure (UnitPath m × EuclideanSpace ℝ (VectorVARShortIndex m p)),
      IsProbabilityMeasure ν ∧ IsVectorBrownianPathLaw 1 (ν.map Prod.fst) ∧
      ν.map Prod.snd = multivariateGaussian 0 (vectorVARLagScoreCovariance P p Y e) ∧
      WeakConvergesOuter (fun _ => P)
        (fun n ω => (normalizedPartialSumPath (vectorVARStandardInnovation P p e) n ω,
          vectorVARLagScore p Y e n ω)) ν := by
  obtain ⟨W,hW,hEq⟩ := vectorVAR_joint_score_version hM hY hAR hBound hFourth
  let W' : VectorSeries Ω (VectorVARJointLength m p) := fun t => W (t+(p:ℤ))
  let Sigma := seriesLagCovariance P e 0
  let Ξ := seriesLagCovariance P W 0
  let S := CFC.sqrt Sigma
  let E := coordinateRestriction (vectorVARInnovationIndex m p)
  let B := coordinateRestriction (vectorVARLagScoreIndex m p)
  let A := S⁻¹*E
  let Γ := vectorVARLagScoreCovariance P p Y e
  have hW' : StationaryErgodicMDS P W' (adfShiftedFiltration F (p:ℤ)) :=
    adf_stationaryMDS_shift hW (p:ℤ)
  obtain ⟨ν₀,hB₀,hF₀⟩ := theorem_16_1 W' (adfShiftedFiltration F (p:ℤ)) hW'
  have hB : IsVectorBrownianPathLaw Ξ ν₀ := by
    change IsVectorBrownianPathLaw (seriesLagCovariance P W 0) ν₀
    rw [← adf_lagZeroCovariance_shift hW (p:ℤ)]
    exact hB₀
  let _ : IsProbabilityMeasure ν₀ := hB.probability
  have hΞ : Ξ.PosSemidef := stationaryMDS_lagZero_posSemidef hW
  have hE : E*Ξ*Eᵀ = Sigma := by
    rw [coordinateRestriction_covariance]
    ext i j
    change (∫ ω, (W 0 ω).ofLp (vectorVARInnovationIndex m p i) *
      (W 0 ω).ofLp (vectorVARInnovationIndex m p j) ∂P) = _
    apply integral_congr_ae
    filter_upwards [hEq 0] with ω hw
    rw [hw,vectorVAR_score_coord_innovation,vectorVAR_score_coord_innovation,neg_zero]
  have hG : B*Ξ*Bᵀ = Γ := by
    rw [coordinateRestriction_covariance]
    ext i j
    change (∫ ω, (W 0 ω).ofLp (vectorVARLagScoreIndex m p i) *
      (W 0 ω).ofLp (vectorVARLagScoreIndex m p j) ∂P) = _
    apply integral_congr_ae
    filter_upwards [hEq 0] with ω hw
    rw [hw,vectorVAR_score_coord_lag,vectorVAR_score_coord_lag]
  have hA : A*Ξ*Aᵀ = 1 := by
    calc
      _ = S⁻¹*(E*Ξ*Eᵀ)*S⁻¹ᵀ := by simp only [A,transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hE]; exact (vectorVAR_covariance_whiten hS).2.2.2
  let G (x : UnitPath (VectorVARJointLength m p)) : EuclideanSpace ℝ (VectorVARShortIndex m p) :=
    WithLp.toLp 2 (B *ᵥ fun i => brownianTerminal i x)
  let ψ (x : UnitPath (VectorVARJointLength m p)) := (brownianSpatialMap A x,G x)
  have hGcont : Continuous G := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((lp.evalCLM ℝ (fun _ : UnitTime × Fin (VectorVARJointLength m p) => ℝ) ∞ (brownianEnd,j)).continuous)
  have hψ : Continuous ψ := (brownianSpatialMap A).continuous.prodMk hGcont
  let ν := ν₀.map ψ
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hψ.measurable.aemeasurable).mpr inferInstance
  refine ⟨ν,hν,?_,?_,?_⟩
  · dsimp only [ν]
    rw [Measure.map_map measurable_fst hψ.measurable]
    change IsVectorBrownianPathLaw 1 (ν₀.map (brownianSpatialMap A))
    rw [← hA]
    exact vectorBrownianPathLaw_map_matrix hΞ hB A
  · dsimp only [ν]
    rw [Measure.map_map measurable_snd hψ.measurable]
    change ν₀.map G = _
    rw [vectorVAR_brownian_terminal_linearLaw hB hΞ B,hG]
  · have h := hF₀.continuous_comp hψ
    have hLeading (t : ℤ) : (fun ω => (Matrix.toEuclideanLin A).toContinuousLinearMap (W' t ω)) =ᵐ[P]
        vectorVARStandardInnovation P p e t := by
      filter_upwards [hEq (t+(p:ℤ))] with ω hw
      apply PiLp.ext
      intro i
      change (A *ᵥ (W' t ω).ofLp) i =
        (S⁻¹ *ᵥ (e (t+(p:ℤ)) ω).ofLp) i
      rw [show A = S⁻¹*E from rfl,← Matrix.mulVec_mulVec,coordinateRestriction_mulVec]
      congr 1
      funext j
      dsimp only [W',Function.comp_apply]
      rw [hw,vectorVAR_score_coord_innovation]
    have hPath (n : ℕ) : (fun ω => brownianSpatialMap A (normalizedPartialSumPath W' n ω)) =ᵐ[P]
        normalizedPartialSumPath (vectorVARStandardInnovation P p e) n := by
      filter_upwards [normalizedPath_congr_ae hLeading n] with ω hw
      rw [← vectorVAR_normalized_path_map]
      exact hw
    have hScore (n : ℕ) : (fun ω => G (normalizedPartialSumPath W' n ω)) =ᵐ[P]
        vectorVARLagScore p Y e n := by
      filter_upwards [ae_all_iff.mpr hEq] with ω hw
      apply PiLp.ext
      intro i
      change (B *ᵥ fun j => brownianTerminal j (normalizedPartialSumPath W' n ω)) i =
        (Real.sqrt n)⁻¹ * ∑ t : Fin n, vectorDifferenceLag Y ((t.val:ℤ)+p+1) ω i.2 *
          (e ((t.val:ℤ)+p+1) ω).ofLp i.1
      rw [coordinateRestriction_mulVec]
      have hn : (seriesGridIndex n brownianEnd).val = n := by
        simp [seriesGridIndex,brownianEnd]
      change (Real.sqrt n)⁻¹ *
        (vectorPartialSum W' (seriesGridIndex n brownianEnd).val ω).ofLp
          (vectorVARLagScoreIndex m p i) = _
      rw [hn]
      change (Real.sqrt n)⁻¹ * (EuclideanSpace.proj (𝕜 := ℝ) (vectorVARLagScoreIndex m p i))
        (∑ t : Fin n, W' ((t.val:ℤ)+1) ω) = _
      rw [map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      change (W ((t.val:ℤ)+1+p) ω).ofLp (vectorVARLagScoreIndex m p i) = _
      rw [show (t.val:ℤ)+1+p = (t.val:ℤ)+p+1 by omega,hw,vectorVAR_score_coord_lag]
    have hAE (n : ℕ) : (fun ω => ψ (normalizedPartialSumPath W' n ω)) =ᵐ[P]
        (fun ω => (normalizedPartialSumPath (vectorVARStandardInnovation P p e) n ω,
          vectorVARLagScore p Y e n ω)) :=
      ((hPath n).and (hScore n)).mono fun _ hω => Prod.ext hω.1 hω.2
    intro f
    refine (h f).congr fun n => ?_
    have hf := (hAE n).mono (fun ω hw => congrArg (fun z => ENNReal.ofReal (f z + ‖f‖)) hw)
    exact congrArg (fun c : ℝ≥0∞ => c.toReal - ‖f‖ * (P univ).toReal)
      (outerExpectation_congr_ae hf)

end Hansen_METRICS.Ch16
