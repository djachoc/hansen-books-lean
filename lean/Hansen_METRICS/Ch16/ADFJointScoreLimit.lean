import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch16.BrownianEndpoint
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterFiniteProduct

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

private def scoreReadout {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ)
    (p : UnitPath (q+1)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (Q⁻¹ *ᵥ fun j => brownianTerminal j.succ p)

private theorem scoreReadout_continuous {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ) :
    Continuous (scoreReadout Q) := by
  let L := (Matrix.toEuclideanLin Q⁻¹).toContinuousLinearMap
  change Continuous (fun p => L (WithLp.toLp 2 fun j : Fin q => brownianTerminal j.succ p))
  refine L.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
  exact (lp.evalCLM ℝ (fun _ : UnitTime × Fin (q+1) => ℝ) ∞ (brownianEnd, j.succ)).continuous

private theorem finZeroRow_covariance {q : ℕ} (S : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (v : ℝ) (hv : 0 < v) (hS : S 0 0 = v) :
    let σ := Real.sqrt v
    let A : Matrix (Fin 1) (Fin (q+1)) ℝ := fun _ i => Fin.cases σ⁻¹ (fun _ => 0) i
    A * S * Aᵀ = 1 := by
  intro σ A
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  change (∑ k : Fin (q+1), (∑ l : Fin (q+1), A i l * S l k) * A j k) = _
  simp only [A, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero,
    add_zero, mul_zero, Matrix.one_apply, ite_eq_left hij, hS]
  have hs : σ ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [← Real.sq_sqrt hv.le]
  change σ⁻¹ * σ ^ 2 * σ⁻¹ = 1
  field_simp

private theorem finTailCovariance_map {q : ℕ} (S : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (U V : Matrix (Fin q) (Fin q) ℝ) (hV : ∀ i j, S i.succ j.succ = V i j)
    (hU : Uᵀ = U) :
    let A : Matrix (Fin q) (Fin (q+1)) ℝ := fun i j => Fin.cases 0 (U i) j
    A * S * Aᵀ = U * V * U := by
  intro A
  ext i j
  change (∑ k : Fin (q+1), (∑ l : Fin (q+1), A i l * S l k) * A j k) = (U * V * U) i j
  simp only [A, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, mul_zero, hV]
  have hU' (k : Fin q) : U j k = U k j := congrFun (congrFun hU k) j
  simp only [hU', Matrix.mul_apply]

private theorem partialSum_coord {Ω : Type*} {m : ℕ} (W : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) (j : Fin m) :
    (vectorPartialSum W n ω).ofLp j = ∑ i : Fin n, (W ((i.val : ℤ)+1) ω).ofLp j := by
  exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _

private def scalarContinuousToPath (f : C(UnitTime, ℝ)) : UnitPath 1 :=
  ⟨fun ti => f ti.1, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨ti, rfl⟩
    exact f.norm_coe_le_norm ti.1⟩⟩

private theorem scalarContinuousToPath_continuous : Continuous scalarContinuousToPath := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro f g
  simp only [dist_eq_norm]
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro ti
    change ‖(f - g) ti.1‖ ≤ ‖f - g‖
    exact (f-g).norm_coe_le_norm ti.1
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero
      (scalarContinuousToPath f - scalarContinuousToPath g) (t, (0 : Fin 1))

private def asADFContinuous {q : ℕ} (p : UnitPath (q + 1)) : C(UnitTime, ℝ) := by
  classical
  exact if h : ∀ j, Continuous (fun t : UnitTime => p (t,j)) then
    ⟨fun t => p (t,0), h 0⟩ else 0

private theorem adf_coordinate_path_indep {q : ℕ} {S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    {ν : Measure (UnitPath (q + 1))} (hB : IsVectorBrownianPathLaw S ν)
    (hPS : S.PosSemidef) (hS : ∀ j : Fin q, S 0 j.succ = 0) :
    IndepFun (fun p : UnitPath (q + 1) => scalarContinuousToPath (asADFContinuous p))
      (fun p j => brownianTerminal (Fin.succ j) p) ν := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let X : UnitTime → UnitPath (q + 1) → ℝ := fun t => brownianEval t 0
  let Y : Fin q → UnitPath (q + 1) → ℝ := fun j => brownianTerminal j.succ
  have hG : IsGaussianProcess (Sum.elim X Y) ν := by
    classical
    apply (vectorBrownian_isGaussianProcess_of_covariance hB).of_isGaussianProcess
    intro u
    rcases u with t | j
    · let I : Finset UnitTime := {t}
      let L : (I → EuclideanSpace ℝ (Fin (q + 1))) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.proj ⟨t, by simp [I]⟩)
      exact ⟨I,L,fun _ => rfl⟩
    · let I : Finset UnitTime := {brownianEnd}
      let L : (I → EuclideanSpace ℝ (Fin (q + 1))) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) j.succ).comp
          (ContinuousLinearMap.proj ⟨brownianEnd, by simp [I]⟩)
      exact ⟨I,L,fun _ => rfl⟩
  have hCov (t : UnitTime) (j : Fin q) : cov[X t,Y j;ν] = 0 := by
    change cov[brownianEval t 0,brownianEval brownianEnd j.succ;ν] = 0
    rw [vectorBrownian_covariance_eval_of_covariance hB hPS, hS, mul_zero]
  have hI := hG.indepFun_of_covariance_eq_zero
    (fun t => ((lp.evalCLM ℝ (fun _ : UnitTime × Fin (q + 1) => ℝ) ∞ (t,0)).continuous.measurable).aemeasurable)
    (fun j => (measurable_brownianTerminal j.succ).aemeasurable) hCov
  have hEq : (fun p t => X t p) =ᵐ[ν] (fun p t => asADFContinuous p t) := by
    filter_upwards [hB.continuous_paths] with p h
    funext t
    simp [asADFContinuous, h, X, brownianEval]
  have hC : IndepFun asADFContinuous (fun p j => Y j p) ν := by
    have hc : MeasurableSpace.comap (asADFContinuous (q := q)) inferInstance =
        MeasurableSpace.comap (fun p t => asADFContinuous (q := q) p t) inferInstance := by
      simp_rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
        MeasurableSpace.comap_comp, Function.comp_def]
      change _ = MeasurableSpace.comap (fun p t => asADFContinuous (q := q) p t) MeasurableSpace.pi
      simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
    change Indep (MeasurableSpace.comap asADFContinuous inferInstance)
      (MeasurableSpace.comap (fun p j => Y j p) inferInstance) ν
    rw [hc]
    exact hI.congr hEq (Filter.EventuallyEq.rfl)
  exact hC.comp scalarContinuousToPath_continuous.measurable measurable_id



private theorem adf_normalized_path_score_indep {q : ℕ}
    {S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} {ν : Measure (UnitPath (q + 1))}
    (hB : IsVectorBrownianPathLaw S ν) (hPS : S.PosSemidef)
    (hS : ∀ j : Fin q, S 0 j.succ = 0) (a : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) :
    IndepFun (brownianSpatialMap (fun _ : Fin 1 => fun i => Fin.cases a (fun _ => 0) i))
      (scoreReadout Q) ν := by
  let L := (Matrix.toEuclideanLin Q⁻¹).toContinuousLinearMap
  have hInd := (adf_coordinate_path_indep hB hPS hS).comp
    (continuous_const_smul a).measurable
    (L.continuous.measurable.comp (PiLp.continuous_toLp 2 (fun _ : Fin q => ℝ)).measurable)
  refine hInd.congr ?_ (Filter.EventuallyEq.rfl)
  filter_upwards [hB.continuous_paths] with p hp
  apply lp.ext
  funext ti
  change a * asADFContinuous p ti.1 =
      ∑ j : Fin (q + 1), Fin.cases a (fun _ => 0) j * p (ti.1,j)
  simp [asADFContinuous, hp, Fin.sum_univ_succ]

set_option maxHeartbeats 950000 in
/-- ECON Theorem 16.13. The standardized innovation path and the transformed short-run score have a
joint limit with standard Brownian and Gaussian marginals. Zero population
cross moments make the two limit variables independent. -/
theorem adf_joint_innovation_path_limit_with_independence {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P β Y e) (hCausal : StationaryCausalDifferenceAR P β Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s)
    (s : ℤ) :
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j => ∫ ω,
      differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P
    let σ := Real.sqrt (∫ ω, (e 0 ω)^2 ∂P)
    ∃ ν : Measure (UnitPath 1 × EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure ν ∧
      IsVectorBrownianPathLaw 1 (ν.map Prod.fst) ∧
      ν.map Prod.snd = multivariateGaussian 0 (ARShortRunCovariance P q Y e) ∧
      ((∀ j : Fin q, (∫ ω, differenceLags q Y 0 ω j * (e 0 ω)^2 ∂P) = 0) →
        IndepFun Prod.fst Prod.snd ν) ∧
      WeakConvergesOuter (fun _ => P) (fun n ω =>
        (σ⁻¹ • normalizedPartialSumPath (scalarAsVector fun t => e (t+s)) n ω,
          WithLp.toLp 2 (Q⁻¹ *ᵥ fun j => (Real.sqrt n)⁻¹ * ∑ i : Fin n,
            differenceLags q Y ((i.val : ℤ)+1+s) ω j * e ((i.val : ℤ)+1+s) ω))) ν := by
  intro Q σ
  let V : Matrix (Fin q) (Fin q) ℝ := fun i j => ∫ ω,
    differenceLags q Y 0 ω i * differenceLags q Y 0 ω j * (e 0 ω)^2 ∂P
  obtain ⟨W, hW, hEq⟩ := adf_score_has_martingale_version hM hY hD hCausal hMom
  let W' : VectorSeries Ω (q+1) := fun t => W (t+s)
  have hW' : StationaryErgodicMDS P W' (adfShiftedFiltration F s) :=
    adf_stationaryMDS_shift hW s
  let S := seriesLagCovariance P W 0
  obtain ⟨ν₀, hB₀, hFC⟩ := theorem_16_1 W' (adfShiftedFiltration F s) hW'
  have hB : IsVectorBrownianPathLaw S ν₀ := by
    change IsVectorBrownianPathLaw (seriesLagCovariance P W 0) ν₀
    rw [← adf_lagZeroCovariance_shift hW s]
    exact hB₀
  have hS0 : S 0 0 = ∫ ω, (e 0 ω)^2 ∂P := by
    apply integral_congr_ae
    filter_upwards [hEq 0] with ω hω
    change (W 0 ω).ofLp 0 * (W 0 ω).ofLp 0 = _
    rw [hω]
    simp only [adfInnovationScore, WithLp.ofLp_toLp, Fin.cons_zero, pow_two]
  have hSV (i j : Fin q) : S i.succ j.succ = V i j := by
    apply integral_congr_ae
    filter_upwards [hEq 0] with ω hω
    change (W 0 ω).ofLp i.succ * (W 0 ω).ofLp j.succ = _
    rw [hω]
    simp only [adfInnovationScore, WithLp.ofLp_toLp, Fin.cons_succ]
    ring
  have hQH : Q.IsHermitian := by
    ext i j
    exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  have hQinv : Q⁻¹ᵀ = Q⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQH.inv
  let A : Matrix (Fin 1) (Fin (q+1)) ℝ := fun _ i => Fin.cases σ⁻¹ (fun _ => 0) i
  let D : Matrix (Fin q) (Fin (q+1)) ℝ := fun i j => Fin.cases 0 (Q⁻¹ i) j
  let Pread (p : UnitPath (q+1)) := (brownianSpatialMap A p, scoreReadout Q p)
  have hPread : Continuous Pread := (brownianSpatialMap A).continuous.prodMk (scoreReadout_continuous Q)
  let _ : IsProbabilityMeasure ν₀ := hB.probability
  let ν := ν₀.map Pread
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    hPread.measurable.aemeasurable).mpr inferInstance
  refine ⟨ν,hν,?_,?_,?_,?_⟩
  · have hA := finZeroRow_covariance S _ hVar hS0
    change A * S * Aᵀ = 1 at hA
    change IsVectorBrownianPathLaw 1 ((ν₀.map Pread).map Prod.fst)
    rw [Measure.map_map measurable_fst hPread.measurable]
    change IsVectorBrownianPathLaw 1 (ν₀.map (brownianSpatialMap A))
    rw [← hA]
    exact vectorBrownianPathLaw_map_matrix (stationaryMDS_lagZero_posSemidef hW) hB A
  · change (ν₀.map Pread).map Prod.snd = _
    rw [Measure.map_map measurable_snd hPread.measurable]
    change ν₀.map (scoreReadout Q) = _
    have hF : scoreReadout Q = fun p => WithLp.toLp 2 (D *ᵥ fun i => brownianTerminal i p) := by
      funext p
      apply PiLp.ext
      intro i
      change (∑ j : Fin q, Q⁻¹ i j * brownianTerminal j.succ p) =
        ∑ j : Fin (q+1), D i j * brownianTerminal j p
      simp only [D, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    rw [hF, brownian_terminal_linearLaw hB (stationaryMDS_lagZero_posSemidef hW),
      finTailCovariance_map S Q⁻¹ V hSV hQinv]
    rfl
  · intro hMoment
    have hSep (j : Fin q) : S 0 j.succ = 0 := by
      calc
        S 0 j.succ = ∫ ω, differenceLags q Y 0 ω j * (e 0 ω)^2 ∂P := by
          apply integral_congr_ae
          filter_upwards [hEq 0] with ω hω
          change (W 0 ω).ofLp 0 * (W 0 ω).ofLp j.succ = _
          rw [hω]
          simp only [adfInnovationScore, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
          ring
        _ = 0 := hMoment j
    have hInd := adf_normalized_path_score_indep hB
      (stationaryMDS_lagZero_posSemidef hW) hSep σ⁻¹ Q
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).2
    change ν.map id = (ν.map Prod.fst).prod (ν.map Prod.snd)
    rw [Measure.map_id, Measure.map_map measurable_fst hPread.measurable,
      Measure.map_map measurable_snd hPread.measurable]
    exact hInd.map_prod_eq_prod_map_map ((brownianSpatialMap A).continuous.measurable.aemeasurable)
      (scoreReadout_continuous Q).measurable.aemeasurable
  · have h := hFC.map Pread hPread hPread.measurable.aemeasurable
    let U (n : ℕ) (ω : Ω) :=
      (σ⁻¹ • normalizedPartialSumPath (scalarAsVector fun t => e (t+s)) n ω,
        WithLp.toLp 2 (Q⁻¹ *ᵥ fun j => (Real.sqrt n)⁻¹ * ∑ i : Fin n,
          differenceLags q Y ((i.val : ℤ)+1+s) ω j * e ((i.val : ℤ)+1+s) ω))
    have hId (n : ℕ) : (fun ω => Pread (normalizedPartialSumPath W' n ω)) =ᵐ[P] U n := by
      
      filter_upwards [ae_all_iff.mpr hEq] with ω hω
      apply Prod.ext
      · apply lp.ext
        funext z
        obtain ⟨t,i⟩ := z
        let k := (seriesGridIndex n t).val
        change (∑ j : Fin (q+1), A i j * ((Real.sqrt n)⁻¹ * (vectorPartialSum W' k ω).ofLp j)) =
          σ⁻¹ * ((Real.sqrt n)⁻¹ * (vectorPartialSum (scalarAsVector fun t => e (t+s)) k ω).ofLp i)
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp only [A, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
          Finset.sum_const_zero, add_zero, partialSum_coord, W', hω, adfInnovationScore,
          scalarAsVector, WithLp.ofLp_toLp, Fin.cons_zero]
      · have hIndex : (seriesGridIndex n brownianEnd).val = n := by
          simp [seriesGridIndex, brownianEnd]
        apply PiLp.ext
        intro j
        change (Q⁻¹ *ᵥ fun i => (Real.sqrt n)⁻¹ *
          (vectorPartialSum W' (seriesGridIndex n brownianEnd).val ω).ofLp i.succ) j = _
        rw [hIndex]
        congr 2
        funext i
        simp only [partialSum_coord, W', hω, adfInnovationScore, WithLp.ofLp_toLp,
          Fin.cons_succ]
    intro f
    refine (h f).congr fun n => ?_
    have hf := (hId n).mono (fun ω hw => congrArg (fun z => ENNReal.ofReal (f z + ‖f‖)) hw)
    exact congrArg (fun c : ℝ≥0∞ => c.toReal - ‖f‖ * (P univ).toReal)
      (outerExpectation_congr_ae hf)

/-- ECON Theorem 16.13. The standardized innovation path and the transformed short-run score have a
joint limit with standard Brownian and Gaussian marginals. -/
theorem adf_joint_innovation_path_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P β Y e) (hCausal : StationaryCausalDifferenceAR P β Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s)
    (s : ℤ) :
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j => ∫ ω,
      differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P
    let σ := Real.sqrt (∫ ω, (e 0 ω)^2 ∂P)
    ∃ ν : Measure (UnitPath 1 × EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure ν ∧
      IsVectorBrownianPathLaw 1 (ν.map Prod.fst) ∧
      ν.map Prod.snd = multivariateGaussian 0 (ARShortRunCovariance P q Y e) ∧
      WeakConvergesOuter (fun _ => P) (fun n ω =>
        (σ⁻¹ • normalizedPartialSumPath (scalarAsVector fun t => e (t+s)) n ω,
          WithLp.toLp 2 (Q⁻¹ *ᵥ fun j => (Real.sqrt n)⁻¹ * ∑ i : Fin n,
            differenceLags q Y ((i.val : ℤ)+1+s) ω j * e ((i.val : ℤ)+1+s) ω))) ν := by
  obtain ⟨ν, hν, hB, hV, -, hW⟩ :=
    adf_joint_innovation_path_limit_with_independence hM hVar hY hD hCausal hMom s
  exact ⟨ν, hν, hB, hV, hW⟩


end Hansen_METRICS.Ch16

