import Hansen_METRICS.Ch16.JohansenStackGram
import Hansen_METRICS.Ch16.JohansenObservedSampleGeometry
import Hansen_METRICS.Ch16.JohansenCenteredShortMoments
import Hansen_METRICS.Ch16.JohansenShortNonsingular
import Hansen_METRICS.Ch16.JohansenVanishingEvents
import Hansen_METRICS.Ch16.JohansenWalkInitialLimit
import Hansen_METRICS.Ch16.JohansenStructuralMoments
import Hansen_METRICS.Ch16.JohansenSampleMomentMeasurability

/-! The normalized observed residual moment law in Johansen's Model 1. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Finset
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_measurable_mulVec_ofLp_apply {Ω : Type*} [MeasurableSpace Ω]
    {m d : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) {x : Ω → EuclideanSpace ℝ (Fin m)}
    (hx : Measurable x) (j : Fin d) :
    Measurable (fun ω => (L *ᵥ (x ω).ofLp) j) := by
  let f := johansenRectangularCLM L
  have hf := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp (f.continuous.measurable.comp hx)
  change Measurable (fun ω => (f (x ω)).ofLp j) at hf
  simpa only [f,johansen_rectangular_CLM_apply] using hf

private theorem johansen_measurable_difference_apply {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {x y : Ω → EuclideanSpace ℝ (Fin m)}
    (hx : Measurable x) (hy : Measurable y) (j : Fin m) :
    Measurable (fun ω => (x ω-y ω).ofLp j) :=
  (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp (hx.sub hy)

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 16.22. Under the primitive observed law, the actual Model 1 residualized
moment array has the joint limit used by the ordered Schur trace. -/
theorem johansen_none_normalized_moment_law_of_raw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (Y e : VectorSeries Ω m) (hY : ∀ t, Measurable (Y t))
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hB : B.rank = r) (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (hComplement : IsUnit (Apᵀ*(1-∑ j, Gp j)*Bp))
    (hRec : ∀ᵐ ω ∂P, ∀ t : ℤ, Y t ω-Y (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1) ω) + e t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Y (t-i.val-1) ω-Y (t-i.val-2) ω))
    (lam : ℕ → Ω → Fin m → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin m) (Fin m) ℝ,
        let Q := johansenNonePencil n p (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)))
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (C : Matrix (Fin (r+p*m)) (Fin (r+p*m)) ℝ) (hC : C.PosDef)
    (Q : UnitPath m → Matrix (Fin (m-r)) (Fin (m-r)) ℝ) (hQ : AEMeasurable Q ν)
    (J : UnitPath m → Matrix (Fin (m-r)) (Fin m) ℝ) (hJ : Measurable J)
    (K : UnitPath m → Matrix (Fin (m-r)) (Fin (r+p*m)) ℝ) (hK : Measurable K) :
    let e₀ (t : ℤ) := e (t+p)
    let Sigma0 := seriesLagCovariance P e 0
    let W (n : ℕ) (ω : Ω) := johansenObservedStationaryStack n p Y B ω
    let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun i j => (e₀ ((i.val:ℤ)+1) ω).ofLp j
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r)) ℝ :=
      fun i j => (Apᵀ *ᵥ (vectorPartialSum e₀ i.val ω).ofLp) j
    let R := johansenLagSelector r p m
    let L := johansenCointegrationSelector r p m
    let C' := Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)
    let Z (n : ℕ) (ω : Ω) := johansenShortDesign n p .none (fun t => Y t ω)
    let U (n : ℕ) (ω : Ω) := johansenResponse n p (fun t => Y t ω)
    let S (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ :=
      fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let Xobs (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r)) ℝ :=
      fun t j => ((Apᵀ*(1-∑ i, Gp i)) *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let moments (n : ℕ) (ω : Ω) :=
      johansenResidualizedSampleMoments (Z n ω) (U n ω) (S n ω) (Xobs n ω)
    (∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, W n ω t j)
      atTop (fun _ => 0)) →
    WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω))
      (ν.map (fun w => johansenCenteredRawSeed C (Q w) (J w) Sigma0 (K w))) →
    C'.PosDef ∧ (∀ n, Measurable (moments n)) ∧
      WeakConvergesOuter (fun _ => P) moments
        (ν.map (fun w => (((C',Q w),(C'*Aᵀ,J w)),Sigma0+A*C'*Aᵀ))) := by
  intro e₀ Sigma0 W E X R L C' Z U S Xobs moments hWMean hLaw
  let d := m-r
  let s := r+p*m
  let Y₀ (t : ℤ) := Y (t+p)
  let D := Apᵀ*(1-∑ j, Gp j)
  let u (ω : Ω) := D *ᵥ (Y₀ 0 ω).ofLp + Apᵀ *ᵥ (vectorVARLevelCorrection Y₀ Gp 0 ω).ofLp
  let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j => X n ω t j+u ω j
  let Z' (n : ℕ) (ω : Ω) := W n ω*R
  let Zl (n : ℕ) (ω : Ω) := johansenLagDesign n p (fun t => Y t ω)
  let M (n : ℕ) (ω : Ω) := johansenResidualizer (Z' n ω)
  let S₀ (n : ℕ) (ω : Ω) := M n ω*S n ω
  let E₀ (n : ℕ) (ω : Ω) := M n ω*E n ω
  let XI (n : ℕ) (ω : Ω) := M n ω*X' n ω
  have hSsel (n : ℕ) (ω : Ω) : W n ω*L = S n ω :=
    (johansen_none_actual_selectors (n:=n) (p:=p) Y B ω).1
  have hZsel (n : ℕ) (ω : Ω) : Z' n ω = (Zl n ω).submatrix id finProdFinEquiv.symm :=
    (johansen_none_actual_selectors (n:=n) (p:=p) Y B ω).2
  have hMZ (n : ℕ) (ω : Ω) : M n ω = johansenResidualizer (Z n ω) := by
    rw [show M n ω = johansenResidualizer (Z' n ω) from rfl,hZsel,
      johansen_short_reindex_residualizer,← johansen_none_lag_residualizer]
  obtain ⟨hRPD,hCPD⟩ := johansen_stationary_stack_selected_grams (r:=r) (p:=p) (m:=m) C hC
  have hSMeas (n : ℕ) : Measurable (S n) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact johansen_measurable_mulVec_ofLp_apply Bᵀ (hY _) _
  have hWMeas (n : ℕ) : Measurable (W n) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    rcases hj : (johansenStationaryIndex r p m).symm j with k|⟨k,l⟩
    · simpa only [W,johansenObservedStationaryStack,hj,Sum.elim_inl] using
        johansen_measurable_mulVec_ofLp_apply Bᵀ (hY ((i.val:ℤ)+p)) k
    · simpa only [W,johansenObservedStationaryStack,hj,Sum.elim_inr,johansenLagDesign] using
        johansen_measurable_difference_apply (hY ((i.val:ℤ)+p-k.val)) (hY ((i.val:ℤ)+p-k.val-1)) l
  have hE_S : StationaryErgodicMDS P e₀ (adfShiftedFiltration F p) := adf_stationaryMDS_shift hM p
  have hEMeas (n : ℕ) : Measurable (E n) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp (hE_S.measurable _)
  have hYcorr : Measurable (vectorVARLevelCorrection Y₀ Gp 0) := by
    apply Finset.measurable_fun_sum
    intro j _
    refine (Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp j)).continuous.measurable.comp ?_
    exact Finset.measurable_fun_sum _ fun i _ => (hY _).sub (hY _)
  have hu (j : Fin d) : Measurable (fun ω => u ω j) := by
    apply Measurable.add
    · exact johansen_measurable_mulVec_ofLp_apply D (hY (0+p)) j
    · exact johansen_measurable_mulVec_ofLp_apply Apᵀ hYcorr j
  have hXMeas (n : ℕ) : Measurable (X' n) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    apply Measurable.add _ (hu j)
    apply johansen_measurable_mulVec_ofLp_apply
    exact Finset.measurable_fun_sum _ fun k _ => hE_S.measurable _
  have hZMeas (n : ℕ) : Measurable (Z' n) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have he (ω : Ω) : Z' n ω i j =
        (Y ((i.val:ℤ)+p-(finProdFinEquiv.symm j).1.val) ω -
          Y ((i.val:ℤ)+p-(finProdFinEquiv.symm j).1.val-1) ω).ofLp (finProdFinEquiv.symm j).2 := by
      exact congrFun (congrFun (hZsel n ω) i) j
    simp_rw [he]
    exact johansen_measurable_difference_apply (hY _) (hY _) _
  have hUMeas (n : ℕ) : Measurable (U n) := by
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      johansen_measurable_difference_apply (hY _) (hY _) j
  have hObsMeas (n : ℕ) : Measurable (Xobs n) := by
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      johansen_measurable_mulVec_ofLp_apply D (hY ((i.val:ℤ)+p)) j
  have hMomentMeas (n : ℕ) : Measurable (moments n) := by
    have h := johansen_measurable_residualized_sample_moments (hZMeas n) (hUMeas n) (hSMeas n) (hObsMeas n)
    convert h using 1
    funext ω
    simp only [moments,johansenResidualizedSampleMoments,← hMZ,M]
  refine ⟨hCPD,hMomentMeas,?_⟩
  let seed (w : UnitPath m) : JohansenRawMomentBlocks s d m :=
    ((((C,Q w),(0,J w)),Sigma0),K w)
  have hSeed : AEMeasurable seed ν :=
    (((aemeasurable_const.prodMk hQ).prodMk (aemeasurable_const.prodMk hJ.aemeasurable)).prodMk
      aemeasurable_const).prodMk hK.aemeasurable
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance
  have hPrior : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X' n ω)) (ν.map seed) :=
    johansen_add_walk_initial_level_moment_limit hE_S Apᵀ W u (fun j => (hu j).aemeasurable) hWMean hLaw
  have hBad := johansen_short_gram_singular_prob_zero (D:=UnitPath m) (ν:=ν) (s:=s) (q:=p*m) (d:=d) (m:=m) E W X' R C hRPD.isUnit seed hSeed
    (ae_of_all ν fun _ => rfl) hPrior
  let K' (w : UnitPath m) := K w*L-(K w*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)
  have hK' : Measurable K' := by
    have hC : Continuous (fun v : Matrix (Fin d) (Fin s) ℝ =>
        v*L-(v*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)) :=
      (continuous_id.matrix_mul continuous_const).sub
        (((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul continuous_const)
    exact hC.measurable.comp hK
  let T : Type := JohansenRawMomentBlocks s d m
  let T' : Type := JohansenRawMomentBlocks r d m
  have hU : ∀ᵐ z ∂ν.map seed, IsUnit (Rᵀ*z.1.1.1.1*R) :=
    johansen_short_unit_ae_of_centered_seed (D:=UnitPath m) (ν:=ν) (s:=s) (q:=p*m) (d:=d) (m:=m) R C hRPD.isUnit seed hSeed (fun _ => rfl)
  let F : T × ℝ → T' := fun z => johansenRemoveShortReadout (d:=d) (m:=m) R L z.2 z.1
  have hF : Measurable F := johansen_short_readout_measurable (d:=d) (m:=m) R L
  let g (x : T) : T × ℝ := (x,0)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  let f : T → T' := F ∘ g
  have hf : Measurable f := @Measurable.comp T (T × ℝ) T' _ _ _ F g hF hg
  have hMS (n : ℕ) : Measurable (fun ω => johansenRawSampleMoments (E n ω) (W n ω) (X' n ω)) :=
    johansen_measurable_raw_sample_moments (n:=n) (m:=m) (r:=s) (d:=d) (E:=E n) (S:=W n) (X:=X' n) (hEMeas n) (hWMeas n) (hXMeas n)
  have hShort := johansen_joint_remove_short_moments (s:=s) (q:=p*m) (r:=r) (d:=d) (m:=m) (ν:=ν.map seed) E W X' R L hMS hPrior hU
  let seed' (w : UnitPath m) : T' := johansenCenteredRawSeed C' (Q w) (J w) Sigma0 (K' w)
  have hRead : f ∘ seed = seed' :=
    funext fun w => johansen_short_centered_seed_readout R L C (Q w) (J w) Sigma0 (K w)
  have hMap1 : (ν.map seed).map f = ν.map (f ∘ seed) :=
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hSeed
  have hMap : (ν.map seed).map f = ν.map seed' := hMap1.trans (congrArg (Measure.map · ν) hRead)
  have hShort' : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E₀ n ω) (M n ω*(W n ω*L)) (XI n ω)) (ν.map seed') := by
    intro test
    have hT := hShort test
    change Tendsto _ atTop (𝓝 (∫ u, test u ∂(ν.map seed).map f)) at hT
    rw [hMap] at hT
    exact hT
  let Q' := hQ.mk Q
  have hQ' : Measurable Q' := hQ.measurable_mk
  let seedMk (w : UnitPath m) : T' := johansenCenteredRawSeed C' (Q' w) (J w) Sigma0 (K' w)
  have hShortMap : ν.map seed' = ν.map seedMk := by
    apply Measure.map_congr
    filter_upwards [hQ.ae_eq_mk] with w hw
    change johansenCenteredRawSeed C' (Q w) (J w) Sigma0 (K' w) =
      johansenCenteredRawSeed C' (Q' w) (J w) Sigma0 (K' w)
    rw [hw]
  have hShortMk : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E₀ n ω) (M n ω*(W n ω*L)) (XI n ω))
      (ν.map seedMk) :=
    hShortMap ▸ hShort'
  simp_rw [hSsel] at hShortMk
  have hUnit : JohansenFitInProbability P (fun n ω => IsUnit ((S₀ n ω)ᵀ*(S₀ n ω))) := by
    apply hFit.mono
    exact Eventually.of_forall fun n => ae_of_all _ fun ω hw => by
      obtain ⟨V,hV,hP⟩ := hw.2
      obtain ⟨_,V',hV',hP'⟩ := johansen_observed_none_split_fit hr (fun t => Y t ω)
        B Ap Bp (1-∑ j, Gp j) hB hOB hComplement (lam n ω) V hw.1 hV hP
      change IsUnit ((M n ω*S n ω)ᵀ*(M n ω*S n ω))
      rw [hMZ]
      exact johansen_unit_stationary_gram_of_split_fit _ _ _ V' hV'
  have hResMeas (n : ℕ) : Measurable (fun ω =>
      johansenRawSampleMoments (E₀ n ω) (S₀ n ω) (XI n ω)) :=
    johansen_measurable_projected_raw_sample_moments (hZMeas n) (hEMeas n) (hSMeas n) (hXMeas n)
  have hStruct := johansen_joint_structural_fwl_moment_limit (ν:=ν) (r:=r) (d:=d) (m:=m) A E₀ S₀ XI C' hCPD.isUnit Sigma0
    Q' J K' hQ' hJ hK' hResMeas hUnit hShortMk
  let U' (n : ℕ) (ω : Ω) := S₀ n ω*Aᵀ+E₀ n ω
  let Y' (n : ℕ) (ω : Ω) := johansenResidualizer (S₀ n ω)*(XI n ω)
  let z (n : ℕ) (ω : Ω) : JohansenMomentBlocks r d m :=
    let c := (n:ℝ)⁻¹
    (((c • ((S₀ n ω)ᵀ*(S₀ n ω)),c^2 • ((Y' n ω)ᵀ*(Y' n ω))),
      (c • ((S₀ n ω)ᵀ*(U' n ω)),c • ((Y' n ω)ᵀ*(U' n ω)))),c • ((U' n ω)ᵀ*(U' n ω)))
  have hSeedEq : ν.map (fun w => (((C',Q' w),(C'*Aᵀ,J w)),Sigma0+A*C'*Aᵀ)) =
      ν.map (fun w => (((C',Q w),(C'*Aᵀ,J w)),Sigma0+A*C'*Aᵀ)) := by
    apply Measure.map_congr
    filter_upwards [hQ.ae_eq_mk] with w hw
    rw [hw]
  change WeakConvergesOuter (fun _ => P) z
    (ν.map (fun w => (((C',Q' w),(C'*Aᵀ,J w)),Sigma0+A*C'*Aᵀ))) at hStruct
  rw [hSeedEq] at hStruct
  refine johansen_weak_agree_outside_vanishing_events hStruct
    (fun n => {ω | ¬ IsUnit ((Z' n ω)ᵀ*(Z' n ω))}) hBad ?_
  apply Eventually.of_forall
  intro n
  filter_upwards [hRec] with ω hw hGood
  have hGram : (Z' n ω)ᵀ*(Z' n ω) =
      ((Zl n ω)ᵀ*(Zl n ω)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [hZsel,show ((Zl n ω).submatrix id finProdFinEquiv.symm)ᵀ =
      ((Zl n ω)ᵀ).submatrix finProdFinEquiv.symm id from rfl]
    exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
  have hZG : IsUnit ((Zl n ω)ᵀ*(Zl n ω)) := by
    have h : IsUnit (((Zl n ω)ᵀ*(Zl n ω)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) := by
      rw [← hGram]
      exact not_not.mp hGood
    exact (Matrix.isUnit_submatrix_equiv _ _).mp h
  obtain ⟨hX,hU⟩ := johansen_none_observed_sample_geometry (n:=n) Y e A B Ap Gp hOA ω hw hZG
  change johansenResidualizer (Z n ω)*Xobs n ω = johansenResidualizer (Z n ω)*X' n ω at hX
  change johansenResidualizer (Z n ω)*U n ω =
    (johansenResidualizer (Z n ω)*S n ω)*Aᵀ+johansenResidualizer (Z n ω)*E n ω at hU
  dsimp only [z,Y',U',E₀,S₀,XI,moments,johansenResidualizedSampleMoments]
  rw [hMZ,← hX,← hU]

end Hansen_METRICS.Ch16
