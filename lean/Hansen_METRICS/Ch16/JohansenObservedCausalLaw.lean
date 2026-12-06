import Hansen_METRICS.Ch16.JohansenObservedAffineMeans
import Hansen_METRICS.Ch16.JohansenVECMCausalBN
import Hansen_METRICS.Ch16.JohansenDelayedBNState
import Hansen_METRICS.Ch16.JohansenObservedRawLaw
import Hansen_METRICS.Ch16.JohansenObservedStack
import Hansen_METRICS.Ch16.JohansenStackGram
import Hansen_METRICS.Ch16.JohansenRotatedObserved
import Hansen_METRICS.Ch16.JohansenCausalHistoryStationarity
import Hansen_METRICS.Ch16.JohansenObservedMeans
import Hansen_METRICS.Ch16.JohansenCorrectionInLags
import Hansen_METRICS.Ch16.ADFJointLimit

/-! The primitive observed stochastic law in the model without deterministic terms. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_stack_Lp_coe {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m r p : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (V : ℤ → TimeSeriesL2 P m) (v : VectorSeries Ω m) (h : ∀ t, V t =ᵐ[P] v t)
    (t : ℤ) :
    (∑ j : Option (Fin p × Bool),
      (johansenRectangularCLM (johansenStationaryCoefficient B j)).compLp
        (V (t-johansenStationaryLag j))) =ᵐ[P] johansenStackStationary (p:=p) B v t := by
  let L (j : Option (Fin p × Bool)) := johansenRectangularCLM (johansenStationaryCoefficient B j)
  let z (j : Option (Fin p × Bool)) := t-johansenStationaryLag j
  have hj (j : Option (Fin p × Bool)) :
      (L j).compLp (V (z j)) =ᵐ[P] fun ω => L j (v (z j) ω) := by
    filter_upwards [(L j).coeFn_compLp (V (z j)),h (z j)] with ω h₁ h₂
    exact h₁.trans (congrArg (L j) h₂)
  filter_upwards [Lp.coeFn_finsetSum univ (fun j => (L j).compLp (V (z j))),
    ae_all_iff.mpr hj] with ω h₁ h₂
  change (∑ j, (L j).compLp (V (z j))) ω = ∑ j, L j (v (z j) ω)
  rw [h₁,Finset.sum_apply]
  exact sum_congr rfl fun j _ => h₂ j

set_option maxHeartbeats 1400000 in
/-- ECON Theorem 16.22. The primitive observed joint law uses the cointegrating coordinates,
all lagged differences, and the walk of the orthogonal innovations from
the sample start. The population stationary Gram is positive definite. -/
theorem johansen_vecm_none_observed_raw_law_with_affine_means {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (Y e : VectorSeries Ω m) (Y₂ E : ℤ → TimeSeriesL2 P m)
    (hY : ∀ t, Y₂ t =ᵐ[P] Y t) (hE : ∀ t, E t =ᵐ[P] e t)
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hSigma : (seriesLagCovariance P e 0).PosDef)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) (hG : ∀ j, p ≤ j → G j = 0)
    (hRec : satisfiesVECM P Y₂ E A B G 0)
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B G))
    (hComplement : IsUnit (Apᵀ*(1-∑' j,G j)*Bp)) :
    let e₀ (t : ℤ) := e (t+p)
    let Sigma := seriesLagCovariance P e 0
    let W (n : ℕ) (ω : Ω) := johansenObservedStationaryStack n p Y B ω
    let E₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e₀ ((t.val:ℤ)+1) ω).ofLp j
    let X₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r)) ℝ :=
      fun t j => (Apᵀ *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j
    ∃ (C : Matrix (Fin (r+p*m)) (Fin (r+p*m)) ℝ) (K : Matrix (Fin (r+p*m)) (Fin m) ℝ),
      C.PosDef ∧
      (∀ (a b : ℝ) j, ADFBoundedInProb P (fun n ω => (Real.sqrt (n:ℝ))⁻¹ *
        ∑ t : Fin n, (a+b*((t.val:ℝ)/(n:ℝ)))*W n ω t j)) ∧
      (∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, W n ω t j)
        atTop (fun _ => 0)) ∧
      ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
        ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ, Measurable J ∧
          TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
          WeakConvergesOuter (fun _ => P)
            (fun n ω => johansenRawSampleMoments (E₀ n ω) (W n ω) (X₀ n ω))
            (ν.map (fun w =>
              ((((C,Apᵀ*unitPathCrossMoment w w*Ap),(0,Apᵀ*J w)),Sigma),
                Apᵀ*((J w+Sigma)*Kᵀ)))) := by
  intro e₀ Sigma W E₀ X₀
  have hSE : StrictStationaryL2 E := granger_path_to_finite E e hE hM.stationary
  let P₀ := grangerProjection B
  let Q₀ := grangerProjection Bp
  let V := grangerRotatedState P₀ Q₀ Y₂
  let H := grangerRotatedCoefficients P₀ (A*Bᵀ) G
  let D := ∑ j ∈ range (p+2), H j
  obtain ⟨b,S,hb,hb₀,hSum,hSS,hR,phi,psi,hphi,hpsi,hPhi₂,hPsi₂,hPhi,hPsi⟩ :=
    johansen_vecm_stationary_bn_state_with_coefficients hr A B Ap Bp hA hB hBp hOA hOB
      Y₂ E e hE hSE G hG hRec hRoot hComplement
  let K' := Matrix.toEuclideanCLM (𝕜:=ℝ) D⁻¹
  have hPsi₂' (t : ℤ) : MemLp (fun ω => psi (fun k : ℕ => e (t-k) ω)) 2 P :=
    (johansen_causal_history_identDistrib e hM.measurable hM.ergodic psi hpsi t).memLp_iff.mpr
      (by simpa only [zero_sub] using hPsi₂)
  let I := Option (Fin p × Bool)
  let lag : I → ℕ := johansenStationaryLag
  let L (j : I) := johansenRectangularCLM (johansenStationaryCoefficient B j)
  have hLag (j : I) : lag j ≤ p := by
    rcases j with _|⟨j,_|_⟩
    · exact Nat.zero_le _
    · exact j.isLt.le
    · exact j.isLt
  let s := r+p*m
  let Va (t : ℤ) : TimeSeriesL2 P s := ∑ j : I, (L j).compLp (V (t+p-lag j))
  let Sa (t : ℤ) : TimeSeriesL2 P s := ∑ j : I, (L j).compLp (S (t+p-lag j))
  let a := ∑ j : I, ‖L j‖*‖S 0‖
  let K₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin s) := ∑ j : I, (L j).comp K'
  obtain ⟨hBound,hTransient,phi₀,psi₀,hm₀,hs₀,hPsi₀,hPhi₀,hBN₀⟩ :=
    johansen_delayed_bn_on_sample_clock hM V S hSS phi psi hphi hpsi hPsi₂' hPhi
      hR K' hPsi lag hLag L
  let bZ : (Fin m → ℝ) →ₗ[ℝ] Fin s → ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s => ℝ)).toLinearEquiv.toLinearMap.comp
      (K₀.toLinearMap.comp (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin m => ℝ)).symm.toLinearEquiv.toLinearMap)
  let K := LinearMap.toMatrix' bZ
  have hK (u : EuclideanSpace ℝ (Fin m)) : K *ᵥ u.ofLp = (K₀ u).ofLp := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hBN (t : ℤ) : ∀ᵐ ω ∂P, (phi₀ (fun j : ℕ => e₀ (t-j) ω)).ofLp =
      K *ᵥ (e₀ t ω).ofLp + (psi₀ (fun j : ℕ => e₀ (t-j) ω)).ofLp -
        (psi₀ (fun j : ℕ => e₀ (t-1-j) ω)).ofLp := by
    filter_upwards [hBN₀ t] with ω hω
    rw [hK,← WithLp.ofLp_add,← WithLp.ofLp_sub]
    exact congrArg WithLp.ofLp hω
  have hSPhi₂ : MemLp (fun ω => phi₀ (fun j : ℕ => e₀ (-(j:ℤ)) ω)) 2 P := by
    simpa only [zero_sub] using (memLp_congr_ae (hPhi₀ 0)).mp (Lp.memLp (Sa 0))
  let E' (t : ℤ) := E (t+p)
  have hE' (t : ℤ) : E' t =ᵐ[P] e₀ t := hE _
  have hM' : StationaryErgodicMDS P e₀ (adfShiftedFiltration F p) := adf_stationaryMDS_shift hM p
  have hSE' : StrictStationaryL2 E' := granger_path_to_finite E' e₀ hE' hM'.stationary
  have ha : 0 ≤ a := sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨ν,hν,J,hJ,hForward,hLaw⟩ :=
    johansen_observed_stationary_walk_moments hM' (fun n => Va (n:ℤ)) (fun n => Sa (n:ℤ))
      E' hE' hSE' ha (fun t => hBound (t:ℤ)) hTransient phi₀ psi₀ hm₀ hs₀
      (fun t => hPhi₀ (t:ℤ)) hSPhi₂ (by simpa only [zero_sub] using hPsi₀ 0)
      K Apᵀ hBN
  have hSigmaShift : seriesLagCovariance P e₀ 0 = Sigma := adf_lagZeroCovariance_shift hM p
  let C : Matrix (Fin s) (Fin s) ℝ := fun i j => ∫ ω,
    (phi₀ (fun k : ℕ => e₀ (-(k:ℤ)) ω)).ofLp i *
      (phi₀ (fun k : ℕ => e₀ (-(k:ℤ)) ω)).ofLp j ∂P
  have hNorm (t : ℤ) : ‖E t‖ ≤ ‖E 0‖ := (granger_stationary_norm E hSE _).le
  obtain ⟨v,R,hv,hAdapt,hInnovation,hPredictable⟩ :=
    johansen_stationary_state_current_innovation hM b hb hb₀ E S hE hSum hNorm
  have hv₂ (t : ℤ) : MemLp (v t) 2 P := (memLp_congr_ae (hv t)).mp (Lp.memLp (S t))
  have hPos := johansen_stationary_stack_gram_posDef (p:=p) hM hSigma hAdapt hv₂
    hInnovation hPredictable B hB (p:ℤ)
  have hStack : Sa 0 =ᵐ[P] johansenStackStationary (p:=p) B v (p:ℤ) :=
    by simpa only [Sa,zero_add,L,lag] using johansen_stack_Lp_coe B S v hv (p:ℤ)
  have hc : C = Ch02.gramMatrix P (fun ω => (johansenStackStationary (p:=p) B v (p:ℤ) ω).ofLp) := by
    funext i j
    apply integral_congr_ae
    filter_upwards [hStack,hPhi₀ 0] with ω h₁ h₂
    simp only [zero_sub] at h₂
    rw [← h₂,h₁]
  have hAe (n : ℕ) : (fun ω => (fun t i => (Va ((t.val:ℤ)) ω).ofLp i :
      Matrix (Fin n) (Fin s) ℝ)) =ᵐ[P] W n := by
    let z (t : ℤ) (ω : Ω) := V t ω
    have hF (t : ℤ) : Va t =ᵐ[P] johansenStackStationary (p:=p) B z (t+p) :=
      johansen_stack_Lp_coe B V z (fun _ => EventuallyEq.rfl) (t+p)
    filter_upwards [ae_all_iff.mpr hF,johansen_rotated_observed_coordinates_ae hr B Bp hB hBp hOB Y Y₂ hY]
      with ω h₁ h₂
    funext t i
    rw [h₁ (t.val:ℤ)]
    let I := johansenStationaryIndex r p m
    obtain ⟨j,rfl⟩ := I.surjective i
    change (johansenStackStationary (p:=p) B z ((t.val:ℤ)+p) ω).ofLp (I j) = W n ω t (I j)
    rcases j with j|⟨j,k⟩
    · rw [show I (Sum.inl j) = johansenStationaryIndex r p m (Sum.inl j) from rfl,
        johansen_stack_stationary_cointegrating,(h₂ _).1]
      simp only [W,johansenObservedStationaryStack,Equiv.symm_apply_apply,Sum.elim_inl]
    · rw [show I (Sum.inr (j,k)) = johansenStationaryIndex r p m (Sum.inr (j,k)) from rfl,
        johansen_stack_stationary_difference]
      change (V ((t.val:ℤ)+p-j.val) ω-Matrix.toEuclideanCLM (𝕜:=ℝ) P₀
        (V ((t.val:ℤ)+p-j.val-1) ω)).ofLp k = _
      rw [(h₂ _).2]
      simp only [W,johansenObservedStationaryStack,Equiv.symm_apply_apply,Sum.elim_inr,johansenLagDesign]
  have hMean (j : Fin s) : TendstoInMeasure P
      (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, (Sa (t.val:ℤ) ω).ofLp j) atTop (fun _ => 0) := by
    let W₀ (t : ℤ) (ω : Ω) := phi₀ (fun k : ℕ => e₀ (t-k) ω)
    let Psi (t : ℤ) (ω : Ω) := psi₀ (fun k : ℕ => e₀ (t-k) ω)
    have hStat (t : ℤ) : IdentDistrib (Psi t) (Psi 0) P P :=
      johansen_causal_history_identDistrib e₀ hM'.measurable hM'.ergodic psi₀ hs₀ t
    have hCenter := johansen_bn_history_centered hM' Psi hPsi₀ hStat K₀ 0
    have hInt : Integrable (W₀ 0) P := (by simpa only [W₀,zero_sub] using hSPhi₂ : MemLp (W₀ 0) 2 P).integrable (by norm_num)
    have hZ : (∫ ω, W₀ 0 ω ∂P) = 0 := (integral_congr_ae (hBN₀ 0)).trans hCenter
    have hi := (EuclideanSpace.proj (𝕜:=ℝ) j).integral_comp_comm hInt
    have hProj : (∫ ω, (W₀ 0 ω).ofLp j ∂P) = 0 := by
      change (∫ ω, EuclideanSpace.proj (𝕜:=ℝ) j (W₀ 0 ω) ∂P) = 0
      rw [hi,hZ,map_zero]
    have hMean := johansen_causal_sample_mean_tendsto e₀ hM'.measurable hM'.ergodic phi₀ hm₀
      (hSPhi₂.integrable (by norm_num)) j
    change TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, (W₀ (t.val:ℤ) ω).ofLp j)
      atTop (fun _ => ∫ ω, (W₀ 0 ω).ofLp j ∂P) at hMean
    rw [hProj] at hMean
    have hSa (t : ℤ) : Sa t =ᵐ[P] W₀ t := hPhi₀ t
    refine hMean.congr_left fun n => ?_
    filter_upwards [ae_all_iff.mpr hSa] with ω hω
    congr 1
    exact sum_congr rfl fun t _ =>
      congrArg (fun x : EuclideanSpace ℝ (Fin s) => x.ofLp j) (hω (t.val:ℤ)).symm
  refine ⟨C,K,hc.symm ▸ hPos,?_,?_,ν,hSigmaShift ▸ hν,J,hJ,hForward,?_⟩
  · intro a₀ b₀ j
    have hAffine := johansen_observed_affine_stack_means_bounded hM' (fun t => Va (t:ℤ))
      (fun t => Sa (t:ℤ)) hTransient phi₀ psi₀ hs₀ hPsi₀ (fun t => hPhi₀ (t:ℤ)) K hBN a₀ b₀ j
    apply hAffine.mono
    apply Eventually.of_forall
    intro n
    filter_upwards [hAe n] with ω hω
    apply le_of_eq
    exact congrArg (fun z : Matrix (Fin n) (Fin s) ℝ =>
      |(Real.sqrt (n:ℝ))⁻¹ * ∑ t : Fin n, (a₀+b₀*((t.val:ℝ)/(n:ℝ)))*z t j|) hω.symm
  · intro j
    have h := johansen_observed_sample_mean_zero (fun n => Va (n:ℤ)) (fun n => Sa (n:ℤ))
      hTransient hMean j
    refine h.congr_left fun n => ?_
    filter_upwards [hAe n] with ω hω
    exact congrArg (fun z : Matrix (Fin n) (Fin s) ℝ => (n:ℝ)⁻¹ * ∑ t, z t j) hω
  · rw [hSigmaShift] at hLaw
    let XI (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ :=
      fun t j => (vectorPartialSum e₀ t.val ω).ofLp j
    have hX (n : ℕ) (ω : Ω) : XI n ω*(Apᵀ)ᵀ = X₀ n ω := by
      rw [Matrix.transpose_transpose]
      funext t i
      change (∑ j, (vectorPartialSum e₀ t.val ω).ofLp j*Ap j i) = _
      simp only [X₀,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm]
    intro test
    refine (hLaw test).congr' (Eventually.of_forall fun n => ?_)
    apply congrArg (fun c : ℝ≥0∞ => c.toReal - ‖test‖*(P Set.univ).toReal)
    apply outerExpectation_congr_ae
    filter_upwards [hAe n] with ω hω
    change ENNReal.ofReal (test (johansenRawSampleMoments (E₀ n ω)
      (fun t i => (Va ((t.val:ℤ)) ω).ofLp i) (XI n ω*(Apᵀ)ᵀ)) + ‖test‖) = _
    rw [hω,hX]

/-- ECON Theorem 16.22. The primitive observed joint law uses the cointegrating coordinates,
all lagged differences, and the walk of the orthogonal innovations from
the sample start. The population stationary Gram is positive definite. -/
theorem johansen_vecm_none_observed_raw_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (Y e : VectorSeries Ω m) (Y₂ E : ℤ → TimeSeriesL2 P m)
    (hY : ∀ t, Y₂ t =ᵐ[P] Y t) (hE : ∀ t, E t =ᵐ[P] e t)
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hSigma : (seriesLagCovariance P e 0).PosDef)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) (hG : ∀ j, p ≤ j → G j = 0)
    (hRec : satisfiesVECM P Y₂ E A B G 0)
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B G))
    (hComplement : IsUnit (Apᵀ*(1-∑' j,G j)*Bp)) :
    let e₀ (t : ℤ) := e (t+p)
    let Sigma := seriesLagCovariance P e 0
    let W (n : ℕ) (ω : Ω) := johansenObservedStationaryStack n p Y B ω
    let E₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e₀ ((t.val:ℤ)+1) ω).ofLp j
    let X₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r)) ℝ :=
      fun t j => (Apᵀ *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j
    ∃ (C : Matrix (Fin (r+p*m)) (Fin (r+p*m)) ℝ) (K : Matrix (Fin (r+p*m)) (Fin m) ℝ),
      C.PosDef ∧
      (∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, W n ω t j)
        atTop (fun _ => 0)) ∧
      ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
        ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ, Measurable J ∧
          TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
          WeakConvergesOuter (fun _ => P)
            (fun n ω => johansenRawSampleMoments (E₀ n ω) (W n ω) (X₀ n ω))
            (ν.map (fun w =>
              ((((C,Apᵀ*unitPathCrossMoment w w*Ap),(0,Apᵀ*J w)),Sigma),
                Apᵀ*((J w+Sigma)*Kᵀ)))) := by
  obtain ⟨C,K,hC,_,hMean,ν,hBrownian,J,hJ,hForward,hLaw⟩ :=
    johansen_vecm_none_observed_raw_law_with_affine_means hr Y e Y₂ E hY hE hM hSigma
      A B Ap Bp hA hB hBp hOA hOB G hG hRec hRoot hComplement
  exact ⟨C,K,hC,hMean,ν,hBrownian,J,hJ,hForward,hLaw⟩

end Hansen_METRICS.Ch16
