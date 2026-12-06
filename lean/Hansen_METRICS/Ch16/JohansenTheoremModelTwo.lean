import Hansen_METRICS.Ch16.JohansenDeterministicCoreAssemblyExtended
import Hansen_METRICS.Ch16.JohansenRestrictedInterceptPrimitive
import Hansen_METRICS.Ch16.JohansenRestrictedInterceptGeometry
import Hansen_METRICS.Ch16.JohansenRestrictedInterceptCenter
import Hansen_METRICS.Ch16.JohansenDeterministicCoreAssembly
import Hansen_METRICS.Ch16.JohansenObservedScaledSplit
import Hansen_METRICS.Ch16.JohansenObservedDeterministicTrace
import Hansen_METRICS.Ch16.JohansenInnovationRecoding
import Hansen_METRICS.Ch16.JohansenCoordinateInclusion
import Hansen_METRICS.Ch16.JohansenTrailingBrownianScore
import Hansen_METRICS.Ch16.JohansenBrownianMomentTrace
import Hansen_METRICS.Ch16.JohansenObservedCausalLaw
import Hansen_METRICS.Ch16.JohansenShortNonsingular
import Hansen_METRICS.Ch16.JohansenVanishingEvents
import Hansen_METRICS.Ch16.JohansenSampleMomentMeasurability
import Hansen_METRICS.Ch16.JohansenObservedRecurrence
import Hansen_METRICS.Ch16.JohansenFiniteInput

/-! The Johansen trace limit for Model 2, with a restricted intercept. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal MatrixOrder

namespace Hansen_METRICS.Ch16

private theorem johansen_intercept_measurable_projected_coordinate {Ω : Type*} [MeasurableSpace Ω]
    {m d : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) {x : Ω → EuclideanSpace ℝ (Fin m)}
    (hx : Measurable x) (i : Fin d) :
    Measurable (fun ω => (L *ᵥ (x ω).ofLp) i) := by
  let f := johansenRectangularCLM L
  have h := (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp (f.continuous.measurable.comp hx)
  change Measurable (fun ω => (f (x ω)).ofLp i) at h
  simpa only [f,johansen_rectangular_CLM_apply] using h

set_option maxHeartbeats 2000000 in
/-- ECON Theorem 16.22. The original restricted-intercept likelihood
trace converges to the Brownian trace with the retained constant. -/
theorem johansen_theorem_16_22_restrictedIntercept {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r < m)
    (Y e : VectorSeries Ω m) (Y₂ E₂ : ℤ → TimeSeriesL2 P m)
    (hY₂ : ∀ t, Y₂ t =ᵐ[P] Y t) (hE₂ : ∀ t, E₂ t =ᵐ[P] e t)
    (F : Filtration ℤ mΩ) (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (a : EuclideanSpace ℝ (Fin m)) (ha : a.ofLp ∈ Set.range A.mulVec)
    (hModel : ∀ t : ℤ, Y₂ t-Y₂ (t-1) =
      woldApply (A*Bᵀ) (Y₂ (t-1)) + constantTimeSeriesL2 P a + E₂ t +
        ∑ i : Fin p, woldApply (Gp i) (Y₂ (t-i.val-1)-Y₂ (t-i.val-2)))
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B
      (fun i => if hi : i < p then Gp ⟨i,hi⟩ else 0)))
    (hNonI2 : IsUnit (Apᵀ*(1-∑ i,Gp i)*Bp))
    (lam : ℕ → Ω → Fin (m+1) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
        let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
          johansenSamplePencil n p .restrictedIntercept (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω))) :
    ∃ ρ : Measure (UnitPath (m-r)), IsVectorBrownianPathLaw 1 ρ ∧
      ∃ K : UnitPath (m-r) → Matrix (Fin (m-r+1)) (Fin (m-r)) ℝ,
        Measurable K ∧
        TendstoInMeasure ρ (fun n w => unitForwardSum n (johansenLimitRegressor .restrictedIntercept false w) w)
          atTop K ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin (m+1),
            if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
          (ρ.map (fun w => let x : UnitPath (m-r+1) := johansenLimitRegressor .restrictedIntercept false w
            ((K w)ᵀ*(unitPathCrossMoment x x)⁻¹*K w).trace)) := by
  let d := m-r
  let Sigma₀ := seriesLagCovariance P e 0
  obtain ⟨v,hRepr,hRecL₂,hFit₁⟩ := johansen_restricted_intercept_center_observations hr.le A B Ap Bp hA hB hAp
    hOA hOB Gp hNonI2 Y Y₂ E₂ hY₂ a ha hModel lam hFit
  let Y₁ (t : ℤ) := Y₂ t+constantTimeSeriesL2 P v
  let Z (t : ℤ) := (Lp.aestronglyMeasurable (Y₁ t)).aemeasurable.mk (Y₁ t)
  have hZ (t : ℤ) : Measurable (Z t) := (Lp.aestronglyMeasurable (Y₁ t)).aemeasurable.measurable_mk
  have hZ₂ (t : ℤ) : Y₁ t =ᵐ[P] Z t := (Lp.aestronglyMeasurable (Y₁ t)).aemeasurable.ae_eq_mk
  have hEqZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω+v :=
    ae_all_iff.mpr fun t => (hZ₂ t).symm.trans (hRepr t)
  have hFitZ : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
        let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
          johansenSamplePencil n p JohansenDeterministic.restrictedIntercept (fun t => Z t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)) := by
    apply hFit₁.mono
    apply Eventually.of_forall
    intro n
    filter_upwards [hEqZ] with ω hz hw
    have h := funext hz
    rw [h]
    exact hw
  have hModel₀ (t : ℤ) : Y₁ t-Y₁ (t-1) =
      woldApply (A*Bᵀ) (Y₁ (t-1)) + constantTimeSeriesL2 P 0 + E₂ t +
        ∑ i : Fin p, woldApply (Gp i) (Y₁ (t-i.val-1)-Y₁ (t-i.val-2)) := by
    simpa only [granger_constant_zero,add_zero] using hRecL₂ t
  have hRec : ∀ᵐ ω ∂P, ∀ t : ℤ, Z t ω-Z (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Z (t-1) ω) + e t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Z (t-i.val-1) ω-Z (t-i.val-2) ω) := by
    have h := johansen_observed_recurrence_ae Z e Y₁ E₂ hZ₂ hE₂ A B Gp 0 0
      (fun t => by simpa only [smul_zero,add_zero] using hModel₀ t)
    simpa only [smul_zero,add_zero] using h
  let G (j : ℕ) : Matrix (Fin m) (Fin m) ℝ := if hj : j < p then Gp ⟨j,hj⟩ else 0
  obtain ⟨hG,hGS⟩ := johansen_finite_lag_extension Gp
  have hRecL2 : satisfiesVECM P Y₁ E₂ A B G 0 :=
    johansen_satisfies_finite_vecm Y₁ E₂ A B Gp 0 hModel₀
  have hNon : IsUnit (Apᵀ*(1-∑' j,G j)*Bp) := by
    rw [show (∑' j,G j) = ∑ i,Gp i from hGS]
    exact hNonI2
  obtain ⟨C,K₀,hC,hAffine,hMean,ν₀,hB₀,J₀,hJ₀,_,hRaw⟩ :=
    johansen_vecm_none_observed_raw_law_with_affine_means hr.le Z e Y₁ E₂ hZ₂ hE₂ hM hCov
      A B Ap Bp hA hB hBp hOA hOB G hG hRecL2 hRoot hNon
  let _ : IsProbabilityMeasure ν₀ := hB₀.probability
  let s := r+p*m
  let W (n : ℕ) (ω : Ω) := johansenObservedStationaryStack n p Z B ω
  let e₀ (t : ℤ) := e (t+p)
  let R := johansenLagSelector r p m
  let L := johansenCointegrationSelector r p m
  let P₀ (w : UnitPath m) := Apᵀ*unitPathCrossMoment w w*Ap
  let Jbase (w : UnitPath m) := Apᵀ*J₀ w
  let Kbase (w : UnitPath m) := Apᵀ*((J₀ w+Sigma₀)*K₀ᵀ)
  let seed (w : UnitPath m) : JohansenRawMomentBlocks s d m :=
    johansenCenteredRawSeed C (P₀ w) (Jbase w) Sigma₀ (Kbase w)
  have hP₀ : AEMeasurable P₀ ν₀ :=
    (((continuous_const (y:=Apᵀ)).matrix_mul continuous_id).matrix_mul continuous_const).measurable.comp_aemeasurable
      (johansen_path_crossMoment_aemeasurable hB₀)
  have hJbase : Measurable Jbase := ((continuous_const (y:=Apᵀ)).matrix_mul continuous_id).measurable.comp hJ₀
  have hKbase : Measurable Kbase :=
    ((continuous_const (y:=Apᵀ)).matrix_mul ((continuous_id.add continuous_const).matrix_mul continuous_const)).measurable.comp hJ₀
  have hSeed : AEMeasurable seed ν₀ :=
    johansen_short_centered_seed_measurable C Sigma₀ hP₀ hJbase.aemeasurable hKbase.aemeasurable
  have hM₀ : StationaryErgodicMDS P e₀ (adfShiftedFiltration F p) := adf_stationaryMDS_shift hM p
  obtain ⟨V,hV,hVcov⟩ := johansen_exists_trailing_innovation_whitener Ap hAp Sigma₀ hCov
  obtain ⟨H,hH,hHtail,hHSigma,hHcov,hHA,hHArank⟩ :=
    johansen_trailing_innovation_recode hr.le A Ap hA hAp hOA V hV Sigma₀ hCov hVcov
  let HH := H*A
  let f : Fin d → Fin m := johansenTrailingIndex hr.le 0
  let g : Fin (d+1) → Fin (m+1) := johansenTrailingIndex hr.le 1
  let Ap' := johansenCoordinateInclusion f
  have hAp'rank : Ap'.rank = d := by
    apply johansen_coordinate_inclusion_rank
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change r+i.val = r+j.val at hh
    omega
  have hHA' : Ap'ᵀ*HH = 0 := (johansen_coordinate_inclusion_left f HH).trans hHA
  let e' (t : ℤ) (ω : Ω) := (Matrix.toEuclideanLin H).toContinuousLinearMap (e₀ t ω)
  let Sigma := seriesLagCovariance P e' 0
  have hSigma : Sigma = H*Sigma₀*Hᵀ := by
    rw [show Sigma = H*seriesLagCovariance P e₀ 0*Hᵀ from johansen_linear_lag_zero_covariance hM₀ H,
      adf_lagZeroCovariance_shift hM p]
  have hSigPD : Sigma.PosDef := hSigma.symm ▸ hHSigma
  have hSelectCov : Sigma.submatrix f f = 1 := hSigma.symm ▸ hHcov
  have hApCov : Ap'ᵀ*Sigma*Ap' = 1 := by
    change (johansenCoordinateInclusion f)ᵀ*Sigma*johansenCoordinateInclusion f = 1
    rw [johansen_coordinate_inclusion_left,johansen_coordinate_inclusion_right]
    exact hSelectCov
  let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e' ((t.val:ℤ)+1) ω).ofLp j
  let Eraw (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e₀ ((t.val:ℤ)+1) ω).ofLp j
  have hErec (n : ℕ) (ω : Ω) : Eraw n ω*Hᵀ = E n ω := by
    funext i j
    change (∑ k, (e₀ ((i.val:ℤ)+1) ω).ofLp k*H j k) =
      (H *ᵥ (e₀ ((i.val:ℤ)+1) ω).ofLp) j
    change _ = ∑ k, H j k*(e₀ ((i.val:ℤ)+1) ω).ofLp k
    exact sum_congr rfl fun k _ => mul_comm ((e₀ ((i.val:ℤ)+1) ω).ofLp k) (H j k)
  let D := Apᵀ*(1-∑ j,Gp j)
  let Z₀ (t : ℤ) := Z (t+p)
  let u (ω : Ω) :=
    D *ᵥ (Z₀ 0 ω).ofLp+Apᵀ *ᵥ (vectorVARLevelCorrection Z₀ Gp 0 ω).ofLp
  let u' (ω : Ω) (j : Fin (d+1)) := Sum.elim (V *ᵥ u ω) (fun _ : Fin 1 => 0) (finSumFinEquiv.symm j)
  have hCorr : Measurable (vectorVARLevelCorrection Z₀ Gp 0) := by
    apply Finset.measurable_fun_sum
    intro j _
    refine (Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp j)).continuous.measurable.comp ?_
    exact Finset.measurable_fun_sum _ fun i _ => (hZ _).sub (hZ _)
  have hu (j : Fin d) : Measurable (fun ω => (u ω) j) :=
    (johansen_intercept_measurable_projected_coordinate D (hZ (0+p)) j).add
      (johansen_intercept_measurable_projected_coordinate Apᵀ hCorr j)
  have hu' (j : Fin (d+1)) : Measurable (fun ω => u' ω j) := by
    rcases hj : (finSumFinEquiv.symm : Fin (d+1) ≃ (Fin d ⊕ Fin 1)) j with i|i
    · simp only [u',hj,Sum.elim_inl,Matrix.mulVec,dotProduct]
      exact Finset.measurable_fun_sum _ fun k _ => (hu k).const_mul _
    · simp only [u',hj,Sum.elim_inr]
      exact measurable_const
  have hSqMean (j : Fin s) : ADFBoundedInProb P (fun (n : ℕ) ω =>
      (Real.sqrt (n:ℝ))⁻¹*∑ t : Fin n,W n ω t j) := by
    simpa only [zero_mul,add_zero,one_mul] using hAffine 1 0 j
  obtain ⟨hMix,ν,hν,Q,J,hQ,hJ,hQA,hJL,hPrimitive⟩ :=
    johansen_restricted_intercept_primitive_law (D:=UnitPath m) (ν₀:=ν₀) (s:=s) hr.le hM₀ W Apᵀ V H hHtail
      C seed hSeed (ae_of_all ν₀ fun _ => rfl) hRaw hMean hSqMean u' (fun j => (hu' j).aemeasurable)
  let _ : IsProbabilityMeasure ν := hν.probability
  let Q' (w : UnitPath m) := (Q w).submatrix g g
  let J' (w : UnitPath m) := (J w).submatrix g id
  let C' := Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)
  have hQ' : Measurable Q' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => Q w (g i) (g j))
    exact ((measurable_pi_apply (g j)).comp (measurable_pi_apply (g i))).comp hQ.measurable
  have hJ' : Measurable J' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => J w (g i) j)
    exact ((measurable_pi_apply j).comp (measurable_pi_apply (g i))).comp hJ
  let T (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => Real.sqrt (n:ℝ)
  let Base (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    ((V*Apᵀ) *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j
  let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+1)) ℝ := fun t j =>
    ((Matrix.fromCols (Base n ω) (T n)).submatrix id finSumFinEquiv.symm) t j+u' ω j
  let Xlev (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    ((V*D) *ᵥ (Z ((t.val:ℤ)+p) ω).ofLp) j
  let Xobs (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+1)) ℝ :=
    (Matrix.fromCols (Xlev n ω) (T n)).submatrix id finSumFinEquiv.symm
  let Uraw (n : ℕ) (ω : Ω) := johansenResponse n p (fun t => Z t ω)
  let U (n : ℕ) (ω : Ω) := Uraw n ω*Hᵀ
  let S (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ := fun t i => (Bᵀ *ᵥ (Z ((t.val:ℤ)+p) ω).ofLp) i
  let Zs (n : ℕ) (ω : Ω) := johansenShortDesign n p JohansenDeterministic.restrictedIntercept (fun t => Z t ω)
  let Zr (n : ℕ) (ω : Ω) := W n ω*R
  let M (n : ℕ) (ω : Ω) := johansenResidualizer (Zr n ω)
  let Zl (n : ℕ) (ω : Ω) := johansenLagDesign n p (fun t => Z t ω)
  have hSsel (n : ℕ) (ω : Ω) : W n ω*L = S n ω :=
    (johansen_none_actual_selectors (n:=n) (p:=p) Z B ω).1
  have hZsel (n : ℕ) (ω : Ω) : Zr n ω = (Zl n ω).submatrix id finProdFinEquiv.symm :=
    (johansen_none_actual_selectors (n:=n) (p:=p) Z B ω).2
  have hMZ (n : ℕ) (ω : Ω) : M n ω = johansenResidualizer (Zs n ω) := by
    rw [show M n ω = johansenResidualizer (Zr n ω) from rfl,hZsel,
      johansen_short_reindex_residualizer,← johansen_none_lag_residualizer]
    rfl
  obtain ⟨hRPD,hCPD⟩ := johansen_stationary_stack_selected_grams (r:=r) (p:=p) (m:=m) C hC
  let Long (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m+1)) ℝ :=
    johansenLongDesign n p .restrictedIntercept (fun t => Z t ω)
  have hSplit n ω (hn : 0 < n) :
      ∃ C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, IsUnit C ∧
        (Long n ω*C).submatrix id
          (finSumFinEquiv.trans (finCongr (show r+(m-r+1)=m+1 by omega))) =
        Matrix.fromCols (S n ω) (Xobs n ω) := by
    have h := johansen_observed_scaled_split_recode (n:=n) (p:=p) hr.le JohansenDeterministic.restrictedIntercept (fun t => Z t ω)
      B Ap Bp (1-∑ j,Gp j) hB hOB hNonI2 V hV (Real.sqrt (n:ℝ))
      (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
    obtain ⟨C,hC,hSplit⟩ := h
    refine ⟨C,hC,?_⟩
    have hT : Real.sqrt (n:ℝ) • (johansenLongDesign n p JohansenDeterministic.restrictedIntercept (fun t => Z t ω)).submatrix id (Fin.natAdd m) = T n := by
      funext i j
      change Real.sqrt (n:ℝ)*(johansenLongDesign n p JohansenDeterministic.restrictedIntercept (fun t => Z t ω)) i (Fin.natAdd m j) =
        Real.sqrt (n:ℝ)
      have hj : ¬(Fin.natAdd m j).val < m := by
        change ¬ m+j.val < m
        omega
      have hClock : (johansenLongDesign n p JohansenDeterministic.restrictedIntercept (fun t => Z t ω)) i (Fin.natAdd m j) = 1 := by
        simp only [johansenLongDesign,dite_eq_right hj]
      rw [hClock,mul_one]
    dsimp only at hSplit
    rw [hT] at hSplit
    exact hSplit
  have hSMeas (n : ℕ) : Measurable (S n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      johansen_intercept_measurable_projected_coordinate Bᵀ (hZ _) j
  have hWMeas (n : ℕ) : Measurable (W n) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    rcases hj : (johansenStationaryIndex r p m).symm j with k|⟨k,l⟩
    · simpa only [W,johansenObservedStationaryStack,hj,Sum.elim_inl] using
        johansen_intercept_measurable_projected_coordinate Bᵀ (hZ ((i.val:ℤ)+p)) k
    · simp only [W,johansenObservedStationaryStack,hj,Sum.elim_inr,johansenLagDesign]
      let f (ω : Ω) := Z ((i.val:ℤ)+p-k.val) ω-Z ((i.val:ℤ)+p-k.val-1) ω
      have hf : Measurable f := (hZ _).sub (hZ _)
      change Measurable ((EuclideanSpace.proj (𝕜:=ℝ) l) ∘ f)
      exact (EuclideanSpace.proj (𝕜:=ℝ) l).continuous.measurable.comp hf
  have hZMeas (n : ℕ) : Measurable (Zr n) :=
    (continuous_id.matrix_mul continuous_const).measurable.comp (hWMeas n)
  have hEMeas (n : ℕ) : Measurable (E n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      johansen_intercept_measurable_projected_coordinate H (hM₀.measurable _) j
  have hBase (n : ℕ) : Measurable (Base n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      johansen_intercept_measurable_projected_coordinate (V*Apᵀ)
        (Finset.measurable_fun_sum _ fun k _ => hM₀.measurable _) j
  have hXMeas (n : ℕ) : Measurable (X n) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    apply Measurable.add _ (hu' j)
    rcases hj : (finSumFinEquiv.symm : Fin (d+1) ≃ (Fin d ⊕ Fin 1)) j with k|k
    · simp only [Matrix.submatrix_apply,id_eq,hj]
      let get (b : Matrix (Fin n) (Fin d) ℝ) := b i k
      change Measurable (get ∘ Base n)
      exact ((measurable_pi_apply k).comp (measurable_pi_apply i)).comp (hBase n)
    · simp only [Matrix.submatrix_apply,id_eq,hj,T]
      exact measurable_const
  have hMCore (n : ℕ) : Measurable (fun ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1) :=
    measurable_fst.comp (johansen_measurable_raw_sample_moments (hEMeas n) (hWMeas n) (hXMeas n))
  let a₀ (n : ℕ) (ω : Ω) := W n ω*L*HHᵀ+E n ω
  let seedFinal (w : UnitPath m) : JohansenMomentBlocks r (d+1) m :=
    (((C',Q' w),(C'*HHᵀ,J' w)),Sigma+HH*C'*HHᵀ)
  have hFinal := johansen_joint_normalized_core_from_tight_mixed_of_nonsingular_limit (ν:=ν) (s:=s) (q:=p*m) (r:=r) (d:=d+1) (m:=m)
    E W X R L HH C hRPD.isUnit hCPD.isUnit Sigma Q' J' hQ' hJ' hMCore hPrimitive hMix
  let moment (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments (Zs n ω) (U n ω) (S n ω) (Xobs n ω)
  have hBad := johansen_short_gram_singular_prob_zero (D:=UnitPath m) (ν:=ν₀) (s:=s) (q:=p*m) (d:=d) (m:=m)
    (fun n ω i j => (e₀ ((i.val:ℤ)+1) ω).ofLp j) W
    (fun n ω i j => (Apᵀ *ᵥ (vectorPartialSum e₀ i.val ω).ofLp) j) R C hRPD.isUnit seed hSeed
    (ae_of_all ν₀ fun _ => rfl) hRaw
  have hMom : WeakConvergesOuter (fun _ => P) moment (ν.map seedFinal) := by
    refine johansen_weak_agree_outside_vanishing_events hFinal
      (fun n => {ω | ¬ IsUnit ((Zr n ω)ᵀ*Zr n ω)}) hBad ?_
    apply Eventually.of_forall
    intro n
    filter_upwards [hRec] with ω hw hGood
    have hGram : (Zr n ω)ᵀ*(Zr n ω) =
        ((Zl n ω)ᵀ*(Zl n ω)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
      rw [hZsel,show ((Zl n ω).submatrix id finProdFinEquiv.symm)ᵀ =
        ((Zl n ω)ᵀ).submatrix finProdFinEquiv.symm id from rfl]
      exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
    have hZG : IsUnit ((Zl n ω)ᵀ*(Zl n ω)) := by
      have h : IsUnit (((Zl n ω)ᵀ*(Zl n ω)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) := by
        rw [← hGram]
        exact not_not.mp hGood
      exact (Matrix.isUnit_submatrix_equiv _ _).mp h
    obtain ⟨hObs,hResp⟩ := johansen_restricted_intercept_observed_geometry (n:=n)
      Z e A B Ap Gp V H hOA ω hw hZG
    change johansenResidualizer (Zs n ω)*Xobs n ω = johansenResidualizer (Zs n ω)*X n ω at hObs
    have hR' : johansenResidualizer (Zs n ω)*U n ω = johansenResidualizer (Zs n ω)*a₀ n ω := by
      change johansenResidualizer (Zs n ω)*U n ω =
        (johansenResidualizer (Zs n ω)*S n ω)*HHᵀ+johansenResidualizer (Zs n ω)*(Eraw n ω*Hᵀ) at hResp
      rw [hResp,hErec]
      simp only [a₀,hSsel,Matrix.mul_add,Matrix.mul_assoc]
    dsimp only [moment,johansenResidualizedSampleMoments]
    rw [← show M n ω = johansenResidualizer (Zr n ω) from rfl,hMZ,hSsel,hR',hObs]
    simp only [a₀,hSsel]
  have hUMeas (n : ℕ) : Measurable (U n) := by
    apply (continuous_id.matrix_mul continuous_const).measurable.comp
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp ((hZ _).sub (hZ _))
  have hObsMeas (n : ℕ) : Measurable (Xobs n) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    rcases hj : (finSumFinEquiv.symm : Fin (d+1) ≃ (Fin d ⊕ Fin 1)) j with k|k
    · simp only [Xobs,Matrix.submatrix_apply,id_eq,hj]
      change Measurable (fun ω => ((V*D) *ᵥ (Z ((i.val:ℤ)+p) ω).ofLp) k)
      exact johansen_intercept_measurable_projected_coordinate (V*D) (hZ ((i.val:ℤ)+p)) k
    · simp only [Xobs,Matrix.submatrix_apply,id_eq,hj,T]
      exact measurable_const
  have hMomM (n : ℕ) : Measurable (moment n) := by
    have h := johansen_measurable_residualized_sample_moments (hZMeas n) (hUMeas n) (hSMeas n) (hObsMeas n)
    convert h using 1
    funext ω
    simp only [moment,johansenResidualizedSampleMoments,← hMZ,M]
  obtain ⟨hρ,K,hK,hKL,hApp⟩ :=
    johansen_trailing_brownian_score hr.le hν hSigPD.posSemidef JohansenDeterministic.restrictedIntercept false J hJL
  let T₀ := selectPathCoordinates f
  have hρ' : IsVectorBrownianPathLaw 1 (ν.map T₀) := hSelectCov ▸ hρ
  have hApp' : (fun w => J' w*Ap') =ᵐ[ν] fun w => K (T₀ w) := by
    filter_upwards [hApp] with w hw
    rw [hw]
    exact johansen_coordinate_inclusion_right f (J' w)
  have hQApp : Q' =ᵐ[ν] fun w =>
      unitPathCrossMoment (johansenLimitRegressor JohansenDeterministic.restrictedIntercept false (T₀ w)) (johansenLimitRegressor JohansenDeterministic.restrictedIntercept false (T₀ w)) := by
    filter_upwards [hν.continuous_paths] with w hw
    have h := hQA w (fun i => (hw i).measurable)
    rw [show Q' w = (Q w).submatrix g g from rfl,h]
    let R : UnitPath (m+1) := johansenLimitRegressor .restrictedIntercept false w
    have hR : selectPathCoordinates g R = johansenLimitRegressor .restrictedIntercept false (T₀ w) :=
      johansen_select_trailing_deterministic hr.le .restrictedIntercept false w
    exact ((johansen_select_grid_and_integral_grams g 0 R).2).symm.trans
      (congrArg (fun p : UnitPath (d+1) => unitPathCrossMoment p p) hR)
  obtain ⟨hProb,hPos,hTraceLaw⟩ := johansen_projected_brownian_trace_of_moments hr.le JohansenDeterministic.restrictedIntercept false hSigPD
    HH Ap' hHArank hAp'rank hHA' hApCov C' hCPD T₀ (continuous_cointegratingSelectedPath f).measurable hρ'
    Q' hQ'.aemeasurable J' hJ' K hK hQApp hApp'
  let _ : IsProbabilityMeasure (ν.map seedFinal) := hProb
  have hRecode : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ∃ C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, IsUnit C ∧
        (Long n ω*C).submatrix id
          (finSumFinEquiv.trans (finCongr (show r+(m-r+1)=m+1 by omega))) =
        Matrix.fromCols (S n ω) (Xobs n ω) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ae_of_all P fun ω => hSplit n ω hn
  have hHt : IsUnit Hᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hTrace := johansen_observed_deterministic_trace_of_recoded_moments hr.le JohansenDeterministic.restrictedIntercept Z S Xobs lam hFitZ Hᵀ
    hHt hRecode hPos hMomM hMom
  rw [hTraceLaw] at hTrace
  exact ⟨ν.map T₀,hρ',K,hK,hKL,hTrace⟩

end Hansen_METRICS.Ch16
