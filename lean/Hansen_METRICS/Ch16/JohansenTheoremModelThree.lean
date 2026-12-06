import Hansen_METRICS.Ch16.JohansenAffineObservedHomogeneous
import Hansen_METRICS.Ch16.JohansenObservedCausalLaw
import Hansen_METRICS.Ch16.JohansenUnrestrictedInterceptPrimitive
import Hansen_METRICS.Ch16.JohansenAugmentedStationarySchur
import Hansen_METRICS.Ch16.JohansenInterceptObservedGeometry
import Hansen_METRICS.Ch16.JohansenCenteredClock
import Hansen_METRICS.Ch16.JohansenWhitenedDriftAlignment
import Hansen_METRICS.Ch16.JohansenMaskedDriftLaw
import Hansen_METRICS.Ch16.JohansenAlignedDriftGeometry
import Hansen_METRICS.Ch16.JohansenObservedScaledSplit
import Hansen_METRICS.Ch16.JohansenDeterministicCoreAssemblyExtended
import Hansen_METRICS.Ch16.JohansenGramNonsingularProbability
import Hansen_METRICS.Ch16.JohansenStandardizedObservedTrace
import Hansen_METRICS.Ch16.JohansenInnovationRecoding
import Hansen_METRICS.Ch16.JohansenSampleMomentMeasurability

/-! The original observed Johansen trace statistic with an unrestricted intercept. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal MatrixOrder

namespace Hansen_METRICS.Ch16

private theorem johansen_measurable_projected_level {Ω : Type*} [MeasurableSpace Ω]
    {m d : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) {x : Ω → EuclideanSpace ℝ (Fin m)}
    (hx : Measurable x) (i : Fin d) :
    Measurable (fun ω => (L *ᵥ (x ω).ofLp) i) := by
  let f := johansenRectangularCLM L
  have h := (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp (f.continuous.measurable.comp hx)
  change Measurable (fun ω => (f (x ω)).ofLp i) at h
  simpa only [f,johansen_rectangular_CLM_apply] using h

private theorem johansen_projected_level_shift {n m q p : ℕ}
    {model : JohansenDeterministic} (hModel : 0 < model.shortColumns)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin q) (Fin m) ℝ)
    (hZ : IsUnit ((johansenShortDesign n p model Y)ᵀ*johansenShortDesign n p model Y)) :
    let M := johansenResidualizer (johansenShortDesign n p model Y)
    let X : Matrix (Fin n) (Fin q) ℝ := fun t j => (B *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
    let X' : Matrix (Fin n) (Fin q) ℝ := fun t j => (B *ᵥ (Y ((t.val:ℤ)+p)+v).ofLp) j
    M*X'=M*X := by
  intro M X X'
  let a := B *ᵥ v.ofLp
  have hX : X' = X+Matrix.vecMulVec (1 : Fin n → ℝ) a := by
    funext t j
    change (B *ᵥ (Y ((t.val:ℤ)+p)+v).ofLp) j = (B *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j+1*a j
    simp only [WithLp.ofLp_add,Matrix.mulVec_add,Pi.add_apply,one_mul,a]
  rw [hX,Matrix.mul_add,johansen_short_intercept_annihilates hModel Y hZ a,add_zero]

set_option maxHeartbeats 3500000 in
/-- ECON Theorem 16.22. The original unrestricted-intercept likelihood
trace converges to the Brownian trace with its exact drift specification. -/
theorem johansen_theorem_16_22_intercept {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r < m)
    (Y e : VectorSeries Ω m) (Y₂ E₂ : ℤ → TimeSeriesL2 P m)
    (hY₂ : ∀ t, Y₂ t =ᵐ[P] Y t) (hE₂ : ∀ t, E₂ t =ᵐ[P] e t)
    (F : Filtration ℤ mΩ) (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (a : EuclideanSpace ℝ (Fin m))
    (hModel : ∀ t : ℤ, Y₂ t-Y₂ (t-1) =
      woldApply (A*Bᵀ) (Y₂ (t-1)) + constantTimeSeriesL2 P a + E₂ t +
        ∑ i : Fin p, woldApply (Gp i) (Y₂ (t-i.val-1)-Y₂ (t-i.val-2)))
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B
      (fun i => if hi : i < p then Gp ⟨i,hi⟩ else 0)))
    (hNonI2 : IsUnit (Apᵀ*(1-∑ i,Gp i)*Bp))
    (lam : ℕ → Ω → Fin m → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin m) (Fin m) ℝ,
        let Q : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ :=
          johansenSamplePencil n p .intercept (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω))) :
    let drift : Bool := if Apᵀ *ᵥ a.ofLp = 0 then false else true
    ∃ ρ : Measure (UnitPath (m-r)), IsVectorBrownianPathLaw 1 ρ ∧
      ∃ K : UnitPath (m-r) → Matrix (Fin (m-r)) (Fin (m-r)) ℝ,
        Measurable K ∧
        TendstoInMeasure ρ (fun n w => unitForwardSum n (johansenLimitRegressor .intercept drift w) w)
          atTop K ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin m,
            if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
          (ρ.map (fun w => let x : UnitPath (m-r) := johansenLimitRegressor .intercept drift w
            ((K w)ᵀ*(unitPathCrossMoment x x)⁻¹*K w).trace)) := by
  intro drift
  let d := m-r
  let s := r+p*m
  let Sigma₀ := seriesLagCovariance P e 0
  have h0 : (0 : EuclideanSpace ℝ (Fin m)).ofLp ∈ Set.range A.mulVec :=
    ⟨0,by simp only [Matrix.mulVec_zero,WithLp.ofLp_zero]⟩
  obtain ⟨v,w,Z,hZ,hMatch,hLoad,hD,hZ₂,hRecL₂,hRec⟩ :=
    johansen_affine_observed_homogeneous hr.le Y e Y₂ E₂ hY₂ hE₂ A B Ap Bp Gp
      hA hB hAp hOA hOB hNonI2 a 0 h0 (by simpa only [smul_zero,add_zero] using hModel)
  let Z₂ (t : ℤ) := Y₂ t+constantTimeSeriesL2 P (v+(t:ℝ) • w)
  let Y₀ (t : ℤ) (ω : Ω) := Z t ω+(-v)+(t:ℝ) • (-w)
  let Y₁ (t : ℤ) (ω : Ω) := Z t ω+(-v)
  have hY₀ (t : ℤ) : Measurable (Y₀ t) := ((hZ t).add measurable_const).add measurable_const
  have hYeq : ∀ᵐ ω ∂P, ∀ t, Y₀ t ω=Y t ω := by
    filter_upwards [hMatch] with ω hw
    intro t
    simp only [Y₀,hw t,smul_neg]
    abel
  have hFit₀ : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin m) (Fin m) ℝ,
        let Q : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ :=
          johansenSamplePencil n p .intercept (fun t => Y₀ t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)) := by
    apply hFit.mono
    apply Eventually.of_forall
    intro n
    filter_upwards [hYeq] with ω he hw
    rw [funext he]
    exact hw
  let G (j : ℕ) : Matrix (Fin m) (Fin m) ℝ := if hj : j < p then Gp ⟨j,hj⟩ else 0
  obtain ⟨hG,hGS⟩ := johansen_finite_lag_extension Gp
  have hRecL2 : satisfiesVECM P Z₂ E₂ A B G 0 :=
    johansen_satisfies_finite_vecm Z₂ E₂ A B Gp 0
      (fun t => by simpa only [granger_constant_zero,add_zero] using hRecL₂ t)
  have hNon : IsUnit (Apᵀ*(1-∑' j,G j)*Bp) := by
    rw [show (∑' j,G j) = ∑ i,Gp i from hGS]
    exact hNonI2
  obtain ⟨C,K₀,hC,hAffine,hMean,ν₀,hB₀,J₀,hJ₀,_,hRaw⟩ :=
    johansen_vecm_none_observed_raw_law_with_affine_means hr.le Z e Z₂ E₂ hZ₂ hE₂ hM hCov
      A B Ap Bp hA hB hBp hOA hOB G hG hRecL2 hRoot hNon
  let _ : IsProbabilityMeasure ν₀ := hB₀.probability
  let W (n : ℕ) (ω : Ω) := johansenObservedStationaryStack n p Z B ω
  let e₀ (t : ℤ) := e (t+p)
  let W' (n : ℕ) (ω : Ω) := johansenStationaryStackWithIntercept (W n ω)
  let R := johansenLagSelector r p m
  let L := johansenCointegrationSelector r p m
  let R' := johansenLagSelectorWithIntercept R
  let L' := johansenCointegrationSelectorWithIntercept L
  let Caug := johansenInterceptAugmentedGram C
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
  let mask (j : Fin d) := drift && decide (j.val+1=d)
  obtain ⟨V,hV,hVcov,rho,hrho,hAlign⟩ :=
    johansen_align_whitened_innovation_drift hr Ap hAp Sigma₀ hCov (Apᵀ *ᵥ a.ofLp)
  obtain ⟨H,hH,hHtail,hHSigma,hHcov,hHA,hHArank⟩ :=
    johansen_trailing_innovation_recode hr.le A Ap hA hAp hOA V hV Sigma₀ hCov hVcov
  let HH := H*A
  let f : Fin d → Fin m := johansenTrailingIndex hr.le 0
  let e' (t : ℤ) (ω : Ω) := (Matrix.toEuclideanLin H).toContinuousLinearMap (e₀ t ω)
  let Sigma := seriesLagCovariance P e' 0
  have hSigma : Sigma = H*Sigma₀*Hᵀ := by
    rw [show Sigma = H*seriesLagCovariance P e₀ 0*Hᵀ from johansen_linear_lag_zero_covariance hM₀ H,
      adf_lagZeroCovariance_shift hM p]
  have hSigPD : Sigma.PosDef := hSigma.symm ▸ hHSigma
  have hSelectCov : Sigma.submatrix f f = 1 := hSigma.symm ▸ hHcov
  let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e' ((t.val:ℤ)+1) ω).ofLp j
  let Eraw (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e₀ ((t.val:ℤ)+1) ω).ofLp j
  have hErec (n : ℕ) (ω : Ω) : Eraw n ω*Hᵀ = E n ω := by
    funext i j
    change (∑ k, (e₀ ((i.val:ℤ)+1) ω).ofLp k*H j k) =
      (H *ᵥ (e₀ ((i.val:ℤ)+1) ω).ofLp) j
    change _ = ∑ k, H j k*(e₀ ((i.val:ℤ)+1) ω).ofLp k
    exact sum_congr rfl fun k _ => mul_comm ((e₀ ((i.val:ℤ)+1) ω).ofLp k) (H j k)
  have hHt : IsUnit Hᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hH
  obtain ⟨hMix,hGram,ν,hν,Q,J,hQ,hJ,hQA,hJL,hCore⟩ :=
    johansen_unrestricted_intercept_primitive_law (D:=UnitPath m) (ν₀:=ν₀) (s:=s)
      hr.le hM₀ W Apᵀ V H hHtail C seed hSeed (ae_of_all ν₀ fun _ => rfl) hRaw hMean hAffine
      .intercept rfl drift
  obtain ⟨hMix0,_,νn,hνn,Qn,Jn,hQn,hJn,_,_,hCore0⟩ :=
    johansen_unrestricted_intercept_primitive_law (D:=UnitPath m) (ν₀:=ν₀) (s:=s)
      hr.le hM₀ W Apᵀ V H hHtail C seed hSeed (ae_of_all ν₀ fun _ => rfl) hRaw hMean hAffine
      .intercept rfl false
  let _ : IsProbabilityMeasure ν := hν.probability
  let _ : IsProbabilityMeasure νn := hνn.probability
  let Q' (w : UnitPath m) := (Q w).submatrix f f
  let J' (w : UnitPath m) := (J w).submatrix f id
  let Q₀ (w : UnitPath m) := (Qn w).submatrix f f
  let J₀' (w : UnitPath m) := (Jn w).submatrix f id
  have hSelectQ (q : UnitPath m → Matrix (Fin m) (Fin m) ℝ) (hq : Measurable q) :
      Measurable (fun w => (q w).submatrix f f) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => by
      change Measurable (fun w => q w (f i) (f j))
      exact ((measurable_pi_apply (f j)).comp (measurable_pi_apply (f i))).comp hq
  have hSelectJ (j : UnitPath m → Matrix (Fin m) (Fin m) ℝ) (hj : Measurable j) :
      Measurable (fun w => (j w).submatrix f id) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k => by
      change Measurable (fun w => j w (f i) k)
      exact ((measurable_pi_apply k).comp (measurable_pi_apply (f i))).comp hj
  have hQ' : Measurable Q' := hSelectQ Q hQ.measurable
  have hJ' : Measurable J' := hSelectJ J hJ
  let D := Apᵀ*(1-∑ i,Gp i)
  let Walk (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    ((V*Apᵀ) *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j
  let Gc (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun t _ =>
    Real.sqrt (n:ℝ)*((t.val:ℝ)/(n:ℝ)-1/2)
  let Xc (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    Walk n ω t j-(n:ℝ)⁻¹*∑ i : Fin n,Walk n ω i j
  let Xg (b : Bool) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    let w := selectPathCoordinates f (normalizedPartialSumPath e' n ω)
    Real.sqrt (n:ℝ)*johansenLimitRegressor .intercept b w (unitTimeGrid n t.castSucc,j)
  have hGrid (b : Bool) (n : ℕ) (ω : Ω) :
      Xg b n ω = fun t j => if b && decide (j.val+1=d) then Gc n t 0 else Xc n ω t j := by
    funext t j
    have hj : j.val < m-r := j.isLt
    have h := johansen_intercept_grid_design hr.le (Nat.zero_lt_of_lt t.isLt) e₀ ω H
      (V*Apᵀ) hHtail .intercept rfl b t j
    rcases hcase : b && decide (j.val+1=m-r) with _|_
    · simpa only [Xg,Gc,Xc,hj,dite_true,JohansenDeterministic.shortColumns,JohansenDeterministic.longColumns,
        hcase,Bool.false_eq_true,ite_false,one_ne_zero,or_true,ite_true] using h
    · simpa only [Xg,Gc,Xc,hj,dite_true,JohansenDeterministic.shortColumns,JohansenDeterministic.longColumns,
        hcase,ite_true,Bool.true_eq_false,one_ne_zero,or_self,ite_false] using h
  have hGrid0 (n : ℕ) (ω : Ω) : Xg false n ω = Xc n ω := by
    rw [hGrid]
    funext t j
    simp
  let seed1 (w : UnitPath m) : JohansenMomentBlocks (s+1) d m := (((Caug,Q' w),(0,J' w)),Sigma)
  let seed0 (w : UnitPath m) : JohansenMomentBlocks (s+1) d m := (((Caug,Q₀ w),(0,J₀' w)),Sigma)
  have hSeed1 : Measurable seed1 :=
    ((measurable_const.prodMk hQ').prodMk (measurable_const.prodMk hJ')).prodMk measurable_const
  have hSeed0 : Measurable seed0 :=
    ((measurable_const.prodMk (hSelectQ Qn hQn.measurable)).prodMk
      (measurable_const.prodMk (hSelectJ Jn hJn))).prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map seed1) :=
    (Measure.isProbabilityMeasure_map_iff hSeed1.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (νn.map seed0) :=
    (Measure.isProbabilityMeasure_map_iff hSeed0.aemeasurable).mpr inferInstance
  let κ (n : ℕ) := (rho*Real.sqrt (n:ℝ))⁻¹
  have hκ : Tendsto κ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_const_mul_atTop_of_pos hrho).mpr
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  let Xm (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j => if mask j then Xc n ω t j else 0
  let X (n : ℕ) (ω : Ω) := Xg drift n ω+κ n • Xm n ω
  have hGridEq : Xg false = Xc := funext fun n => funext (hGrid0 n)
  have hCore0' : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W' n ω) (Xc n ω)).1) (νn.map seed0) := by
    have h : WeakConvergesOuter (fun _ => P)
        (fun n ω => (johansenRawSampleMoments (E n ω) (W' n ω) (Xg false n ω)).1) (νn.map seed0) := hCore0
    rw [hGridEq] at h
    exact h
  have hMix0' (i : Fin d) (j : Fin (s+1)) :
      ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((Xc n ω)ᵀ*W' n ω)) i j) := by
    have h : ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((Xg false n ω)ᵀ*W' n ω)) i j) := hMix0 i j
    rw [hGridEq] at h
    exact h
  obtain ⟨hMix',hCore'⟩ := johansen_masked_drift_component_law (ν:=ν.map seed1) (ν₀:=νn.map seed0)
    E W' (Xg drift) Xc mask κ hκ hCore hCore0' hMix hMix0'
  have hDrift : (V*D) *ᵥ (-w).ofLp = fun j => if mask j then rho else 0 := by
    have hw := (hD rfl).1
    change D *ᵥ w.ofLp = _ at hw
    rw [WithLp.ofLp_neg,← Matrix.mulVec_mulVec,Matrix.mulVec_neg,hw,neg_neg]
    exact hAlign
  have hStationary : Bᵀ *ᵥ (-w).ofLp = 0 := by
    have h : (A*Bᵀ) *ᵥ w.ofLp = 0 := by
      have h := congrArg (WithLp.ofLp (p:=2)) hLoad
      simpa only [Matrix.ofLp_toEuclideanCLM,WithLp.ofLp_zero] using h
    have hzero : Bᵀ *ᵥ w.ofLp = 0 := by
      apply (Ch07.matrix_rank_eq_iff_injective_mulVec A).mp hA
      rw [Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
    rw [WithLp.ofLp_neg,Matrix.mulVec_neg,hzero,neg_zero]
  let K (n : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => if mask i then κ n else 1)
  let S (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ := fun t j =>
    (Bᵀ *ᵥ (Y₀ ((t.val:ℤ)+p) ω).ofLp) j
  let Xobs (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    (((K n*V)*D) *ᵥ (Y₀ ((t.val:ℤ)+p) ω).ofLp) j
  let Clock (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun t _ => (((t.val:ℤ)+p : ℤ):ℝ)
  let Uraw (n : ℕ) (ω : Ω) := johansenResponse n p (fun t => Y₀ t ω)
  let U (n : ℕ) (ω : Ω) := Uraw n ω*Hᵀ
  let Zs (n : ℕ) (ω : Ω) := johansenShortDesign n p .intercept (fun t => Y₀ t ω)
  let Zh (n : ℕ) (ω : Ω) := johansenShortDesign n p .intercept (fun t => Z t ω)
  let Zr (n : ℕ) (ω : Ω) := W' n ω*R'
  let M (n : ℕ) (ω : Ω) := johansenResidualizer (Zr n ω)
  have hSR (n : ℕ) (ω : Ω) := johansen_intercept_stack_selectors (W n ω) R L
  have hSsel (n : ℕ) (ω : Ω) : W' n ω*L' =
      (fun t j => (Bᵀ *ᵥ (Z ((t.val:ℤ)+p) ω).ofLp) j : Matrix (Fin n) (Fin r) ℝ) :=
    (hSR n ω).2.trans (johansen_none_actual_selectors (n:=n) (p:=p) Z B ω).1
  let jZ : Fin (p*m+1) ≃ ((Fin p × Fin m) ⊕ Fin JohansenDeterministic.intercept.shortColumns) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (finCongr rfl))
  have hShortEq (n : ℕ) (ω : Ω) : (Zh n ω).submatrix id jZ = Zr n ω := by
    rw [show Zr n ω = johansenStationaryStackWithIntercept (W n ω*R) from (hSR n ω).1]
    rw [(johansen_none_actual_selectors (n:=n) (p:=p) Z B ω).2]
    exact johansen_intercept_short_design_reindex .intercept rfl (fun t => Z t ω)
  have hMh (n : ℕ) (ω : Ω) : M n ω = johansenResidualizer (Zh n ω) := by
    rw [show M n ω=johansenResidualizer (Zr n ω) from rfl,← hShortEq n ω,johansen_short_reindex_residualizer]
  have hMZ (n : ℕ) (ω : Ω) : M n ω = johansenResidualizer (Zs n ω) := by
    rw [hMh]
    exact (johansen_affine_short_residualizer .intercept (by decide) (fun t => Z t ω) (-v) (-w)).symm
  obtain ⟨hRPD,hCPD⟩ := johansen_stationary_stack_selected_grams (r:=r) (p:=p) (m:=m) C hC
  obtain ⟨hRPD',hSchur⟩ := johansen_augmented_stationary_schur C R L hRPD.isUnit
  let C' := Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)
  have hCL : L'ᵀ*Caug*L'-(L'ᵀ*Caug*R')*(R'ᵀ*Caug*R')⁻¹*(R'ᵀ*Caug*L') = C' := hSchur
  have hZg : TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((Zr n ω)ᵀ*Zr n ω))
      atTop (fun _ => R'ᵀ*Caug*R') := by
    let F (U : Matrix (Fin (s+1)) (Fin (s+1)) ℝ) := R'ᵀ*U*R'
    have hF : Continuous F :=
      ((continuous_const (y:=R'ᵀ)).matrix_mul continuous_id).matrix_mul continuous_const
    simpa only [F,Zr,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] using
      tendstoInMeasure_comp_continuousAt_const (h:=F) hF.continuousAt hGram
  have hBad := johansen_gram_singular_prob_zero_of_inMeasure Zr (R'ᵀ*Caug*R') hRPD' hZg
  have hWMeas (n : ℕ) : Measurable (W n) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    rcases hj : (johansenStationaryIndex r p m).symm j with k|⟨k,l⟩
    · simpa only [W,johansenObservedStationaryStack,hj,Sum.elim_inl] using
        johansen_measurable_projected_level Bᵀ (hZ ((i.val:ℤ)+p)) k
    · simp only [W,johansenObservedStationaryStack,hj,Sum.elim_inr,johansenLagDesign]
      let f (ω : Ω) := Z ((i.val:ℤ)+p-k.val) ω-Z ((i.val:ℤ)+p-k.val-1) ω
      have hf : Measurable f := (hZ _).sub (hZ _)
      change Measurable ((EuclideanSpace.proj (𝕜:=ℝ) l) ∘ f)
      exact (EuclideanSpace.proj (𝕜:=ℝ) l).continuous.measurable.comp hf
  have hW'Meas (n : ℕ) : Measurable (W' n) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    rcases hj : (finSumFinEquiv.symm : Fin (s+1) ≃ Fin s ⊕ Fin 1) j with k|k
    · simp only [W',johansenStationaryStackWithIntercept,Matrix.submatrix_apply,id_eq,hj]
      let get (b : Matrix (Fin n) (Fin s) ℝ) := b i k
      change Measurable (get ∘ W n)
      exact ((measurable_pi_apply k).comp (measurable_pi_apply i)).comp (hWMeas n)
    · simp only [W',johansenStationaryStackWithIntercept,Matrix.submatrix_apply,id_eq,hj]
      exact measurable_const
  have hZMeas (n : ℕ) : Measurable (Zr n) :=
    (continuous_id.matrix_mul continuous_const).measurable.comp (hW'Meas n)
  have hEMeas (n : ℕ) : Measurable (E n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      johansen_measurable_projected_level H (hM₀.measurable _) j
  have hWalk (n : ℕ) (i : Fin n) (j : Fin d) : Measurable (fun ω => Walk n ω i j) :=
    johansen_measurable_projected_level (V*Apᵀ)
      (Finset.measurable_fun_sum _ fun k _ => hM₀.measurable _) j
  have hXcMeas (n : ℕ) (t : Fin n) (j : Fin d) : Measurable (fun ω => Xc n ω t j) :=
    (hWalk n t j).sub ((Finset.measurable_fun_sum _ (fun i _ => hWalk n i j)).const_mul _)
  have hXMeas (n : ℕ) : Measurable (X n) := by
    refine Measurable.of_eval fun t => Measurable.of_eval fun j => ?_
    have hForm (ω : Ω) : X n ω t j =
        (if mask j then Gc n t 0 else Xc n ω t j)+κ n*(if mask j then Xc n ω t j else 0) := by
      change (Xg drift n ω+κ n • Xm n ω) t j = _
      rw [hGrid]
      rfl
    by_cases hj : mask j = true
    · have h : ∀ ω, X n ω t j = Gc n t 0+κ n*Xc n ω t j := by
        intro ω
        rw [hForm]
        simp only [hj,ite_true]
      rw [show (fun ω => X n ω t j) = (fun ω => Gc n t 0+κ n*Xc n ω t j) from funext h]
      exact ((hXcMeas n t j).const_mul (κ n)).const_add (Gc n t 0)
    · have h : ∀ ω, X n ω t j = Xc n ω t j := by
        intro ω
        rw [hForm]
        simp [hj]
      rw [show (fun ω => X n ω t j) = (fun ω => Xc n ω t j) from funext h]
      exact hXcMeas n t j
  have hMCore (n : ℕ) : Measurable (fun ω => (johansenRawSampleMoments (E n ω) (W' n ω) (X n ω)).1) :=
    measurable_fst.comp (johansen_measurable_raw_sample_moments (hEMeas n) (hW'Meas n) (hXMeas n))
  have hCPD' : (L'ᵀ*Caug*L'-(L'ᵀ*Caug*R')*(R'ᵀ*Caug*R')⁻¹*(R'ᵀ*Caug*L')).PosDef :=
    hCL.symm ▸ hCPD
  have hFinal := johansen_joint_normalized_core_from_tight_mixed_of_nonsingular_limit
    E W' X R' L' HH Caug hRPD' hCPD'.isUnit Sigma Q' J' hQ' hJ' hMCore hCore' hMix'
  let a₀ (n : ℕ) (ω : Ω) := W' n ω*L'*HHᵀ+E n ω
  let seedFinal (z : UnitPath m) : JohansenMomentBlocks r d m :=
    (((C',Q' z),(C'*HHᵀ,J' z)),Sigma+HH*C'*HHᵀ)
  let moment (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments (Zs n ω) (U n ω) (S n ω) (Xobs n ω)
  have hFL : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenResidualizedSampleMoments (Zr n ω) (a₀ n ω) (W' n ω*L') (X n ω))
      (ν.map seedFinal) := by simpa only [a₀,seedFinal,Zr,hCL] using hFinal
  have hMom : WeakConvergesOuter (fun _ => P) moment (ν.map seedFinal) := by
    refine johansen_weak_agree_outside_vanishing_events hFL
      (fun n => {ω | ¬ IsUnit ((Zr n ω)ᵀ*Zr n ω)}) hBad ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [hRec] with ω hw hGood
    have hZh : IsUnit ((Zh n ω)ᵀ*Zh n ω) := by
      have he : Zr n ω=(Zh n ω).submatrix id jZ := (hShortEq n ω).symm
      have hG : (Zr n ω)ᵀ*Zr n ω = ((Zh n ω)ᵀ*Zh n ω).submatrix jZ jZ := by
        rw [he,show ((Zh n ω).submatrix id jZ)ᵀ=(Zh n ω)ᵀ.submatrix jZ id from rfl]
        exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
      exact (Matrix.isUnit_submatrix_equiv _ _).mp (hG ▸ not_not.mp hGood)
    obtain ⟨hWalkE,hResp⟩ := johansen_intercept_observed_geometry Z e A B Ap Gp V
      .intercept (by decide) hOA ω hw hZh
    have hS₀ : S n ω = (fun t j => (Bᵀ *ᵥ (Y₁ ((t.val:ℤ)+p) ω).ofLp) j : Matrix (Fin n) (Fin r) ℝ) := by
      funext t j
      simp only [S,Y₀,Y₁,WithLp.ofLp_add,WithLp.ofLp_smul,Matrix.mulVec_add,Matrix.mulVec_smul,
        hStationary,smul_zero,add_zero]
    have hSproj : M n ω*S n ω=M n ω*(W' n ω*L') := by
      rw [hMh,hSsel,hS₀]
      exact johansen_projected_level_shift (p:=p) (by decide) (fun t => Z t ω) (-v) Bᵀ hZh
    let Xlev : Matrix (Fin n) (Fin d) ℝ := fun t j => ((V*D) *ᵥ (Z ((t.val:ℤ)+p) ω).ofLp) j
    let u := (V*D) *ᵥ (-v).ofLp
    let Drift := Matrix.vecMulVec (fun t => Clock n t 0) (fun j => if mask j then rho else 0)
    have hXr : Xobs n ω = (Xlev+Matrix.vecMulVec (1 : Fin n → ℝ) u+Drift)*K n := by
      funext t j
      change (((K n*V)*D) *ᵥ (Y₀ ((t.val:ℤ)+p) ω).ofLp) j =
        ((Xlev+Matrix.vecMulVec (1 : Fin n → ℝ) u+Drift)*K n) t j
      rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec]
      simp only [K,Matrix.mulVec_diagonal,Matrix.mul_diagonal,Y₀,WithLp.ofLp_add,WithLp.ofLp_smul,
        Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        hDrift,Matrix.add_apply,Matrix.vecMulVec_apply,Drift]
      let c := if mask j then κ n else 1
      let x := Clock n t 0*(if mask j then rho else 0)
      change c*(Xlev t j+u j+x) = (Xlev t j+1*u j+x)*c
      rw [one_mul]
      exact mul_comm _ _
    have hClock : M n ω*Gc n = (Real.sqrt (n:ℝ)/(n:ℝ)) • (M n ω*Clock n) := by
      rw [hMh]
      exact johansen_short_centered_grid_clock .intercept (by decide) (fun t => Z t ω) hZh
    have hXproj : M n ω*Xobs n ω = M n ω*X n ω := by
      have hWalk' : M n ω*Xlev=M n ω*Xc n ω := by
        rw [hMh]
        exact hWalkE
      have hOffset : M n ω*Matrix.vecMulVec (1 : Fin n → ℝ) u = 0 := by
        rw [hMh]
        exact johansen_short_intercept_annihilates (by decide) (fun t => Z t ω) hZh u
      have hProj := johansen_aligned_projected_drift hn (M n ω) Xlev (Xc n ω) hWalk'
        mask rho hrho.ne' (Clock n) (Gc n) hClock u hOffset
      rw [hXr,show X n ω = Xg drift n ω+κ n • Xm n ω from rfl,hGrid]
      exact hProj
    have hUproj : M n ω*U n ω=M n ω*a₀ n ω := by
      have h := johansen_affine_short_projected_response .intercept (by decide)
        (fun t => Z t ω) (-v) (-w) hZh
      change johansenResidualizer (Zs n ω)*Uraw n ω =
        johansenResidualizer (Zh n ω)*johansenResponse n p (fun t => Z t ω) at h
      let U₁ := johansenResponse n p (fun t => Z t ω)
      let M₁ := johansenResidualizer (Zh n ω)
      have hR : M₁*U₁ = (M₁*(W' n ω*L'))*Aᵀ+M₁*Eraw n ω := by
        rw [hSsel]
        simpa only [Eraw,e₀,add_comm (p:ℤ) 1,add_assoc] using hResp
      rw [← hMZ,← hMh] at h
      rw [show U n ω = Uraw n ω*Hᵀ from rfl,← Matrix.mul_assoc,h,hMh,hR]
      simp only [a₀,HH,Matrix.transpose_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,hErec,M₁]
    dsimp only [moment,johansenResidualizedSampleMoments]
    rw [← show M n ω = johansenResidualizer (Zr n ω) from rfl,← hMZ,hSproj,hXproj,hUproj]
  have hSMeas (n : ℕ) : Measurable (S n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => johansen_measurable_projected_level Bᵀ (hY₀ _) j
  have hUMeas (n : ℕ) : Measurable (U n) := by
    apply (continuous_id.matrix_mul continuous_const).measurable.comp
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp ((hY₀ _).sub (hY₀ _))
  have hObsMeas (n : ℕ) : Measurable (Xobs n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      johansen_measurable_projected_level ((K n*V)*D) (hY₀ _) j
  have hMM (n : ℕ) : Measurable (moment n) := by
    have h := johansen_measurable_residualized_sample_moments (hZMeas n) (hUMeas n) (hSMeas n) (hObsMeas n)
    convert h using 1
    funext ω
    simp only [moment,johansenResidualizedSampleMoments,← hMZ,M]
  let Long (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ :=
    johansenLongDesign n p .intercept (fun t => Y₀ t ω)
  have hSplit : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ∃ C : Matrix (Fin m) (Fin m) ℝ, IsUnit C ∧
        (Long n ω*C).submatrix id (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr.le))) =
          Matrix.fromCols (S n ω) (Xobs n ω) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply ae_of_all
    intro ω
    have hκn : κ n ≠ 0 := inv_ne_zero (mul_ne_zero hrho.ne' (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne')
    have hKn : IsUnit (K n) := by
      apply Matrix.isUnit_diagonal.mpr
      apply Pi.isUnit_iff.mpr
      intro j
      change IsUnit (if mask j = true then κ n else (1:ℝ))
      by_cases hj : mask j = true
      · rw [ite_eq_left hj]
        exact hκn.isUnit
      · rw [ite_eq_right hj]
        exact isUnit_one
    obtain ⟨C₂,hC₂,hEq⟩ := johansen_observed_scaled_split_recode (n:=n) (p:=p) hr.le .intercept
      (fun t => Y₀ t ω) B Ap Bp (1-∑ i,Gp i) hB hOB hNonI2 (K n*V) (hKn.mul hV) 1 one_ne_zero
    let C₂' : Matrix (Fin m) (Fin m) ℝ := C₂
    have hU₂ : IsUnit C₂' := hC₂
    let e₀ : Fin JohansenDeterministic.intercept.longColumns → Fin (m+JohansenDeterministic.intercept.longColumns) :=
      Fin.natAdd m
    let D₀ : Matrix (Fin n) (Fin 0) ℝ := (johansenLongDesign n p .intercept (fun t => Y₀ t ω)).submatrix id e₀
    refine ⟨C₂',hU₂,?_⟩
    let eq : (Fin r ⊕ Fin d) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr.le))
    have hh : (Long n ω*C₂').submatrix id eq =
        Matrix.fromCols (S n ω) ((Matrix.fromCols (Xobs n ω) ((1:ℝ) • D₀)).submatrix id finSumFinEquiv.symm) := hEq
    change (Long n ω*C₂').submatrix id eq = _
    rw [hh]
    congr 1
    funext t j
    let e : (Fin d ⊕ Fin 0) ≃ Fin d := finSumFinEquiv
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl j =>
      change (Matrix.fromCols (Xobs n ω) ((1:ℝ) • D₀)) t
        (e.symm (e (Sum.inl j))) = Xobs n ω t (e (Sum.inl j))
      rw [e.symm_apply_apply]
      rfl
    | inr j => exact j.elim0
  exact johansen_standardized_observed_trace hr.le .intercept drift Y₀ S Xobs lam hFit₀ Hᵀ hHt hSplit
    Sigma hSigPD HH hHArank hHA hSelectCov C' hCPD hν Q J hQ.measurable hJ hQA hJL hMM hMom

end Hansen_METRICS.Ch16
