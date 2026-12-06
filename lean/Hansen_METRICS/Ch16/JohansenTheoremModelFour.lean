import Hansen_METRICS.Ch16.JohansenAffineObservedHomogeneous
import Hansen_METRICS.Ch16.JohansenObservedCausalLaw
import Hansen_METRICS.Ch16.JohansenUnrestrictedInterceptPrimitive
import Hansen_METRICS.Ch16.JohansenAugmentedStationarySchur
import Hansen_METRICS.Ch16.JohansenInterceptObservedGeometry
import Hansen_METRICS.Ch16.JohansenCenteredClock
import Hansen_METRICS.Ch16.JohansenRestrictedTrendRawRecoding
import Hansen_METRICS.Ch16.JohansenObservedScaledSplit
import Hansen_METRICS.Ch16.JohansenDeterministicCoreAssemblyExtended
import Hansen_METRICS.Ch16.JohansenGramNonsingularProbability
import Hansen_METRICS.Ch16.JohansenStandardizedObservedTrace
import Hansen_METRICS.Ch16.JohansenInnovationRecoding
import Hansen_METRICS.Ch16.JohansenSampleMomentMeasurability

/-! The original observed Johansen trace statistic with a restricted trend. -/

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
/-- ECON Theorem 16.22. The original restricted-trend likelihood
trace converges to the Brownian trace with the centered clock. -/
theorem johansen_theorem_16_22_restrictedTrend {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r < m)
    (Y e : VectorSeries Ω m) (Y₂ E₂ : ℤ → TimeSeriesL2 P m)
    (hY₂ : ∀ t, Y₂ t =ᵐ[P] Y t) (hE₂ : ∀ t, E₂ t =ᵐ[P] e t)
    (F : Filtration ℤ mΩ) (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (a b : EuclideanSpace ℝ (Fin m)) (hb : b.ofLp ∈ Set.range A.mulVec)
    (hModel : ∀ t : ℤ, Y₂ t-Y₂ (t-1) =
      woldApply (A*Bᵀ) (Y₂ (t-1)) + constantTimeSeriesL2 P (a+(t:ℝ) • b) + E₂ t +
        ∑ i : Fin p, woldApply (Gp i) (Y₂ (t-i.val-1)-Y₂ (t-i.val-2)))
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B
      (fun i => if hi : i < p then Gp ⟨i,hi⟩ else 0)))
    (hNonI2 : IsUnit (Apᵀ*(1-∑ i,Gp i)*Bp))
    (lam : ℕ → Ω → Fin (m+1) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
        let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
          johansenSamplePencil n p .restrictedTrend (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω))) (drift : Bool) :
    ∃ ρ : Measure (UnitPath (m-r)), IsVectorBrownianPathLaw 1 ρ ∧
      ∃ K : UnitPath (m-r) → Matrix (Fin (m-r+1)) (Fin (m-r)) ℝ,
        Measurable K ∧
        TendstoInMeasure ρ (fun n w => unitForwardSum n (johansenLimitRegressor .restrictedTrend drift w) w)
          atTop K ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin (m+1),
            if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
          (ρ.map (fun w => let x : UnitPath (m-r+1) := johansenLimitRegressor .restrictedTrend drift w
            ((K w)ᵀ*(unitPathCrossMoment x x)⁻¹*K w).trace)) := by
  let d := m-r
  let s := r+p*m
  let Sigma₀ := seriesLagCovariance P e 0
  obtain ⟨v,w,Z,hZ,hMatch,_,_,hZ₂,hRecL₂,hRec⟩ :=
    johansen_affine_observed_homogeneous hr.le Y e Y₂ E₂ hY₂ hE₂ A B Ap Bp Gp
      hA hB hAp hOA hOB hNonI2 a b hb hModel
  let Z₂ (t : ℤ) := Y₂ t+constantTimeSeriesL2 P (v+(t:ℝ) • w)
  let Y₀ (t : ℤ) (ω : Ω) := Z t ω+(-v)+(t:ℝ) • (-w)
  let Y₁ (t : ℤ) (ω : Ω) := Z t ω+(-v)
  have hY₀ (t : ℤ) : Measurable (Y₀ t) := ((hZ t).add measurable_const).add measurable_const
  have hY₁ (t : ℤ) : Measurable (Y₁ t) := (hZ t).add measurable_const
  have hYeq : ∀ᵐ ω ∂P, ∀ t, Y₀ t ω=Y t ω := by
    filter_upwards [hMatch] with ω hw
    intro t
    simp only [Y₀,hw t,smul_neg]
    abel
  have hYshift (ω : Ω) : (fun t => Y₀ t ω+(t:ℝ) • w) = fun t => Y₁ t ω := by
    funext t
    simp only [Y₀,Y₁,smul_neg]
    abel
  have hFit₀ : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
        let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
          johansenSamplePencil n p .restrictedTrend (fun t => Y₀ t ω)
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
  obtain ⟨V,hV,hVcov⟩ := johansen_exists_trailing_innovation_whitener Ap hAp Sigma₀ hCov
  obtain ⟨H,hH,hHtail,hHSigma,hHcov,hHA,hHArank⟩ :=
    johansen_trailing_innovation_recode hr.le A Ap hA hAp hOA V hV Sigma₀ hCov hVcov
  let HH := H*A
  let f : Fin d → Fin m := johansenTrailingIndex hr.le 0
  let g : Fin (d+1) → Fin (m+1) := johansenTrailingIndex hr.le 1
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
      .restrictedTrend rfl drift
  let _ : IsProbabilityMeasure ν := hν.probability
  let Q' (w : UnitPath m) := (Q w).submatrix g g
  let J' (w : UnitPath m) := (J w).submatrix g id
  have hQ' : Measurable Q' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => Q w (g i) (g j))
    exact ((measurable_pi_apply (g j)).comp (measurable_pi_apply (g i))).comp hQ.measurable
  have hJ' : Measurable J' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => J w (g i) j)
    exact ((measurable_pi_apply j).comp (measurable_pi_apply (g i))).comp hJ
  let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+1)) ℝ := fun t j =>
    let w := selectPathCoordinates f (normalizedPartialSumPath e' n ω)
    Real.sqrt (n:ℝ)*johansenLimitRegressor .restrictedTrend drift w (unitTimeGrid n t.castSucc,j)
  let D := Apᵀ*(1-∑ i,Gp i)
  let Walk (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    ((V*Apᵀ) *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j
  let Gc (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun t _ =>
    Real.sqrt (n:ℝ)*((t.val:ℝ)/(n:ℝ)-1/2)
  let Xc (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    Walk n ω t j-(n:ℝ)⁻¹*∑ i : Fin n,Walk n ω i j
  let g₁ : (Fin d ⊕ Fin 1) ≃ Fin (d+1) := finSumFinEquiv
  have hX (n : ℕ) (ω : Ω) : X n ω=(Matrix.fromCols (Xc n ω) (Gc n)).submatrix id g₁.symm := by
    funext t j
    obtain ⟨j,rfl⟩ := g₁.surjective j
    have h (j : Fin (d+1)) := johansen_intercept_grid_design hr.le (Nat.zero_lt_of_lt t.isLt) e₀ ω H
      (V*Apᵀ) hHtail .restrictedTrend rfl drift t j
    cases j with
    | inl j =>
      have hj : (g₁ (Sum.inl j)).val < m-r := j.isLt
      change X n ω t (g₁ (Sum.inl j)) = (Matrix.fromCols (Xc n ω) (Gc n)) t (g₁.symm (g₁ (Sum.inl j)))
      rw [g₁.symm_apply_apply]
      change X n ω t (g₁ (Sum.inl j)) = Xc n ω t j
      let k : Fin d := ⟨(g₁ (Sum.inl j)).val,hj⟩
      have hk : k = j := Fin.ext rfl
      have hEntry : X n ω t (g₁ (Sum.inl j)) = Xc n ω t k := by
        simpa only [X,Xc,Walk,k,f,e',hj,dite_true,JohansenDeterministic.shortColumns,JohansenDeterministic.longColumns,
          true_or,ite_true] using h (g₁ (Sum.inl j))
      exact hEntry.trans (congrArg (Xc n ω t) hk)
    | inr j =>
      have hj : ¬ (g₁ (Sum.inr j)).val < m-r := by change ¬ d+j.val < d; omega
      change X n ω t (g₁ (Sum.inr j)) = (Matrix.fromCols (Xc n ω) (Gc n)) t (g₁.symm (g₁ (Sum.inr j)))
      rw [g₁.symm_apply_apply]
      change X n ω t (g₁ (Sum.inr j)) = Gc n t j
      simpa only [hj,dite_false] using h (g₁ (Sum.inr j))
  let S (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ := fun t j =>
    (Bᵀ *ᵥ (Y₁ ((t.val:ℤ)+p) ω).ofLp) j
  let Xlev (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    ((V*D) *ᵥ (Y₁ ((t.val:ℤ)+p) ω).ofLp) j
  let α (n : ℕ) := Real.sqrt (n:ℝ)/(n:ℝ)
  let Clock (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun t _ => (((t.val:ℤ)+p : ℤ):ℝ)
  let Xobs (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+1)) ℝ :=
    (Matrix.fromCols (Xlev n ω) (α n • Clock n)).submatrix id g₁.symm
  let Uraw (n : ℕ) (ω : Ω) := johansenResponse n p (fun t => Y₀ t ω)
  let U (n : ℕ) (ω : Ω) := Uraw n ω*Hᵀ
  let Zs (n : ℕ) (ω : Ω) := johansenShortDesign n p .restrictedTrend (fun t => Y₀ t ω)
  let Zh (n : ℕ) (ω : Ω) := johansenShortDesign n p .restrictedTrend (fun t => Z t ω)
  let Zr (n : ℕ) (ω : Ω) := W' n ω*R'
  let M (n : ℕ) (ω : Ω) := johansenResidualizer (Zr n ω)
  have hSR (n : ℕ) (ω : Ω) := johansen_intercept_stack_selectors (W n ω) R L
  have hSsel (n : ℕ) (ω : Ω) : W' n ω*L' =
      (fun t j => (Bᵀ *ᵥ (Z ((t.val:ℤ)+p) ω).ofLp) j : Matrix (Fin n) (Fin r) ℝ) :=
    (hSR n ω).2.trans (johansen_none_actual_selectors (n:=n) (p:=p) Z B ω).1
  let jZ : Fin (p*m+1) ≃ ((Fin p × Fin m) ⊕ Fin JohansenDeterministic.restrictedTrend.shortColumns) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (finCongr rfl))
  have hShortEq (n : ℕ) (ω : Ω) : (Zh n ω).submatrix id jZ = Zr n ω := by
    rw [show Zr n ω = johansenStationaryStackWithIntercept (W n ω*R) from (hSR n ω).1]
    rw [(johansen_none_actual_selectors (n:=n) (p:=p) Z B ω).2]
    exact johansen_intercept_short_design_reindex .restrictedTrend rfl (fun t => Z t ω)
  have hMh (n : ℕ) (ω : Ω) : M n ω = johansenResidualizer (Zh n ω) := by
    rw [show M n ω=johansenResidualizer (Zr n ω) from rfl,← hShortEq n ω,johansen_short_reindex_residualizer]
  have hMZ (n : ℕ) (ω : Ω) : M n ω = johansenResidualizer (Zs n ω) := by
    rw [hMh]
    exact (johansen_affine_short_residualizer .restrictedTrend (by decide) (fun t => Z t ω) (-v) (-w)).symm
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
  have hXMeas (n : ℕ) : Measurable (X n) := by
    rw [show X n = fun ω => (Matrix.fromCols (Xc n ω) (Gc n)).submatrix id g₁.symm from funext (hX n)]
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    rcases hj : g₁.symm j with k|k
    · simp only [Matrix.submatrix_apply,id_eq,hj]
      change Measurable (fun ω => Walk n ω i k-(n:ℝ)⁻¹*∑ t : Fin n,Walk n ω t k)
      exact (hWalk n i k).sub ((Finset.measurable_fun_sum _ (fun t _ => hWalk n t k)).const_mul _)
    · simp only [Matrix.submatrix_apply,id_eq,hj]
      exact measurable_const
  have hMCore (n : ℕ) : Measurable (fun ω => (johansenRawSampleMoments (E n ω) (W' n ω) (X n ω)).1) :=
    measurable_fst.comp (johansen_measurable_raw_sample_moments (hEMeas n) (hW'Meas n) (hXMeas n))
  have hCPD' : (L'ᵀ*Caug*L'-(L'ᵀ*Caug*R')*(R'ᵀ*Caug*R')⁻¹*(R'ᵀ*Caug*L')).PosDef :=
    hCL.symm ▸ hCPD
  have hFinal := johansen_joint_normalized_core_from_tight_mixed_of_nonsingular_limit
    E W' X R' L' HH Caug hRPD' hCPD'.isUnit Sigma Q' J' hQ' hJ' hMCore hCore hMix
  let a₀ (n : ℕ) (ω : Ω) := W' n ω*L'*HHᵀ+E n ω
  let seedFinal (z : UnitPath m) : JohansenMomentBlocks r (d+1) m :=
    (((C',Q' z),(C'*HHᵀ,J' z)),Sigma+HH*C'*HHᵀ)
  let moment (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments (Zs n ω) (U n ω) (S n ω) (Xobs n ω)
  have hFL : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenResidualizedSampleMoments (Zr n ω) (a₀ n ω) (W' n ω*L') (X n ω))
      (ν.map seedFinal) := by simpa only [a₀,seedFinal,Zr,hCL] using hFinal
  have hMom : WeakConvergesOuter (fun _ => P) moment (ν.map seedFinal) := by
    refine johansen_weak_agree_outside_vanishing_events hFL
      (fun n => {ω | ¬ IsUnit ((Zr n ω)ᵀ*Zr n ω)}) hBad ?_
    apply Eventually.of_forall
    intro n
    filter_upwards [hRec] with ω hw hGood
    have hZh : IsUnit ((Zh n ω)ᵀ*Zh n ω) := by
      have he : Zr n ω=(Zh n ω).submatrix id jZ := (hShortEq n ω).symm
      have hG : (Zr n ω)ᵀ*Zr n ω = ((Zh n ω)ᵀ*Zh n ω).submatrix jZ jZ := by
        rw [he,show ((Zh n ω).submatrix id jZ)ᵀ=(Zh n ω)ᵀ.submatrix jZ id from rfl]
        exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
      exact (Matrix.isUnit_submatrix_equiv _ _).mp (hG ▸ not_not.mp hGood)
    obtain ⟨hWalkE,hResp⟩ := johansen_intercept_observed_geometry Z e A B Ap Gp V
      .restrictedTrend (by decide) hOA ω hw hZh
    have hSproj : M n ω*S n ω=M n ω*(W' n ω*L') := by
      rw [hMh,hSsel]
      exact johansen_projected_level_shift (p:=p) (by decide) (fun t => Z t ω) (-v) Bᵀ hZh
    have hXlev : M n ω*Xlev n ω = M n ω*Xc n ω := by
      rw [hMh]
      exact (johansen_projected_level_shift (p:=p) (by decide) (fun t => Z t ω) (-v) (V*D) hZh).trans hWalkE
    have hClock : M n ω*Gc n = M n ω*(α n • Clock n) := by
      rw [hMh,Matrix.mul_smul]
      exact johansen_short_centered_grid_clock .restrictedTrend (by decide) (fun t => Z t ω) hZh
    have hXproj : M n ω*Xobs n ω = M n ω*X n ω := by
      have hMul (C : Matrix (Fin n) (Fin d ⊕ Fin 1) ℝ) :
          M n ω*(C.submatrix id g₁.symm) = (M n ω*C).submatrix id g₁.symm := by
        funext i j
        rfl
      rw [hX]
      change M n ω*((Matrix.fromCols (Xlev n ω) (α n • Clock n)).submatrix id g₁.symm) = _
      rw [hMul,hMul,Matrix.mul_fromCols,Matrix.mul_fromCols,hXlev,hClock]
    have hUproj : M n ω*U n ω=M n ω*a₀ n ω := by
      have h := johansen_affine_short_projected_response .restrictedTrend (by decide)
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
    Measurable.of_eval fun i => Measurable.of_eval fun j => johansen_measurable_projected_level Bᵀ (hY₁ _) j
  have hUMeas (n : ℕ) : Measurable (U n) := by
    apply (continuous_id.matrix_mul continuous_const).measurable.comp
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp ((hY₀ _).sub (hY₀ _))
  have hObsMeas (n : ℕ) : Measurable (Xobs n) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    rcases hj : g₁.symm j with k|k
    · simp only [Xobs,Matrix.submatrix_apply,id_eq,hj]
      change Measurable (fun ω => ((V*D) *ᵥ (Y₁ ((i.val:ℤ)+p) ω).ofLp) k)
      exact johansen_measurable_projected_level (V*D) (hY₁ _) k
    · simp only [Xobs,Matrix.submatrix_apply,id_eq,hj]
      exact measurable_const
  have hMM (n : ℕ) : Measurable (moment n) := by
    have h := johansen_measurable_residualized_sample_moments (hZMeas n) (hUMeas n) (hSMeas n) (hObsMeas n)
    convert h using 1
    funext ω
    simp only [moment,johansenResidualizedSampleMoments,← hMZ,M]
  let Long (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m+1)) ℝ :=
    johansenLongDesign n p .restrictedTrend (fun t => Y₀ t ω)
  have hSplit : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ∃ C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, IsUnit C ∧
        (Long n ω*C).submatrix id
          (finSumFinEquiv.trans (finCongr (show r+(m-r+1)=m+1 by omega))) =
        Matrix.fromCols (S n ω) (Xobs n ω) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply ae_of_all
    intro ω
    obtain ⟨C₁,hC₁,u,hC₁eq,hu⟩ := johansen_restricted_trend_raw_affine_recode (n:=n) (p:=p)
      (fun t => Y₀ t ω) 0 w
    have hY₁shift : (fun t => Y₀ t ω+0+(t:ℝ) • w) = fun t => Y₁ t ω := by
      simpa only [add_zero] using hYshift ω
    let L₁ : Matrix (Fin n) (Fin (m+1)) ℝ := johansenLongDesign n p .restrictedTrend (fun t => Y₁ t ω)
    let Lshift : Matrix (Fin n) (Fin (m+1)) ℝ :=
      johansenLongDesign n p .restrictedTrend (fun t => Y₀ t ω+0+(t:ℝ) • w)
    have hL : L₁ = Lshift := congrArg
      (fun z : ℤ → EuclideanSpace ℝ (Fin m) => johansenLongDesign n p .restrictedTrend z) hY₁shift.symm
    have hC₁' : L₁*C₁ = Long n ω + Matrix.vecMulVec (1 : Fin n → ℝ) u := by
      rw [hL]
      exact hC₁eq
    have hC₁'' : L₁*C₁ = Long n ω := by
      let U : Matrix (Fin n) (Fin (m+1)) ℝ := Matrix.vecMulVec (1 : Fin n → ℝ) u
      have hU : U = 0 := by
        funext t j
        change (1:ℝ)*u j = 0
        rw [hu rfl,Pi.zero_apply,mul_zero]
      exact hC₁'.trans ((congrArg (fun U : Matrix (Fin n) (Fin (m+1)) ℝ => Long n ω+U) hU).trans (add_zero _))
    have hα : α n ≠ 0 := div_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
      (Nat.cast_ne_zero.mpr hn.ne')
    obtain ⟨C₂,hC₂,hC₂eq⟩ := johansen_observed_scaled_split_recode (n:=n) (p:=p) hr.le .restrictedTrend
      (fun t => Y₁ t ω) B Ap Bp (1-∑ i,Gp i) hB hOB hNonI2 V hV (α n) hα
    have hClock : (johansenLongDesign n p .restrictedTrend (fun t => Y₁ t ω)).submatrix id (Fin.natAdd m) = Clock n := by
      funext i j
      have hj : ¬ (Fin.natAdd m j).val < m := by change ¬ m+j.val < m; omega
      simp only [Matrix.submatrix_apply,id_eq,johansenLongDesign,dite_eq_right hj,Clock]
      congr 1
      omega
    have hInv : Long n ω*C₁⁻¹ = L₁ := by
      rw [← hC₁'',Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC₁),Matrix.mul_one]
    let C₂' : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := C₂
    have hU₂ : IsUnit C₂' := hC₂
    refine ⟨C₁⁻¹*C₂',(Matrix.isUnit_nonsing_inv_iff.mpr hC₁).mul hU₂,?_⟩
    rw [← Matrix.mul_assoc,hInv]
    dsimp only at hC₂eq
    rw [hClock] at hC₂eq
    exact hC₂eq
  exact johansen_standardized_observed_trace hr.le .restrictedTrend drift Y₀ S Xobs lam hFit₀ Hᵀ hHt hSplit
    Sigma hSigPD HH hHArank hHA hSelectCov C' hCPD hν Q J hQ.measurable hJ hQA hJL hMM hMom

end Hansen_METRICS.Ch16
