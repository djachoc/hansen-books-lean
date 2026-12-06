import Hansen_METRICS.Ch16.JohansenObservedNormalizedLaw
import Hansen_METRICS.Ch16.JohansenObservedCausalLaw
import Hansen_METRICS.Ch16.JohansenObservedRawLaw
import Hansen_METRICS.Ch16.JohansenObservedNoneTrace
import Hansen_METRICS.Ch16.JohansenBrownianMomentTrace
import Hansen_METRICS.Ch16.JohansenFiniteInput
import Hansen_METRICS.Ch16.JohansenObservedRecurrence

/-! The Johansen trace limit for Model 1 with arbitrary cointegration rank and lag order. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal MatrixOrder

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 16.22. With no deterministic terms, the original
finite-lag Johansen trace statistic converges to the standard Brownian
trace at the correctly specified cointegration rank. -/
theorem johansen_theorem_16_22_none {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m r p : ℕ} (hr : r < m)
    (Y e : VectorSeries Ω m) (Y₂ E : ℤ → TimeSeriesL2 P m)
    (hY₂ : ∀ t, Y₂ t =ᵐ[P] Y t) (hE : ∀ t, E t =ᵐ[P] e t)
    (F : Filtration ℤ mΩ) (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r) (hBp : Bp.rank = m-r)
    (hOrthA : Apᵀ*A = 0) (hOrthB : Bᵀ*Bp = 0)
    (hModel : ∀ t : ℤ, Y₂ t-Y₂ (t-1) =
      woldApply (A*Bᵀ) (Y₂ (t-1)) + E t +
        ∑ i : Fin p, woldApply (Gp i) (Y₂ (t-i.val-1)-Y₂ (t-i.val-2)))
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B
      (fun i => if hi : i < p then Gp ⟨i,hi⟩ else 0)))
    (hNonI2 : IsUnit (Apᵀ*(1-∑ i, Gp i)*Bp))
    (lam : ℕ → Ω → Fin m → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin m) (Fin m) ℝ,
        let Q := johansenNonePencil n p (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω))) :
    ∃ ν : Measure (UnitPath (m-r)), IsVectorBrownianPathLaw 1 ν ∧
      ∃ J : UnitPath (m-r) → Matrix (Fin (m-r)) (Fin (m-r)) ℝ,
        Measurable J ∧ TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin m,
            if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
          (ν.map (fun w => ((J w)ᵀ*(unitPathCrossMoment w w)⁻¹*J w).trace)) := by
  let Y' (t : ℤ) := (Lp.aestronglyMeasurable (Y₂ t)).aemeasurable.mk (Y₂ t)
  have hY' (t : ℤ) : Measurable (Y' t) :=
    (Lp.aestronglyMeasurable (Y₂ t)).aemeasurable.measurable_mk
  have hRepr (t : ℤ) : Y₂ t =ᵐ[P] Y' t :=
    (Lp.aestronglyMeasurable (Y₂ t)).aemeasurable.ae_eq_mk
  have hAll : ∀ᵐ ω ∂P, ∀ t : ℤ, Y' t ω = Y t ω :=
    ae_all_iff.mpr fun t => (hRepr t).symm.trans (hY₂ t)
  have hFit' : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin m) (Fin m) ℝ,
        let Q := johansenNonePencil n p (fun t => Y' t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)) := by
    apply hFit.mono
    apply Eventually.of_forall
    intro n
    filter_upwards [hAll] with ω he hw
    have hFn : (fun t => Y' t ω) = (fun t => Y t ω) := funext he
    rw [hFn]
    exact hw
  have hModel' (t : ℤ) : Y₂ t-Y₂ (t-1) =
      woldApply (A*Bᵀ) (Y₂ (t-1)) + constantTimeSeriesL2 P 0 + E t +
        ∑ i : Fin p, woldApply (Gp i) (Y₂ (t-i.val-1)-Y₂ (t-i.val-2)) := by
    simpa only [granger_constant_zero,add_zero] using hModel t
  have hRec : ∀ᵐ ω ∂P, ∀ t : ℤ, Y' t ω-Y' (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y' (t-1) ω) + e t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Y' (t-i.val-1) ω-Y' (t-i.val-2) ω) := by
    have h := johansen_observed_recurrence_ae Y' e Y₂ E hRepr hE A B Gp 0 0
      (fun t => by simpa only [smul_zero,add_zero] using hModel' t)
    simpa only [smul_zero,add_zero] using h
  let G (j : ℕ) : Matrix (Fin m) (Fin m) ℝ := if hj : j < p then Gp ⟨j,hj⟩ else 0
  obtain ⟨hG,hGS⟩ := johansen_finite_lag_extension Gp
  have hRecL2 : satisfiesVECM P Y₂ E A B G 0 :=
    johansen_satisfies_finite_vecm Y₂ E A B Gp 0 hModel'
  have hNonI2' : IsUnit (Apᵀ*(1-∑' j, G j)*Bp) := by
    rw [show (∑' j,G j) = ∑ i,Gp i from hGS]
    exact hNonI2
  obtain ⟨C,K,hC,hW,ν,hν,J,hJ,hForward,hRaw⟩ :=
    johansen_vecm_none_observed_raw_law hr.le Y' e Y₂ E hRepr hE hM hCov
      A B Ap Bp hA hB hBp hOrthA hOrthB G hG hRecL2 hRoot hNonI2'
  let _ : IsProbabilityMeasure ν := hν.probability
  let Sigma := seriesLagCovariance P e 0
  let Q (w : UnitPath m) := Apᵀ*unitPathCrossMoment w w*Ap
  let J' (w : UnitPath m) := Apᵀ*J w
  let K' (w : UnitPath m) := Apᵀ*((J w+Sigma)*Kᵀ)
  have hGram := johansen_path_crossMoment_aemeasurable hν
  have hQ : AEMeasurable Q ν := by
    have h : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => Apᵀ*M*Ap) :=
      ((continuous_const (y:=Apᵀ)).matrix_mul continuous_id).matrix_mul continuous_const
    exact h.measurable.comp_aemeasurable hGram
  have hJ' : Measurable J' := ((continuous_const (y:=Apᵀ)).matrix_mul continuous_id).measurable.comp hJ
  have hK' : Measurable K' := by
    have h : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => Apᵀ*((M+Sigma)*Kᵀ)) :=
      (continuous_const (y:=Apᵀ)).matrix_mul
        ((continuous_id.add continuous_const).matrix_mul continuous_const)
    exact h.measurable.comp hJ
  obtain ⟨hC',hMeas,hLim⟩ := johansen_none_normalized_moment_law_of_raw hr.le Y' e hY' hM
    A B Ap Bp Gp hB hOrthA hOrthB hNonI2 hRec lam hFit'
    C hC Q hQ J' hJ' K' hK' hW hRaw
  let R := johansenLagSelector r p m
  let L := johansenCointegrationSelector r p m
  let C' := Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)
  obtain ⟨hProb,hPos,ρ,hρ,Kb,hKb,hKB,hLaw⟩ :=
    johansen_none_brownian_moment_trace hr.le hCov hν A Ap hA hAp hOrthA C' hC' J hJ hForward hGram
  let seed (w : UnitPath m) : JohansenMomentBlocks r (m-r) m :=
    (((C',Q w),(C'*Aᵀ,J' w)),Sigma+A*C'*Aᵀ)
  let _ : IsProbabilityMeasure (ν.map seed) := hProb
  have hTrace := johansen_observed_none_trace_of_moments hr.le Y' B Ap Bp (1-∑ j, Gp j)
    hB hOrthB hNonI2 lam hFit' hPos hMeas hLim
  rw [hLaw] at hTrace
  exact ⟨ρ,hρ,Kb,hKb,hKB,hTrace⟩

end Hansen_METRICS.Ch16
