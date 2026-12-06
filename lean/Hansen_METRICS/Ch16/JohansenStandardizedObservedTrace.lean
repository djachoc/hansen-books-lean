import Hansen_METRICS.Ch16.JohansenObservedDeterministicTrace
import Hansen_METRICS.Ch16.JohansenBrownianMomentTrace
import Hansen_METRICS.Ch16.JohansenCoordinateInclusion
import Hansen_METRICS.Ch16.JohansenTrailingBrownianScore

/-! The observed trace readout of a standardized trailing Brownian innovation law. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal MatrixOrder

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.22. Once the normalized observed moments have their joint law, trailing
innovation whitening supplies the original ordered likelihood trace
and the Brownian score readout for every deterministic design. -/
theorem johansen_standardized_observed_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (model : JohansenDeterministic) (drift : Bool) (Y : VectorSeries Ω m)
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (m-r+model.longColumns)) ℝ)
    (lam : ℕ → Ω → Fin (m+model.longColumns) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ,
        let Q := johansenSamplePencil n p model (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)))
    (H : Matrix (Fin m) (Fin m) ℝ) (hH : IsUnit H)
    (hRecode : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ∃ C : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ, IsUnit C ∧
        ((johansenLongDesign n p model (fun t => Y t ω))*C).submatrix id
          (finSumFinEquiv.trans (finCongr (by omega))) =
        Matrix.fromCols (S n ω) (X n ω))
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (hSigma : Sigma.PosDef)
    (A : Matrix (Fin m) (Fin r) ℝ) (hA : A.rank = r)
    (hAT : A.submatrix (johansenTrailingIndex hr 0) id = 0)
    (hCov : Sigma.submatrix (johansenTrailingIndex hr 0) (johansenTrailingIndex hr 0) = 1)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : C.PosDef)
    {ν : Measure (UnitPath m)} (hν : IsVectorBrownianPathLaw Sigma ν)
    (Q : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ)
    (J : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin m) ℝ)
    (hQ : Measurable Q) (hJ : Measurable J)
    (hQA : ∀ w ∈ measurableUnitPaths m,
      Q w = unitPathCrossMoment (johansenLimitRegressor model drift w) (johansenLimitRegressor model drift w))
    (hJL : TendstoInMeasure ν (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w) atTop J) :
    let g := johansenTrailingIndex hr model.longColumns
    let moments (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments
      (johansenShortDesign n p model (fun t => Y t ω))
      (johansenResponse n p (fun t => Y t ω)*H) (S n ω) (X n ω)
    (∀ n, Measurable (moments n)) →
    WeakConvergesOuter (fun _ => P) moments
      (ν.map (fun w => (((C,(Q w).submatrix g g),(C*Aᵀ,(J w).submatrix g id)),Sigma+A*C*Aᵀ))) →
    ∃ ρ : Measure (UnitPath (m-r)), IsVectorBrownianPathLaw 1 ρ ∧
      ∃ K : UnitPath (m-r) → Matrix (Fin (m-r+model.longColumns)) (Fin (m-r)) ℝ,
        Measurable K ∧
        TendstoInMeasure ρ (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w)
          atTop K ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin (m+model.longColumns),
            if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
          (ρ.map (fun w => let x := johansenLimitRegressor model drift w
            ((K w)ᵀ*(unitPathCrossMoment x x)⁻¹*K w).trace)) := by
  intro g moments hMM hMom
  let d := m-r
  let f : Fin d → Fin m := johansenTrailingIndex hr 0
  let Q' (w : UnitPath m) := (Q w).submatrix g g
  let J' (w : UnitPath m) := (J w).submatrix g id
  let T := selectPathCoordinates f
  let Ap := johansenCoordinateInclusion f
  have hAp : Ap.rank = d := by
    apply johansen_coordinate_inclusion_rank
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change r+i.val = r+j.val at h'
    omega
  have hOA : Apᵀ*A = 0 := (johansen_coordinate_inclusion_left f A).trans hAT
  have hCov' : Apᵀ*Sigma*Ap = 1 := by
    change (johansenCoordinateInclusion f)ᵀ*Sigma*johansenCoordinateInclusion f = 1
    rw [johansen_coordinate_inclusion_left,johansen_coordinate_inclusion_right]
    exact hCov
  have hQ' : Measurable Q' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => Q w (g i) (g j))
    exact ((measurable_pi_apply (g j)).comp (measurable_pi_apply (g i))).comp hQ
  have hJ' : Measurable J' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => J w (g i) j)
    exact ((measurable_pi_apply j).comp (measurable_pi_apply (g i))).comp hJ
  let _ : IsProbabilityMeasure ν := hν.probability
  obtain ⟨hρ,K,hK,hKL,hApp⟩ := johansen_trailing_brownian_score hr hν hSigma.posSemidef model drift J hJL
  have hρ' : IsVectorBrownianPathLaw 1 (ν.map T) := hCov ▸ hρ
  have hApp' : (fun w => J' w*Ap) =ᵐ[ν] fun w => K (T w) := by
    filter_upwards [hApp] with w hw
    rw [hw]
    exact johansen_coordinate_inclusion_right f (J' w)
  have hQApp : Q' =ᵐ[ν] fun w =>
      unitPathCrossMoment (johansenLimitRegressor model drift (T w)) (johansenLimitRegressor model drift (T w)) := by
    filter_upwards [hν.continuous_paths] with w hw
    have h := hQA w (fun i => (hw i).measurable)
    rw [show Q' w = (Q w).submatrix g g from rfl,h]
    rw [← (johansen_select_grid_and_integral_grams g 0 (johansenLimitRegressor model drift w)).2]
    rw [johansen_select_trailing_deterministic hr model drift w]
  obtain ⟨hProb,hPos,hTraceLaw⟩ := johansen_projected_brownian_trace_of_moments hr model drift hSigma
    A Ap hA hAp hOA hCov' C hC T (continuous_cointegratingSelectedPath f).measurable hρ'
    Q' hQ'.aemeasurable J' hJ' K hK hQApp hApp'
  let seed (w : UnitPath m) : JohansenMomentBlocks r (d+model.longColumns) m :=
    (((C,Q' w),(C*Aᵀ,J' w)),Sigma+A*C*Aᵀ)
  let _ : IsProbabilityMeasure (ν.map seed) := hProb
  have hTrace := johansen_observed_deterministic_trace_of_recoded_moments hr model Y S X lam hFit H
    hH hRecode hPos hMM hMom
  rw [hTraceLaw] at hTrace
  exact ⟨ν.map T,hρ',K,hK,hKL,hTrace⟩

end Hansen_METRICS.Ch16
