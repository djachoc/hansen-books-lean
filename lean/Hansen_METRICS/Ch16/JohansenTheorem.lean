import Hansen_METRICS.Ch16.JohansenTheoremModelOne
import Hansen_METRICS.Ch16.JohansenTheoremModelTwo
import Hansen_METRICS.Ch16.JohansenTheoremModelThree
import Hansen_METRICS.Ch16.JohansenTheoremModelFour

/-! The Johansen likelihood-ratio limit with all four deterministic specifications. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The finite-lag Johansen likelihood-ratio statistic
has the asserted Brownian trace limit under the correctly specified rank.
A valid ordered fit is required with probability tending to one. -/
theorem theorem_16_22 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m r p : ℕ} (hr : r < m)
    (Y e : VectorSeries Ω m) (Y2 E : ℤ → TimeSeriesL2 P m)
    (hY2 : ∀ t, Y2 t =ᵐ[P] Y t) (hE : ∀ t, E t =ᵐ[P] e t)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (model : JohansenDeterministic)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r) (hBp : Bp.rank = m-r)
    (hOrthA : Apᵀ * A = 0) (hOrthB : Bᵀ * Bp = 0)
    (hA0 : match model with
      | .none => a = 0 ∧ b = 0
      | .restrictedIntercept => a.ofLp ∈ Set.range A.mulVec ∧ b = 0
      | .intercept => b = 0
      | .restrictedTrend => b.ofLp ∈ Set.range A.mulVec)
    (hModel : ∀ t : ℤ, Y2 t - Y2 (t-1) =
      woldApply (A * Bᵀ) (Y2 (t-1)) + constantTimeSeriesL2 P (a + (t : ℝ) • b) + E t +
      ∑ i : Fin p, woldApply (Gp i) (Y2 (t-i.val-1)-Y2 (t-i.val-2)))
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B
      (fun i => if hi : i < p then Gp ⟨i,hi⟩ else 0)))
    (hNonI2 : IsUnit (Apᵀ * (1 - ∑ i, Gp i) * Bp))
    (lam : ℕ → Ω → Fin (m+model.longColumns) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ,
        let Q := johansenSamplePencil n p model (fun t => Y t ω)
        Vᵀ * Q.2 * V = 1 ∧ Q.1 * V = Q.2 * V * Matrix.diagonal (lam n ω))) :
    let driftFlag : Bool := if Apᵀ *ᵥ a.ofLp = 0 then false else true
    let d := m-r
    let X := johansenLimitRegressor model driftFlag (d := d)
    ∃ ν : Measure (UnitPath d), IsVectorBrownianPathLaw 1 ν ∧
      ∃ J : UnitPath d → Matrix (Fin (d+model.longColumns)) (Fin d) ℝ,
        AEMeasurable J ν ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n (X w) w) atTop J ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n : ℝ) * ∑ j : Fin (m+model.longColumns),
            if r ≤ j.val ∧ j.val < m then Real.log (1 - lam n ω j) else 0)
          (ν.map (fun w => ((J w)ᵀ * (unitPathCrossMoment (X w) (X w))⁻¹ * J w).trace)) := by
  intro driftFlag d X
  cases model with
  | none =>
    rcases hA0 with ⟨rfl,rfl⟩
    have hm (t : ℤ) : Y2 t-Y2 (t-1) =
        woldApply (A*Bᵀ) (Y2 (t-1)) + E t +
          ∑ i : Fin p, woldApply (Gp i) (Y2 (t-i.val-1)-Y2 (t-i.val-2)) := by
      simpa only [smul_zero,add_zero,granger_constant_zero] using hModel t
    obtain ⟨ν,hν,J,hJ,hJL,h⟩ := johansen_theorem_16_22_none hr Y e Y2 E hY2 hE F hM hCov
      A B Ap Bp Gp hA hB hAp hBp hOrthA hOrthB hm hRoot hNonI2 lam hFit
    have hNone (w : UnitPath (m-r)) : johansenLimitRegressor .none false w = w := by
      apply lp.ext
      funext z
      obtain ⟨t,i⟩ := z
      exact (johansenLimitRegressor_apply .none false w t i).trans (dite_eq_left i.isLt)
    have hX (w : UnitPath d) : X w = w := by
      simpa only [X,driftFlag,WithLp.ofLp_zero,Matrix.mulVec_zero,ite_true] using hNone w
    refine ⟨ν,hν,J,hJ.aemeasurable,?_,?_⟩
    · simp only [hX]
      change TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J
      exact hJL
    · simp only [hX]
      change WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => -(n:ℝ)*∑ j : Fin m,
          if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
        (ν.map (fun w => ((J w)ᵀ*(unitPathCrossMoment w w)⁻¹*J w).trace))
      exact h
  | restrictedIntercept =>
    rcases hA0 with ⟨ha,rfl⟩
    have hDrift : Apᵀ *ᵥ a.ofLp = 0 := by
      obtain ⟨z,hz⟩ := ha
      change A *ᵥ z = a.ofLp at hz
      rw [← hz,Matrix.mulVec_mulVec,hOrthA,Matrix.zero_mulVec]
    have hm (t : ℤ) : Y2 t-Y2 (t-1) =
        woldApply (A*Bᵀ) (Y2 (t-1)) + constantTimeSeriesL2 P a + E t +
          ∑ i : Fin p, woldApply (Gp i) (Y2 (t-i.val-1)-Y2 (t-i.val-2)) := by
      simpa only [smul_zero,add_zero] using hModel t
    obtain ⟨ν,hν,J,hJ,hJL,h⟩ := johansen_theorem_16_22_restrictedIntercept hr Y e Y2 E hY2 hE F hM hCov
      A B Ap Bp Gp hA hB hAp hBp hOrthA hOrthB a ha hm hRoot hNonI2 lam hFit
    have hX (w : UnitPath d) : X w = johansenLimitRegressor .restrictedIntercept false w := by
      simp only [X,driftFlag,hDrift,ite_true]
    refine ⟨ν,hν,J,hJ.aemeasurable,?_,?_⟩
    · simp only [hX]
      exact hJL
    · simp only [hX]
      change WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => -(n:ℝ)*∑ j : Fin (m+1),
          if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
        (ν.map (fun w =>
          let x : UnitPath (m-r+1) := johansenLimitRegressor .restrictedIntercept false w
          ((J w)ᵀ*(unitPathCrossMoment x x)⁻¹*J w).trace))
      exact h
  | intercept =>
    subst b
    have hm (t : ℤ) : Y2 t-Y2 (t-1) =
        woldApply (A*Bᵀ) (Y2 (t-1)) + constantTimeSeriesL2 P a + E t +
          ∑ i : Fin p, woldApply (Gp i) (Y2 (t-i.val-1)-Y2 (t-i.val-2)) := by
      simpa only [smul_zero,add_zero] using hModel t
    obtain ⟨ν,hν,J,hJ,hJL,h⟩ := johansen_theorem_16_22_intercept hr Y e Y2 E hY2 hE F hM hCov
      A B Ap Bp Gp hA hB hAp hBp hOrthA hOrthB a hm hRoot hNonI2 lam hFit
    exact ⟨ν,hν,J,hJ.aemeasurable,hJL,h⟩
  | restrictedTrend =>
    obtain ⟨ν,hν,J,hJ,hJL,h⟩ := johansen_theorem_16_22_restrictedTrend hr Y e Y2 E hY2 hE F hM hCov
      A B Ap Bp Gp hA hB hAp hBp hOrthA hOrthB a b hA0 hModel hRoot hNonI2 lam hFit driftFlag
    exact ⟨ν,hν,J,hJ.aemeasurable,hJL,h⟩

end Hansen_METRICS.Ch16
