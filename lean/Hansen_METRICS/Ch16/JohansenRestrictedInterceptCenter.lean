import Hansen_METRICS.Ch16.JohansenFitInProbability
import Hansen_METRICS.Ch16.JohansenDeterministicReduction
import Hansen_METRICS.Ch16.JohansenRestrictedInterceptTranslation

/-! The restricted-intercept recurrence can be centered without changing its roots. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 700000 in
/-- ECON Theorem 16.22. A restricted intercept in the adjustment space is removed by a
constant translation of the level series. The original ordered fit
continues to use exactly the same eigenvalues. -/
theorem johansen_restricted_intercept_center_observations {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hComplement : IsUnit (Apᵀ*(1-∑ j,Gp j)*Bp))
    (Y : VectorSeries Ω m) (Y₂ E : ℤ → TimeSeriesL2 P m)
    (hY : ∀ t, Y₂ t =ᵐ[P] Y t) (a : EuclideanSpace ℝ (Fin m))
    (ha : a.ofLp ∈ Set.range A.mulVec)
    (hRec : ∀ t : ℤ, Y₂ t-Y₂ (t-1) =
      woldApply (A*Bᵀ) (Y₂ (t-1)) + constantTimeSeriesL2 P a+E t +
        ∑ j : Fin p, woldApply (Gp j) (Y₂ (t-j.val-1)-Y₂ (t-j.val-2)))
    (lam : ℕ → Ω → Fin (m+1) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
        let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ := johansenSamplePencil n p .restrictedIntercept (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω))) :
    ∃ v : EuclideanSpace ℝ (Fin m),
      let X (t : ℤ) (ω : Ω) := Y t ω+v
      let X₂ (t : ℤ) := Y₂ t+constantTimeSeriesL2 P v
      (∀ t, X₂ t =ᵐ[P] X t) ∧
      (∀ t : ℤ, X₂ t-X₂ (t-1) =
        woldApply (A*Bᵀ) (X₂ (t-1)) + E t +
          ∑ j : Fin p, woldApply (Gp j) (X₂ (t-j.val-1)-X₂ (t-j.val-2))) ∧
      JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
        ∃ V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
          let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ := johansenSamplePencil n p .restrictedIntercept (fun t => X t ω)
          Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)) := by
  have hB0 : (0 : EuclideanSpace ℝ (Fin m)).ofLp ∈ Set.range A.mulVec := by
    exact ⟨0,by simp only [Matrix.mulVec_zero,WithLp.ofLp_zero]⟩
  have hOAa : Apᵀ *ᵥ a.ofLp = 0 := by
    obtain ⟨z,hz⟩ := ha
    change A *ᵥ z = a.ofLp at hz
    rw [← hz,Matrix.mulVec_mulVec,hOA,Matrix.zero_mulVec]
  obtain ⟨v,w,hw,hX₂⟩ := johansen_remove_affine_deterministic_terms hr A B Ap Bp hA hB hAp
    hOA hOB Gp hComplement Y₂ E a 0 hB0 (by simpa only [smul_zero,add_zero] using hRec)
  have hw0 : w=0 := (hw rfl).2 hOAa
  refine ⟨v,?_,?_,?_⟩
  · intro t
    filter_upwards [Lp.coeFn_add (Y₂ t) (constantTimeSeriesL2 P v),hY t,
      (memLp_const v : MemLp (fun _ : Ω => v) 2 P).coeFn_toLp] with ω h₁ h₂ h₃
    have h : constantTimeSeriesL2 P v ω = v := h₃
    simpa only [h₂,h,Pi.add_apply] using h₁
  · simpa only [hw0,smul_zero,add_zero] using hX₂
  · apply hFit.mono
    exact Eventually.of_forall fun n => ae_of_all _ fun ω hw => by
      obtain ⟨V,hV,hP⟩ := hw.2
      let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ := johansenSamplePencil n p .restrictedIntercept (fun t => Y t ω)
      obtain ⟨C,hC,hQ⟩ := johansen_restricted_intercept_translation (n:=n) (p:=p) (fun t => Y t ω) v
      have hF := johansen_pencil_congr_fit Q.1 Q.2 C V (lam n ω) hC hV hP
      refine ⟨hw.1,C⁻¹*V,?_⟩
      dsimp only
      rw [hQ]
      exact hF

end Hansen_METRICS.Ch16
