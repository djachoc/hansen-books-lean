import Hansen_METRICS.Ch16.JohansenObservedSplitFit
import Hansen_METRICS.Ch16.JohansenStandardTrace
import Hansen_METRICS.Ch16.JohansenSchurProjection

/-! The observed Model 1 fit and likelihood-ratio statistic use the same normalization. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 850000 in
/-- ECON Theorem 16.22. The original Model 1 sample statistic is the complementary generalized
eigenvalue trace of the normalized observed sample moments. -/
theorem johansen_observed_none_trace_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (Y : VectorSeries Ω m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ)
    (hB : B.rank = r) (hOrth : Bᵀ*Bp = 0) (hD : IsUnit (Apᵀ*D*Bp))
    (lam : ℕ → Ω → Fin m → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin m) (Fin m) ℝ,
        let Q := johansenNonePencil n p (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)))
    {ν : Measure (JohansenMomentBlocks r (m-r) m)} [IsProbabilityMeasure ν]
    (hPos : ∀ᵐ z ∂ν, z.2.PosDef ∧ z.1.1.2.PosDef ∧ IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)) :
    let Z (n : ℕ) (ω : Ω) := johansenShortDesign n p .none (fun t => Y t ω)
    let U (n : ℕ) (ω : Ω) := johansenResponse n p (fun t => Y t ω)
    let S (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ :=
      fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r)) ℝ :=
      fun t j => ((Apᵀ*D) *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let moments (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments (Z n ω) (U n ω) (S n ω) (X n ω)
    (∀ n, Measurable (moments n)) →
    WeakConvergesOuter (fun _ => P) moments ν →
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin m,
        if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
      (ν.map johansenMomentSchurTrace) := by
  intro Z U S X moments hMeas hLim
  let I := finCongr (Nat.add_sub_of_le hr)
  let lam' (n : ℕ) (ω : Ω) : Fin (r+(m-r)) → ℝ := fun j => lam n ω (I j)
  have hF : JohansenFitInProbability P (fun n ω =>
      Antitone (lam' n ω) ∧ (∀ j, 0 ≤ lam' n ω j) ∧
      ∃ V : Matrix (Fin r ⊕ Fin (m-r)) (Fin r ⊕ Fin (m-r)) ℝ,
        let M := johansenResidualizer (Z n ω)
        let F := johansenGramPencil (M*(U n ω)) (Matrix.fromCols (M*(S n ω)) (M*(X n ω)))
        Vᵀ*F.2*V = 1 ∧ F.1*V = F.2*V*diagonal (lam' n ω ∘ finSumFinEquiv)) := by
    apply hFit.mono
    exact Eventually.of_forall fun n => ae_of_all _ fun ω hω => by
      obtain ⟨V,hN,hE⟩ := hω.2
      obtain ⟨hR,hSplit⟩ := johansen_observed_none_split_fit hr (fun t => Y t ω)
        B Ap Bp D hB hOrth hD (lam n ω) V hω.1 hN hE
      refine ⟨fun i j hij => hω.1 ?_,fun j => (hR _).1,hSplit⟩
      exact hij
  have hTrace := johansen_trace_of_residualized_sample_moment_limit Z U S X hMeas hLim hPos lam' hF
  have he : (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin m,
        if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0) =
      (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin (m-r), Real.log (1-lam' n ω (Fin.natAdd r j))) := by
    funext n ω
    rw [johansen_none_trace_sum hr]
  rw [he]
  exact hTrace

end Hansen_METRICS.Ch16
