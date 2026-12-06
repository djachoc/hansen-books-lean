import Hansen_METRICS.Ch16.JohansenResponseRecoding
import Hansen_METRICS.Ch16.JohansenObservedSplitFit

/-! The likelihood trace of a deterministic design drops its structural zero roots. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.22. An invertibly recoded observed design satisfying the original ordered
generalized fit has the trace limit of its normalized Schur moments. The
extra deterministic roots are exactly zero and do not enter the trace. -/
theorem johansen_observed_deterministic_trace_of_recoded_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (model : JohansenDeterministic) (Y : VectorSeries Ω m)
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (m-r+model.longColumns)) ℝ)
    (lam : ℕ → Ω → Fin (m+model.longColumns) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ,
        let Q := johansenSamplePencil n p model (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)))
    (H : Matrix (Fin m) (Fin m) ℝ) (hH : IsUnit H)
    (hRecode : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ∃ C : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ,
        IsUnit C ∧
        ((johansenLongDesign n p model (fun t => Y t ω))*C).submatrix id
          (finSumFinEquiv.trans (finCongr (show r+(m-r+model.longColumns)=m+model.longColumns by omega))) =
          Matrix.fromCols (S n ω) (X n ω))
    {ν : Measure (JohansenMomentBlocks r (m-r+model.longColumns) m)} [IsProbabilityMeasure ν]
    (hPos : ∀ᵐ z ∂ν, z.2.PosDef ∧ z.1.1.2.PosDef ∧ IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)) :
    let Z (n : ℕ) (ω : Ω) := johansenShortDesign n p model (fun t => Y t ω)
    let U (n : ℕ) (ω : Ω) := johansenResponse n p (fun t => Y t ω)*H
    let moments (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments (Z n ω) (U n ω) (S n ω) (X n ω)
    (∀ n, Measurable (moments n)) →
    WeakConvergesOuter (fun _ => P) moments ν →
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin (m+model.longColumns),
        if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
      (ν.map johansenMomentSchurTrace) := by
  intro Z U moments hMeas hLim
  let d := m-r+model.longColumns
  let k := m+model.longColumns
  have hk : r+d = k := by dsimp only [d,k]; omega
  let I := finCongr hk
  let lam' (n : ℕ) (ω : Ω) : Fin (r+d) → ℝ := fun j => lam n ω (I j)
  have hF : JohansenFitInProbability P (fun n ω =>
      Antitone (lam' n ω) ∧ (∀ j, 0 ≤ lam' n ω j) ∧
      ∃ V : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ,
        let M := johansenResidualizer (Z n ω)
        let F := johansenGramPencil (M*(U n ω)) (Matrix.fromCols (M*(S n ω)) (M*(X n ω)))
        Vᵀ*F.2*V = 1 ∧ F.1*V = F.2*V*diagonal (lam' n ω ∘ finSumFinEquiv)) := by
    apply hFit.mono
    filter_upwards [hRecode] with n h₂
    filter_upwards [h₂] with ω hc hw
    obtain ⟨V,hN,hE⟩ := hw.2
    obtain ⟨C,hC,hSplit⟩ := hc
    have hR := (johansen_sample_deterministic_root_zero n p model (fun t => Y t ω)
      (lam n ω) hw.1 V hN hE).1
    refine ⟨fun i j hij => hw.1 ?_,fun j => (hR _).1,?_⟩
    · exact hij
    · let F := johansenGramPencil (johansenResidualizer (Z n ω)*U n ω)
        (johansenResidualizer (Z n ω)*johansenLongDesign n p model (fun t => Y t ω))
      have hVE : Vᵀ*F.2*V = 1 ∧ F.1*V = F.2*V*diagonal (lam n ω) := by
        have hF : johansenSamplePencil n p model (fun t => Y t ω) = F := by
          let v := johansenResponse n p (fun t => Y t ω)
          let l := johansenLongDesign n p model (fun t => Y t ω)
          let M := johansenResidualizer (Z n ω)
          have h := johansenSamplePencil_blocks n p model (fun t => Y t ω)
          change johansenSamplePencil n p model (fun t => Y t ω) = _
          rw [h]
          change johansenGramPencil (M*v) (M*l) = johansenGramPencil (M*(v*H)) (M*l)
          rw [← Matrix.mul_assoc]
          exact (johansen_gram_pencil_response_recode (M*v) (M*l) H hH).symm
        rw [← hF]
        exact ⟨hN,hE⟩
      exact johansen_gram_pencil_split_fit (Z n ω) (U n ω)
        (johansenLongDesign n p model (fun t => Y t ω)) C hC
        (finSumFinEquiv.trans I) (S n ω) (X n ω) hSplit V (lam n ω) hVE
  have hTrace := johansen_trace_of_residualized_sample_moment_limit Z U S X hMeas hLim hPos lam' hF
  refine JohansenFitInProbability.transfer ?_ hTrace
  apply hFit.mono
  apply Eventually.of_forall
  intro n
  apply ae_of_all
  intro ω hw
  obtain ⟨V,hV,hEq⟩ := hw.2
  have hR := johansen_sample_deterministic_root_zero n p model (fun t => Y t ω)
    (lam n ω) hw.1 V hV hEq
  have hL (j : Fin k) : (if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0) =
      (if r ≤ j.val ∧ j.val < k then Real.log (1-lam n ω j) else 0) := by
    by_cases hj : r ≤ j.val
    · by_cases hm : j.val < m
      · simp only [hj,hm,j.isLt,and_self,ite_true]
      · simp only [hj,hm,j.isLt,and_true,and_false,ite_false,ite_true,hR.2 j (Nat.le_of_not_gt hm),
          sub_zero,Real.log_one]
    · simp only [hj,false_and,ite_false]
  rw [show (∑ j : Fin k, if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0) =
      ∑ j : Fin k, if r ≤ j.val ∧ j.val < k then Real.log (1-lam n ω j) else 0 from sum_congr rfl (fun j _ => hL j)]
  rw [johansen_none_trace_sum (show r ≤ k by dsimp only [k]; omega)]
  congr 1
  have hd : d = k-r := by dsimp only [d,k]; omega
  refine Finset.sum_equiv (finCongr hd) (fun _ => by simp only [mem_univ]) ?_
  intro i hi
  have he : I (Fin.natAdd r i) =
      finCongr (Nat.add_sub_of_le (show r ≤ k by dsimp only [k]; omega))
        (Fin.natAdd r ((finCongr hd) i)) := by apply Fin.ext; rfl
  dsimp only [lam']
  rw [he]

/-- ECON Theorem 16.22. An invertibly recoded observed design satisfying the original ordered
generalized fit has the trace limit of its normalized Schur moments. The
extra deterministic roots are exactly zero and do not enter the trace. -/
theorem johansen_observed_deterministic_trace_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (model : JohansenDeterministic) (Y : VectorSeries Ω m)
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (m-r+model.longColumns)) ℝ)
    (lam : ℕ → Ω → Fin (m+model.longColumns) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω => Antitone (lam n ω) ∧
      ∃ V : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ,
        let Q := johansenSamplePencil n p model (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal (lam n ω)))
    (hRecode : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ∃ C : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ,
        IsUnit C ∧
        ((johansenLongDesign n p model (fun t => Y t ω))*C).submatrix id
          (finSumFinEquiv.trans (finCongr (show r+(m-r+model.longColumns)=m+model.longColumns by omega))) =
          Matrix.fromCols (S n ω) (X n ω))
    {ν : Measure (JohansenMomentBlocks r (m-r+model.longColumns) m)} [IsProbabilityMeasure ν]
    (hPos : ∀ᵐ z ∂ν, z.2.PosDef ∧ z.1.1.2.PosDef ∧ IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)) :
    let Z (n : ℕ) (ω : Ω) := johansenShortDesign n p model (fun t => Y t ω)
    let U (n : ℕ) (ω : Ω) := johansenResponse n p (fun t => Y t ω)
    let moments (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments (Z n ω) (U n ω) (S n ω) (X n ω)
    (∀ n, Measurable (moments n)) →
    WeakConvergesOuter (fun _ => P) moments ν →
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin (m+model.longColumns),
        if r ≤ j.val ∧ j.val < m then Real.log (1-lam n ω j) else 0)
      (ν.map johansenMomentSchurTrace) := by
  intro Z U moments hMeas hLim
  have hMeas' (n : ℕ) : Measurable (fun ω =>
      johansenResidualizedSampleMoments (Z n ω) (U n ω*(1 : Matrix (Fin m) (Fin m) ℝ)) (S n ω) (X n ω)) := by
    simpa only [Matrix.mul_one] using hMeas n
  have hLim' : WeakConvergesOuter (fun _ => P) (fun n ω =>
      johansenResidualizedSampleMoments (Z n ω) (U n ω*(1 : Matrix (Fin m) (Fin m) ℝ)) (S n ω) (X n ω)) ν := by
    simpa only [Matrix.mul_one] using hLim
  exact johansen_observed_deterministic_trace_of_recoded_moments hr model Y S X lam hFit 1 isUnit_one
    hRecode hPos hMeas' hLim'

end Hansen_METRICS.Ch16
