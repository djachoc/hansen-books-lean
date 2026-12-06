
import Hansen_METRICS.Ch16.JohansenMomentTrace
import Hansen_METRICS.Ch16.JohansenNormalizedPencil
import Hansen_METRICS.Ch16.JohansenSampleRootAssembly

/-! Finite-sample identification of the normalized moment input to the trace limit. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The residual moment array used by the Johansen likelihood-ratio readout.
The short-run controls are removed from response and levels before the
stationary columns are removed from the integrated block. -/
def johansenResidualizedSampleMoments {n m r d : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix (Fin n) ι ℝ) (U₀ : Matrix (Fin n) (Fin m) ℝ)
    (S₀ : Matrix (Fin n) (Fin r) ℝ) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    JohansenMomentBlocks r d m :=
  let c := (n:ℝ)⁻¹
  let M := johansenResidualizer Z
  let U := M*U₀
  let S := M*S₀
  let X := johansenResidualizer S*(M*X₀)
  (( (c • (Sᵀ*S),c^2 • (Xᵀ*X)) , (c • (Sᵀ*U),c • (Xᵀ*U))), c • (Uᵀ*U))

private theorem johansen_stationary_gram_unit_of_fit {n r d : ℕ}
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (V : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ)
    (hFit : Vᵀ*((Matrix.fromCols S X)ᵀ*(Matrix.fromCols S X))*V = 1) :
    IsUnit (Sᵀ*S) := by
  let L := Matrix.fromCols S X
  let G := Lᵀ*L
  have hUnit : IsUnit (Vᵀ*G*V) := hFit ▸ isUnit_one
  have hG : IsUnit G := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hUnit)
  have hPSD : G.PosSemidef := by
    simpa only [G,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hGpd : G.PosDef := hPSD.posDef_iff_isUnit.mpr hG
  have hS : (Sᵀ*S).PosDef := by
    have h := hGpd.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : Fin r → Fin r ⊕ Fin d))
    change (G.submatrix Sum.inl Sum.inl).PosDef at h
    have he : G.submatrix Sum.inl Sum.inl = Sᵀ*S := by
      dsimp only [G,L]
      rw [Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols]
      rfl
    exact he ▸ h
  exact hS.isUnit

/-- ECON Theorem 16.22. The exact finite-sample generalized fit survives both residualization
recodings and the two long-design normalizations. -/
theorem johansen_residualized_sample_moments_fit {n m r d : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 0 < n)
    (Z : Matrix (Fin n) ι ℝ) (U₀ : Matrix (Fin n) (Fin m) ℝ)
    (S₀ : Matrix (Fin n) (Fin r) ℝ) (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (V : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ) (lam : Fin (r+d) → ℝ)
    (hV : let M := johansenResidualizer Z
      let F := johansenGramPencil (M*U₀) (Matrix.fromCols (M*S₀) (M*X₀))
      Vᵀ*F.2*V = 1 ∧ F.1*V = F.2*V*diagonal (lam ∘ finSumFinEquiv)) :
    let z := johansenResidualizedSampleMoments Z U₀ S₀ X₀
    let G := johansenUnbalancedGram z
    let Q := johansenUnbalancedNumerator z (Real.sqrt (n:ℝ))⁻¹
    ∃ W : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ,
      Wᵀ*G*W = 1 ∧ Q*W = G*W*diagonal (lam ∘ finSumFinEquiv) := by
  intro z G Q
  let M := johansenResidualizer Z
  let U := M*U₀
  let S := M*S₀
  let X := M*X₀
  let L := Matrix.fromCols S X
  let ε := (Real.sqrt (n:ℝ))⁻¹
  let R₀ := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ)
    (-((Sᵀ*S)⁻¹*Sᵀ*X)) 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  let R₁ := Matrix.fromBlocks (ε • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
    ((n:ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
  let R := R₀*R₁
  have hp : Vᵀ*(johansenGramPencil U L).2*V = 1 ∧
      (johansenGramPencil U L).1*V = (johansenGramPencil U L).2*V*diagonal (lam ∘ finSumFinEquiv) := hV
  have hS : IsUnit (Sᵀ*S) := johansen_stationary_gram_unit_of_fit S X V hp.1
  have hRec : IsUnit R ∧ johansenGramPencil U (L*R) = (Q,G) :=
    johansen_normalized_residualized_sample_pencil hn Z U₀ S₀ X₀ hS
  have hFit := johansen_gram_pencil_recoded_fit U L R V hRec.1
    (lam ∘ finSumFinEquiv) hp.1 hp.2
  refine ⟨R⁻¹*V,?_⟩
  change (R⁻¹*V)ᵀ*(johansenGramPencil U (L*R)).2*(R⁻¹*V) = 1 ∧
    (johansenGramPencil U (L*R)).1*(R⁻¹*V) =
      (johansenGramPencil U (L*R)).2*(R⁻¹*V)*diagonal (lam ∘ finSumFinEquiv) at hFit
  rw [hRec.2] at hFit
  exact hFit

/-- ECON Theorem 16.22. The actual residualized sample pencil has the Schur-trace limit once
its normalized moment array has the joint weak limit. -/
theorem johansen_trace_of_residualized_sample_moment_limit {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {m r d : ℕ}
    {ν : Measure (JohansenMomentBlocks r d m)} [IsProbabilityMeasure ν]
    (Z : ∀ n : ℕ, Ω → Matrix (Fin n) ι ℝ) (U₀ : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (S₀ : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ) (X₀ : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (hMeas : ∀ n, Measurable (fun ω =>
      johansenResidualizedSampleMoments (Z n ω) (U₀ n ω) (S₀ n ω) (X₀ n ω)))
    (hLim : WeakConvergesOuter (fun _ => P) (fun n ω =>
      johansenResidualizedSampleMoments (Z n ω) (U₀ n ω) (S₀ n ω) (X₀ n ω)) ν)
    (hPos : ∀ᵐ z ∂ν, z.2.PosDef ∧ z.1.1.2.PosDef ∧ IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ))
    (lam : ℕ → Ω → Fin (r+d) → ℝ)
    (hFit : JohansenFitInProbability P (fun n ω =>
      Antitone (lam n ω) ∧ (∀ j, 0 ≤ lam n ω j) ∧
      ∃ V : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ,
        let M := johansenResidualizer (Z n ω)
        let F := johansenGramPencil (M*(U₀ n ω)) (Matrix.fromCols (M*(S₀ n ω)) (M*(X₀ n ω)))
        Vᵀ*F.2*V = 1 ∧ F.1*V = F.2*V*diagonal (lam n ω ∘ finSumFinEquiv))) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => -(n:ℝ) * ∑ j : Fin d, Real.log (1 - lam n ω (Fin.natAdd r j)))
      (ν.map johansenMomentSchurTrace) := by
  let X (n : ℕ) (ω : Ω) := johansenResidualizedSampleMoments (Z n ω) (U₀ n ω) (S₀ n ω) (X₀ n ω)
  apply johansen_trace_of_joint_moment_limit X hMeas hLim hPos lam
  apply hFit.mono
  filter_upwards [eventually_gt_atTop 0] with n hn'
  exact ae_of_all _ fun ω hω => by
    obtain ⟨V,hV⟩ := hω.2.2
    exact ⟨hω.1,hω.2.1,johansen_residualized_sample_moments_fit hn' _ _ _ _ V (lam n ω) hV⟩

end Hansen_METRICS.Ch16
