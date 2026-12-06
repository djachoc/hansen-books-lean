import Hansen_METRICS.Ch16.JohansenObservedStack
import Hansen_METRICS.Ch16.JohansenObservedResponse
import Hansen_METRICS.Ch16.JohansenObservedSplitFit
import Hansen_METRICS.Ch16.JohansenPermanentWalk

/-! The actual Model 1 sample and its innovation-walk representation. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Reindexing the Model 1 short-run design to lag-by-coordinate order
preserves the actual sample residualizer. -/
theorem johansen_none_lag_residualizer {n p m : ℕ} (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    johansenResidualizer (johansenShortDesign n p .none Y) =
      johansenResidualizer (johansenLagDesign n p Y) := by
  let e : (Fin p × Fin m) ⊕ Fin 0 ≃ Fin p × Fin m := Equiv.sumEmpty _ _
  have he : johansenShortDesign n p .none Y = (johansenLagDesign n p Y).submatrix id e := by
    funext i j
    rcases j with j|j
    · have h₁ : (i.val:ℤ)+p+1-j.1.val-1 = (i.val:ℤ)+p-j.1.val := by omega
      have h₂ : (i.val:ℤ)+p+1-j.1.val-2 = (i.val:ℤ)+p-j.1.val-1 := by omega
      change (Y ((i.val:ℤ)+p+1-j.1.val-1)-Y ((i.val:ℤ)+p+1-j.1.val-2)).ofLp j.2 =
        johansenLagDesign n p Y i j
      simp only [johansenLagDesign,h₁,h₂]
    · exact Fin.elim0 j
  rw [he]
  exact johansen_short_reindex_residualizer _ e

/-- ECON Theorem 16.22. The finite lag and cointegration selectors read the exact observed
short lag design and stationary long coordinates. -/
theorem johansen_none_actual_selectors {Ω : Type*} {m r n p : ℕ}
    (Y : VectorSeries Ω m) (B : Matrix (Fin m) (Fin r) ℝ) (ω : Ω) :
    let W := johansenObservedStationaryStack n p Y B ω
    let S : Matrix (Fin n) (Fin r) ℝ := fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let Z := johansenLagDesign n p (fun t => Y t ω)
    W * johansenCointegrationSelector r p m = S ∧
      W * johansenLagSelector r p m = Z.submatrix id finProdFinEquiv.symm := by
  intro W S Z
  constructor
  · funext t j
    rw [johansen_select_cointegration]
    simp only [W,johansenObservedStationaryStack,Equiv.symm_apply_apply,Sum.elim_inl,S]
  · funext t j
    rw [johansen_select_lag]
    simp only [W,johansenObservedStationaryStack,Equiv.symm_apply_apply,Sum.elim_inr,
      Matrix.submatrix_apply,id_eq,Z]

/-- ECON Theorem 16.22. After projecting out the actual short lags, the recoded observed
permanent levels agree with the innovation walk plus its initial level.
The residualized response is structural loading plus innovations. -/
theorem johansen_none_observed_sample_geometry {Ω : Type*} {m r p n : ℕ}
    (Y e : VectorSeries Ω m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (Ap : Matrix (Fin m) (Fin (m-r)) ℝ) (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hA : Apᵀ*A = 0) (ω : Ω)
    (hRec : ∀ t : ℤ, Y t ω-Y (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1) ω) + e t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Y (t-i.val-1) ω-Y (t-i.val-2) ω))
    (hZ : let Z := johansenLagDesign n p (fun t => Y t ω)
      IsUnit (Zᵀ*Z)) :
    let Y₀ (t : ℤ) := Y (t+p)
    let e₀ (t : ℤ) := e (t+p)
    let D := Apᵀ*(1-∑ j, Gp j)
    let u := D *ᵥ (Y₀ 0 ω).ofLp +
      Apᵀ *ᵥ (vectorVARLevelCorrection Y₀ Gp 0 ω).ofLp
    let S : Matrix (Fin n) (Fin r) ℝ := fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let U := johansenResponse n p (fun t => Y t ω)
    let E : Matrix (Fin n) (Fin m) ℝ := fun t j => (e₀ ((t.val:ℤ)+1) ω).ofLp j
    let M := johansenResidualizer (johansenShortDesign n p .none (fun t => Y t ω))
    let X : Matrix (Fin n) (Fin (m-r)) ℝ := fun t j => (D *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let X' : Matrix (Fin n) (Fin (m-r)) ℝ := fun t j =>
      (Apᵀ *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j + u j
    M*X = M*X' ∧ M*U = (M*S)*Aᵀ+M*E := by
  intro Y₀ e₀ D u S U E M X X'
  let Z := johansenLagDesign n p (fun t => Y t ω)
  have hM : M = johansenResidualizer Z := johansen_none_lag_residualizer _
  let C : Matrix (Fin p × Fin m) (Fin (m-r)) ℝ :=
    fun i j => ∑ k : Fin p, if i.1 ≤ k then (Apᵀ*Gp k) j i.2 else 0
  let Eobs : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+p+1) ω).ofLp j
  have hE : E = Eobs := by
    funext t j
    dsimp only [E,Eobs,e₀]
    rw [show (t.val:ℤ)+1+p = (t.val:ℤ)+p+1 by omega]
  have hRec₀ (t : ℤ) : Y₀ t ω - Y₀ (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y₀ (t-1) ω) +
      ((0 : EuclideanSpace ℝ (Fin m))+(t:ℝ) • 0) + e₀ t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Y₀ (t-i.val-1) ω-Y₀ (t-i.val-2) ω) := by
    have ht : (t+p)-1 = t-1+p := by omega
    have h₁ (i : Fin p) : (t+p)-i.val-1 = t-i.val-1+p := by omega
    have h₂ (i : Fin p) : (t+p)-i.val-2 = t-i.val-2+p := by omega
    simpa only [Y₀,e₀,smul_zero,add_zero,h₁,h₂,ht] using hRec (t+p)
  have hPerm := johansen_permanent_level_representation Y₀ e₀ A B Apᵀ Gp 0 0
    hA (by simp) ω hRec₀
  have hCorr (t : Fin n) : vectorVARLevelCorrection Y₀ Gp (t.val:ℤ) ω =
      vectorVARLevelCorrection Y Gp ((t.val:ℤ)+p) ω := by
    have ht (k : ℕ) : (t.val:ℤ)-k+p = (t.val:ℤ)+p-k := by omega
    have ht' (k : ℕ) : (t.val:ℤ)-k-1+p = (t.val:ℤ)+p-k-1 := by omega
    simp only [vectorVARLevelCorrection,Y₀,ht,ht']
  have hX : X = X'-Z*C := by
    have hL : (fun (i : Fin n) (j : Fin (m-r)) =>
      (Apᵀ *ᵥ (vectorVARLevelCorrection Y Gp ((i.val:ℤ)+p) ω).ofLp) j) = Z*C :=
        johansen_permanent_correction_in_lag_span Y Gp Apᵀ ω
    funext t j
    have ht := congrFun (hPerm t.val) j
    change X t j = X' t j-(Z*C) t j
    rw [← hL]
    simp only [X,X',D,u,Y₀,hCorr,WithLp.ofLp_zero,Matrix.mulVec_zero,smul_zero,add_zero,
      Pi.add_apply,Pi.sub_apply] at ht ⊢
    linarith
  refine ⟨?_,?_⟩
  · rw [hM,hX,johansen_short_residualize_sub_lag_span Z X' C hZ]
  · let C' : Matrix (Fin p × Fin m) (Fin m) ℝ := fun j i => Gp j.1 i j.2
    have hU : U = S*Aᵀ+Z*C'+Eobs :=
      johansen_observed_none_response (fun t => Y t ω) (fun t => e t ω) A B Gp hRec
    have hMZ : (johansenResidualizer Z)*Z = 0 := by
      rw [johansenResidualizer,Matrix.sub_mul,Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ),Matrix.mul_one,sub_self]
    rw [hM,hU,hE,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc (johansenResidualizer Z) S,
      ← Matrix.mul_assoc (johansenResidualizer Z) Z,hMZ,Matrix.zero_mul,add_zero]

end Hansen_METRICS.Ch16
