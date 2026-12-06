import Hansen_METRICS.Ch16.JohansenStationaryStack
import Hansen_METRICS.Ch16.JohansenStationarySchurGram

/-! Positive population stationary blocks for the lagged Johansen design. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The joint stationary cointegration and lag design has positive
population Gram under a positive definite innovation covariance. -/
theorem johansen_stationary_stack_gram_posDef {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} {e V R : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (hAdapt : ∀ t, StronglyMeasurable[F t] (V t))
    (hV : ∀ t, MemLp (V t) 2 P)
    (hRec : ∀ t, V t =ᵐ[P] fun ω => e t ω + R t ω)
    (hR : ∀ t, AEStronglyMeasurable[F (t-1)] (R t) P)
    (B : Matrix (Fin m) (Fin r) ℝ) (hB : B.rank = r) (t : ℤ) :
    let W (ω : Ω) := (johansenStackStationary (p:=p) B V t ω).ofLp
    (Ch02.gramMatrix P W).PosDef := by
  intro W
  let I := johansenStationaryIndex r p m
  let emb : Fin (r+p*m) → Fin r ⊕ (Fin p × Fin m) ⊕ Unit :=
    fun j => Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) (I.symm j)
  have hInj : Function.Injective emb := by
    intro i j he
    apply I.symm.injective
    rcases hi : I.symm i with i'|i' <;> rcases hj : I.symm j with j'|j' <;>
      simp_all [emb]
  let D (k : ℤ) (ω : Ω) := V k ω - Matrix.toEuclideanCLM (𝕜:=ℝ) (grangerProjection B) (V (k-1) ω)
  let X (ω : Ω) : Fin r ⊕ (Fin p × Fin m) ⊕ Unit → ℝ :=
    Sum.elim (fun j => (Bᵀ *ᵥ (V t ω).ofLp) j)
      (Sum.elim (fun j => (D (t-j.1.val) ω).ofLp j.2) (fun _ => 1))
  have hPos : (Ch02.gramMatrix P X).PosDef :=
    johansen_stationary_augmented_gram_posDef hM hCov hAdapt hV hRec hR B hB t
  have hW (ω : Ω) (i : Fin (r+p*m)) : W ω i = X ω (emb i) := by
    obtain ⟨j,rfl⟩ := I.surjective i
    rcases j with j|⟨j,k⟩
    · simpa only [I,emb,X,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using
        johansen_stack_stationary_cointegrating (p:=p) B V t ω j
    · have ht : t-(j.val:ℤ)-1 = (t-j.val)-1 := rfl
      simpa only [I,emb,X,D,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,Sum.elim_inl,ht] using
        johansen_stack_stationary_difference B V t ω j k
  have he : Ch02.gramMatrix P W = (Ch02.gramMatrix P X).submatrix emb emb := by
    funext i j
    simp only [Ch02.gramMatrix,Matrix.submatrix_apply,Matrix.of_apply,hW]
  rw [he]
  exact hPos.submatrix hInj


private theorem johansen_selected_gram {s u v : ℕ}
    (C : Matrix (Fin s) (Fin s) ℝ) (ι : Fin u → Fin s) (κ : Fin v → Fin s) :
    let U : Matrix (Fin s) (Fin u) ℝ := fun i j => if i=ι j then 1 else 0
    let V : Matrix (Fin s) (Fin v) ℝ := fun i j => if i=κ j then 1 else 0
    Uᵀ*C*V = C.submatrix ι κ := by
  intro U V
  have hU (i : Fin u) (j : Fin s) : (Uᵀ*C) i j = C (ι i) j := by
    change (∑ k : Fin s, (if k=ι i then (1:ℝ) else 0)*C k j) = _
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  funext i j
  change (∑ k : Fin s, (Uᵀ*C) i k*(if k=κ j then (1:ℝ) else 0)) = C (ι i) (κ j)
  simp only [hU,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- ECON Theorem 16.22. Both the population short Gram and the residual cointegration Gram
are positive definite for the exact selectors from the stationary stack. -/
theorem johansen_stationary_stack_selected_grams {r p m : ℕ}
    (C : Matrix (Fin (r+p*m)) (Fin (r+p*m)) ℝ) (hC : C.PosDef) :
    let Z := johansenLagSelector r p m
    let S := johansenCointegrationSelector r p m
    (Zᵀ*C*Z).PosDef ∧ (Sᵀ*C*S-(Sᵀ*C*Z)*(Zᵀ*C*Z)⁻¹*(Zᵀ*C*S)).PosDef := by
  intro Z S
  let i (j : Fin r) := johansenStationaryIndex r p m (Sum.inl j)
  let k (j : Fin (p*m)) := johansenStationaryIndex r p m (Sum.inr (finProdFinEquiv.symm j))
  have hZ : Zᵀ*C*Z = C.submatrix k k := johansen_selected_gram C k k
  have hS : Sᵀ*C*S = C.submatrix i i := johansen_selected_gram C i i
  have hCross : Sᵀ*C*Z = C.submatrix i k := johansen_selected_gram C i k
  have hCross' : Zᵀ*C*S = C.submatrix k i := johansen_selected_gram C k i
  let E : Fin r ⊕ Fin (p*m) ≃ Fin (r+p*m) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm).trans (johansenStationaryIndex r p m)
  let C' := C.submatrix E E
  have hBlock : C' = Matrix.fromBlocks (Sᵀ*C*S) (Sᵀ*C*Z) (Zᵀ*C*S) (Zᵀ*C*Z) := by
    rw [hZ,hS,hCross,hCross']
    funext l j
    cases l <;> cases j <;> rfl
  have hCrossT : (Sᵀ*C*Z)ᵀ = Zᵀ*C*S := by
    have ht : Cᵀ = C := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,ht,Matrix.mul_assoc]
  have hP := hC.submatrix E.injective
  change C'.PosDef at hP
  rw [hBlock,← hCrossT] at hP
  refine ⟨?_,?_⟩
  · rw [hZ]
    exact hC.submatrix ((johansenStationaryIndex r p m).injective.comp
      (Sum.inr_injective.comp finProdFinEquiv.symm.injective))
  · rw [← hCrossT]
    exact johansen_stationary_schur_posDef _ _ _ hP


end Hansen_METRICS.Ch16
