import Hansen_METRICS.Ch16.JohansenObservedState
import Hansen_METRICS.Ch16.JohansenBNDelays
import Hansen_METRICS.Ch16.JohansenStationaryLagGram
import Hansen_METRICS.Ch16.JohansenSampleBlocks

/-! Joint indexing of the cointegrating and lagged-difference columns. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Continuous linear action of a real rectangular matrix on Euclidean vectors. -/
def johansenRectangularCLM {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j, C i j • EuclideanSpace.proj (𝕜:=ℝ) j)

theorem johansen_rectangular_CLM_apply {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (johansenRectangularCLM C x).ofLp = C *ᵥ x.ofLp := by
  funext i
  simp [johansenRectangularCLM,Matrix.mulVec,dotProduct]

/-- ECON Theorem 16.22. Cointegrating coordinates followed by the lagged differences, in lag
and response-coordinate order. -/
def johansenStationaryIndex (r p m : ℕ) : Fin r ⊕ (Fin p × Fin m) ≃ Fin (r+p*m) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- ECON Theorem 16.22. The lags used to obtain the stationary columns from the rotated state. -/
def johansenStationaryLag {p : ℕ} : Option (Fin p × Bool) → ℕ
  | none => 0
  | some (j,false) => j.val
  | some (j,true) => j.val+1

/-- ECON Theorem 16.22. The zero delay in the cointegrating rows and the two delays in each
lagged-difference row. -/
def johansenStationaryCoefficient {m r p : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (j : Option (Fin p × Bool)) : Matrix (Fin (r+p*m)) (Fin m) ℝ :=
  fun u i => match (johansenStationaryIndex r p m).symm u, j with
    | Sum.inl k, none => B i k
    | Sum.inr (k,l), some (j,false) => if k=j then (1 : Matrix (Fin m) (Fin m) ℝ) l i else 0
    | Sum.inr (k,l), some (j,true) => if k=j then -(grangerProjection B) l i else 0
    | _, _ => 0

/-- ECON Theorem 16.22. The stationary column stack as observed through a finite linear
transformation of delayed rotated states. -/
def johansenStackStationary {Ω : Type*} {m r p : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (V : VectorSeries Ω m) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin (r+p*m)) :=
  ∑ j : Option (Fin p × Bool), johansenRectangularCLM (johansenStationaryCoefficient B j)
    (V (t-johansenStationaryLag j) ω)

private theorem johansen_stationary_lag_le {p : ℕ} (j : Option (Fin p × Bool)) :
    johansenStationaryLag j ≤ p := by
  rcases j with _ | ⟨j,_|_⟩
  · exact Nat.zero_le _
  · exact j.isLt.le
  · exact j.isLt

theorem johansen_stack_stationary_cointegrating {Ω : Type*} {m r p : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ) (V : VectorSeries Ω m) (t : ℤ) (ω : Ω) (i : Fin r) :
    (johansenStackStationary (p:=p) B V t ω).ofLp (johansenStationaryIndex r p m (Sum.inl i)) =
      (Bᵀ *ᵥ (V t ω).ofLp) i := by
  unfold johansenStackStationary
  rw [WithLp.ofLp_sum,Finset.sum_apply,Fintype.sum_option]
  simp [johansen_rectangular_CLM_apply,johansenStationaryCoefficient,
    Matrix.mulVec,dotProduct,johansenStationaryLag]

theorem johansen_stack_stationary_difference {Ω : Type*} {m r p : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ) (V : VectorSeries Ω m) (t : ℤ) (ω : Ω) (j : Fin p) (i : Fin m) :
    (johansenStackStationary (p:=p) B V t ω).ofLp (johansenStationaryIndex r p m (Sum.inr (j,i))) =
      (V (t-j.val) ω - Matrix.toEuclideanCLM (𝕜:=ℝ) (grangerProjection B)
        (V (t-j.val-1) ω)).ofLp i := by
  have hTime : t-((j.val+1:ℕ):ℤ) = t-j.val-1 := by push_cast; omega

  have hI (k : Fin p) :
      (∑ l : Fin m, (if j=k then (1 : Matrix (Fin m) (Fin m) ℝ) i l else 0) *
        (V (t-k.val) ω).ofLp l) = if k=j then (V (t-j.val) ω).ofLp i else 0 := by
    by_cases h : k=j
    · subst k
      simp only [ite_true]
      change ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ (V (t-j.val) ω).ofLp) i = _
      rw [Matrix.one_mulVec]
    · simp [h,Ne.symm h]
  have hJ (k : Fin p) :
      (∑ l : Fin m, (if j=k then -(grangerProjection B) i l else 0) *
        (V (t-((k.val+1:ℕ):ℤ)) ω).ofLp l) =
      if k=j then -(∑ l : Fin m, (grangerProjection B) i l*(V (t-j.val-1) ω).ofLp l) else 0 := by
    by_cases h : k=j
    · subst k
      rw [hTime]
      simp [neg_mul]
    · simp [h,Ne.symm h]
  unfold johansenStackStationary
  rw [WithLp.ofLp_sum,Finset.sum_apply,Fintype.sum_option,Fintype.sum_prod_type]
  rw [WithLp.ofLp_sub,Pi.sub_apply,Matrix.ofLp_toEuclideanCLM]
  simp only [Fintype.sum_bool,johansen_rectangular_CLM_apply,Matrix.mulVec,dotProduct,
    johansenStationaryCoefficient,Equiv.symm_apply_apply,zero_mul,sum_const_zero,zero_add,
    johansenStationaryLag,hI,hJ,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  abel_nf

/-- ECON Theorem 16.22. The cointegrating coordinates selected from the stationary stack. -/
def johansenCointegrationSelector (r p m : ℕ) : Matrix (Fin (r+p*m)) (Fin r) ℝ :=
  fun i j => if i=johansenStationaryIndex r p m (Sum.inl j) then 1 else 0

/-- ECON Theorem 16.22. The lagged differences selected from the stationary stack. -/
def johansenLagSelector (r p m : ℕ) : Matrix (Fin (r+p*m)) (Fin (p*m)) ℝ :=
  fun i j => if i=johansenStationaryIndex r p m (Sum.inr (finProdFinEquiv.symm j)) then 1 else 0

theorem johansen_select_cointegration {n r p m : ℕ} (W : Matrix (Fin n) (Fin (r+p*m)) ℝ)
    (i : Fin n) (j : Fin r) :
    (W*johansenCointegrationSelector r p m) i j = W i (johansenStationaryIndex r p m (Sum.inl j)) := by
  simp only [Matrix.mul_apply,johansenCointegrationSelector,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem johansen_select_lag {n r p m : ℕ} (W : Matrix (Fin n) (Fin (r+p*m)) ℝ)
    (i : Fin n) (j : Fin (p*m)) :
    (W*johansenLagSelector r p m) i j = W i (johansenStationaryIndex r p m (Sum.inr (finProdFinEquiv.symm j))) := by
  simp only [Matrix.mul_apply,johansenLagSelector,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Hansen_METRICS.Ch16
