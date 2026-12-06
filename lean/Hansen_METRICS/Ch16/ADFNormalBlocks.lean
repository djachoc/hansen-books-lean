import Hansen_METRICS.Ch16.ADFMixedNormalEquation

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

private def adfColumnEquiv (q : ℕ) : Fin (q+1) ≃ ADFColumn q :=
  (Fin.castOrderIso (by simp [DFDeterministic.columns]; omega)).toEquiv

private theorem adfColumnEquiv_zero (q : ℕ) : adfColumnEquiv q 0 = 0 := Fin.ext rfl
private theorem adfColumnEquiv_succ {q : ℕ} (j : Fin q) :
    adfColumnEquiv q j.succ = adfShortRunColumn q j := Fin.ext rfl

theorem adfColumn_cases {q : ℕ} {p : ADFColumn q → Prop} (h₀ : p 0)
    (hₛ : ∀ j : Fin q, p (adfShortRunColumn q j)) : ∀ i, p i := by
  intro i
  obtain ⟨j,rfl⟩ := (adfColumnEquiv q).surjective i
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [adfColumnEquiv_zero] using h₀
  · simpa only [adfColumnEquiv_succ] using hₛ j

/-- ECON Theorem 16.13. Pack a scalar followed by the short-run vector in the design order. -/
def adfVecPack {q : ℕ} (a : ℝ) (v : Fin q → ℝ) : ADFColumn q → ℝ :=
  Fin.cons a v ∘ (adfColumnEquiv q).symm

@[simp] theorem adfVecPack_zero {q : ℕ} (a : ℝ) (v : Fin q → ℝ) :
    adfVecPack a v 0 = a := by
  have h := (adfColumnEquiv q).symm_apply_apply 0
  rw [adfColumnEquiv_zero] at h
  simp only [adfVecPack, Function.comp_apply, h, Fin.cons_zero]

@[simp] theorem adfVecPack_short {q : ℕ} (a : ℝ) (v : Fin q → ℝ) (j : Fin q) :
    adfVecPack a v (adfShortRunColumn q j) = v j := by
  rw [← adfColumnEquiv_succ]
  simp only [adfVecPack, Function.comp_apply, Equiv.symm_apply_apply, Fin.cons_succ]

/-- ECON Theorem 16.13. Pack the level, cross and short-run blocks in the design order. -/
def adfGramPack {q : ℕ} (a : ℝ) (v : Fin q → ℝ) (Q : Fin q → Fin q → ℝ) :
    Matrix (ADFColumn q) (ADFColumn q) ℝ :=
  fun i => Fin.cases (adfVecPack a v) (fun j => adfVecPack (v j) (Q j))
    ((adfColumnEquiv q).symm i)

@[simp] theorem adfGramPack_zero {q : ℕ} (a : ℝ) (v : Fin q → ℝ)
    (Q : Fin q → Fin q → ℝ) (i : ADFColumn q) :
    adfGramPack a v Q 0 i = adfVecPack a v i := by
  have h := (adfColumnEquiv q).symm_apply_apply 0
  rw [adfColumnEquiv_zero] at h
  simp only [adfGramPack, h, Fin.cases_zero]

@[simp] theorem adfGramPack_short {q : ℕ} (a : ℝ) (v : Fin q → ℝ)
    (Q : Fin q → Fin q → ℝ) (j : Fin q) (i : ADFColumn q) :
    adfGramPack a v Q (adfShortRunColumn q j) i = adfVecPack (v j) (Q j) i := by
  rw [← adfColumnEquiv_succ]
  simp only [adfGramPack, Equiv.symm_apply_apply, Fin.cases_succ]

theorem adfVecPack_continuous {q : ℕ} {A : Type*} [TopologicalSpace A]
    {a : A → ℝ} {v : A → Fin q → ℝ} (ha : Continuous a) (hv : Continuous v) :
    Continuous (fun x => adfVecPack (a x) (v x)) := by
  refine continuous_pi (adfColumn_cases ?_ fun i => ?_)
  · simpa only [adfVecPack_zero] using ha
  · have hi : Continuous (fun x => v x i) := (continuous_apply i).comp hv
    change Continuous (fun x => adfVecPack (a x) (v x) (adfShortRunColumn q i))
    simp_rw [adfVecPack_short]
    exact hi

theorem adfGramPack_continuous {q : ℕ} {A : Type*} [TopologicalSpace A]
    {a : A → ℝ} {v : A → Fin q → ℝ} {Q : A → Fin q → Fin q → ℝ}
    (ha : Continuous a) (hv : Continuous v) (hQ : Continuous Q) :
    Continuous (fun x => adfGramPack (a x) (v x) (Q x)) := by
  apply continuous_pi
  apply adfColumn_cases
  · change Continuous (fun x => adfGramPack (a x) (v x) (Q x) 0)
    have h : (fun x => adfGramPack (a x) (v x) (Q x) 0) =
        (fun x => adfVecPack (a x) (v x)) := by
      funext x j
      exact adfGramPack_zero _ _ _ _
    rw [h]
    exact adfVecPack_continuous ha hv
  · intro i
    have hi : Continuous (fun x => v x i) := (continuous_apply i).comp hv
    have hQi : Continuous (fun x => Q x i) := (continuous_apply i).comp hQ
    change Continuous (fun x => adfGramPack (a x) (v x) (Q x) (adfShortRunColumn q i))
    have h : (fun x => adfGramPack (a x) (v x) (Q x) (adfShortRunColumn q i)) =
        (fun x => adfVecPack (v x i) (Q x i)) := by
      funext x j
      exact adfGramPack_short _ _ _ _ _
    rw [h]
    exact adfVecPack_continuous hi hQi

private theorem adf_mulVec_pack {q : ℕ} (a : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ)
    (v : ADFColumn q → ℝ) :
    adfGramPack a 0 Q *ᵥ v =
      adfVecPack (a * v 0) (Q *ᵥ fun j => v (adfShortRunColumn q j)) := by
  funext i
  have hsum (i : ADFColumn q) : (adfGramPack a 0 Q *ᵥ v) i =
      adfGramPack a 0 Q i 0 * v 0 +
        ∑ j : Fin q, adfGramPack a 0 Q i (adfShortRunColumn q j) * v (adfShortRunColumn q j) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (adfColumnEquiv q), Fin.sum_univ_succ]
    simp only [adfColumnEquiv_zero, adfColumnEquiv_succ]
  refine adfColumn_cases (p := fun i => _ = _) ?_ (fun j => ?_) i
  · rw [hsum]
    change a * v 0 + (∑ j : Fin q, (0 : ℝ) * v (adfShortRunColumn q j)) = a * v 0
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
  · rw [hsum]
    change (0 : ℝ) * v 0 + (∑ k : Fin q, Q j k * v (adfShortRunColumn q k)) =
      ∑ k : Fin q, Q j k * v (adfShortRunColumn q k)
    rw [zero_mul, zero_add]

/-- ECON Theorem 16.13. A block-diagonal limit Gram with nonsingular blocks is nonsingular, and
its equilibrium readout divides the level score and applies the inverse short-run Gram. -/
theorem adf_block_diagonal_solution {q : ℕ} {a : ℝ} {Q : Matrix (Fin q) (Fin q) ℝ}
    (ha : a ≠ 0) (hQ : IsUnit Q.det) (b : ℝ) (v : Fin q → ℝ) :
    let M := adfGramPack a 0 Q
    M.det ≠ 0 ∧ adfReadNormalInputs (M, adfVecPack b v) =
      (b / a, WithLp.toLp 2 (Q⁻¹ *ᵥ v)) := by
  intro M
  have hMul (x : ADFColumn q → ℝ) := adf_mulVec_pack a Q x
  have hInj : Function.Injective M.mulVec := by
    intro x y h
    change M *ᵥ x = M *ᵥ y at h
    change adfGramPack a 0 Q *ᵥ x = adfGramPack a 0 Q *ᵥ y at h
    rw [hMul, hMul] at h
    funext i
    refine adfColumn_cases (p := fun i => x i = y i) ?_ (fun j => ?_) i
    · have h₀ := congrFun h 0
      simp only [adfVecPack_zero] at h₀
      exact mul_left_cancel₀ ha h₀
    · have hS : (Q *ᵥ fun k => x (adfShortRunColumn q k)) =
        Q *ᵥ fun k => y (adfShortRunColumn q k) := by
        funext k
        simpa only [adfVecPack_short] using congrFun h (adfShortRunColumn q k)
      exact congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Q).mpr hQ)) hS) j
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)
  refine ⟨hM.ne_zero,?_⟩
  let x := adfVecPack (b/a) (Q⁻¹ *ᵥ v)
  have hEq : M *ᵥ x = adfVecPack b v := by
    rw [show M *ᵥ x = _ from hMul x]
    simp only [x, adfVecPack_zero, adfVecPack_short, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Q hQ, Matrix.one_mulVec]
    congr 1
    field_simp
  have hEq' : M⁻¹ *ᵥ adfVecPack b v = x := by
    rw [← hEq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
  simp only [adfReadNormalInputs, hEq', adfMixedCoefficients, x, adfVecPack_zero, adfVecPack_short]

end Hansen_METRICS.Ch16
