import Hansen_METRICS.Ch16.ADFLagCross

/-! Tight mixed moments with affine deterministic columns appended. -/

noncomputable section

open Matrix Finset Filter MeasureTheory
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The product of the inverse sample size and its square root. -/
theorem johansen_sqrt_scale (n : ℕ) :
    (n:ℝ)⁻¹*Real.sqrt (n:ℝ) = (Real.sqrt (n:ℝ))⁻¹ := by
  by_cases hn : n=0
  · simp [hn]
  · have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
    have hs2 : (Real.sqrt (n:ℝ))^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      _ = ((Real.sqrt (n:ℝ))^2)⁻¹*Real.sqrt (n:ℝ) :=
        congrArg (fun x : ℝ => x⁻¹*Real.sqrt (n:ℝ)) hs2.symm
      _ = _ := by rw [← inv_pow,pow_two,mul_assoc,inv_mul_cancel₀ hs,mul_one]

/-- ECON Theorem 16.22. An arbitrary fixed recoding of the stochastic walk, augmented by
affine deterministic columns, has tight mixed moments with the
stationary design whenever the original mixed moments and affine
stationary means are tight. -/
theorem johansen_affine_augmented_mixed_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s d k l : ℕ}
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (V : Matrix (Fin k) (Fin d) ℝ) (a b : Fin l → ℝ)
    (hK : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j))
    (hA : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ t : Fin n, (a i+b i*((t.val:ℝ)/(n:ℝ)))*W n ω t j)) :
    let Z (n : ℕ) (_ω : Ω) : Matrix (Fin n) (Fin l) ℝ := fun t j =>
      Real.sqrt (n:ℝ)*(a j+b j*((t.val:ℝ)/(n:ℝ)))
    let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (k+l)) ℝ :=
      (Matrix.fromCols (X n ω*Vᵀ) (Z n ω)).submatrix id finSumFinEquiv.symm
    ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X' n ω)ᵀ*W n ω)) i j) := by
  intro Z X' i j
  let q : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  obtain ⟨i,rfl⟩ := q.surjective i
  cases i with
  | inl i =>
    have h := adf_boundedInProb_sum univ
      (fun k n ω => V i k*((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) k j)
      (fun k _ => (hK k j).const_mul (V i k))
    apply h.mono
    apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro ω
    apply le_of_eq
    apply congrArg abs
    have hI (t : Fin n) : X' n ω t (q (Sum.inl i)) = (X n ω*Vᵀ) t i := by
      simp only [X',Matrix.submatrix_apply,q,Equiv.symm_apply_apply,id_eq,Matrix.fromCols_apply_inl]
    have hM : ((X n ω*Vᵀ)ᵀ*W n ω) = V*((X n ω)ᵀ*W n ω) := by
      rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    have hE : ((X' n ω)ᵀ*W n ω) (q (Sum.inl i)) j =
        ((X n ω*Vᵀ)ᵀ*W n ω) i j := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,hI]
    calc
      _ = ((n:ℝ)⁻¹ • ((X n ω*Vᵀ)ᵀ*W n ω)) i j := by simp only [Matrix.smul_apply,hE]
      _ = _ := by rw [hM,← Matrix.mul_smul,Matrix.mul_apply]
  | inr i =>
    apply (hA i j).mono
    apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro ω
    apply le_of_eq
    apply congrArg abs
    have hI (t : Fin n) : X' n ω t (q (Sum.inr i)) = Z n ω t i := by
      simp only [X',Matrix.submatrix_apply,q,Equiv.symm_apply_apply,id_eq,Matrix.fromCols_apply_inr]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hI,Z]
    simp_rw [mul_assoc]
    rw [← mul_sum,← mul_assoc,johansen_sqrt_scale]

end Hansen_METRICS.Ch16
