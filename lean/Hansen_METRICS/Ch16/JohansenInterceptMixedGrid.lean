import Hansen_METRICS.Ch16.JohansenAugmentedStackGeometry
import Hansen_METRICS.Ch16.JohansenDemeanedGrid
import Hansen_METRICS.Ch16.JohansenDemeanedMixed

/-! Entrywise mixed moment tightness after demeaning and appending a clock. -/

noncomputable section

open Matrix Finset Filter MeasureTheory
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 700000 in
/-- ECON Theorem 16.22. Each integrated column can be a demeaned stochastic walk or the
centered clock. Its scaled product with the amplified stationary design,
including the sample intercept, remains bounded in probability. -/
theorem johansen_intercept_mixed_grid_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d k s : ℕ}
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (Y : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin k) ℝ)
    (hK : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j))
    (hW : ∀ j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      (Real.sqrt (n:ℝ))⁻¹*∑ t : Fin n,W n ω t j))
    (hX : ∀ i, ADFBoundedInProb P (fun (n : ℕ) ω =>
      (Real.sqrt (n:ℝ))⁻¹*((n:ℝ)⁻¹*∑ t : Fin n,X n ω t i)))
    (hT : ∀ j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      (Real.sqrt (n:ℝ))⁻¹*∑ t : Fin n,(-1/2+1*((t.val:ℝ)/(n:ℝ)))*W n ω t j))
    (hY : ∀ j, (∃ i : Fin d, ∀ (n : ℕ), 0 < n → ∀ (ω : Ω) (t : Fin n),
      Y n ω t j = X n ω t i-(n:ℝ)⁻¹*∑ a : Fin n,X n ω a i) ∨
      (∀ (n : ℕ), 0 < n → ∀ (ω : Ω) (t : Fin n),
        Y n ω t j = Real.sqrt (n:ℝ)*((t.val:ℝ)/(n:ℝ)-1/2))) :
    ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((Y n ω)ᵀ*johansenStationaryStackWithIntercept (W n ω))) i j) := by
  let e : (Fin s ⊕ Fin 1) ≃ Fin (s+1) := finSumFinEquiv
  have hD := johansen_demeaning_preserves_mixed_bounded W X hK hW hX
  have hV : ADFBoundedInProb P (fun (n : ℕ) (_ : Ω) => (-1/2)*(Real.sqrt (n:ℝ))⁻¹) := by
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact (adf_boundedInProb_of_zero (adf_tendstoInMeasure_seq_zero (P:=P) h)).const_mul (-1/2)
  intro i j
  obtain ⟨j,rfl⟩ := e.surjective j
  have hS (n : ℕ) (ω : Ω) (t : Fin n) (i : Fin s) :
      johansenStationaryStackWithIntercept (W n ω) t (e (Sum.inl i)) = W n ω t i := by
    simp only [johansenStationaryStackWithIntercept,Matrix.submatrix_apply,id_eq,e,
      Equiv.symm_apply_apply]
    rfl
  have hI (n : ℕ) (ω : Ω) (t : Fin n) (i : Fin 1) :
      johansenStationaryStackWithIntercept (W n ω) t (e (Sum.inr i)) = 1 := by
    simp only [johansenStationaryStackWithIntercept,Matrix.submatrix_apply,id_eq,e,
      Equiv.symm_apply_apply]
    rfl
  rcases hY i with ⟨i',hY⟩|hY
  · cases j with
    | inl j =>
      apply (hD i' j).mono
      filter_upwards [eventually_gt_atTop 0] with n hn
      apply ae_of_all
      intro ω
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hY n hn,hS]
      exact le_refl _
    | inr j =>
      apply (adf_boundedInProb_const (P:=P) 0).mono
      filter_upwards [eventually_gt_atTop 0] with n hn
      apply ae_of_all
      intro ω
      have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hY n hn,hI,mul_one,
        sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_assoc,mul_inv_cancel₀ hn',one_mul,sub_self,mul_zero,abs_zero,le_refl]
  · cases j with
    | inl j =>
      apply (hT j).mono
      filter_upwards [eventually_gt_atTop 0] with n hn
      apply ae_of_all
      intro ω
      apply le_of_eq
      apply congrArg abs
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hY n hn,hS]
      simp_rw [mul_assoc]
      rw [← mul_sum,← mul_assoc,johansen_sqrt_scale]
      congr 1
      apply sum_congr rfl
      intro t _
      ring
    | inr j =>
      apply hV.mono
      filter_upwards [eventually_gt_atTop 0] with n hn
      apply ae_of_all
      intro ω
      apply le_of_eq
      apply congrArg abs
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hY n hn,hI,mul_one]
      rw [← mul_sum,← mul_assoc,johansen_sqrt_scale]
      have h := johansen_centered_time_left_grid_sum hn
      change (∑ t : Fin n, ((t.val:ℝ)/(n:ℝ)-1/2)) = -(1:ℝ)/2 at h
      rw [h,mul_comm]

end Hansen_METRICS.Ch16
