import Hansen_METRICS.Ch16.JohansenAugmentedStackGeometry
import Hansen_METRICS.Ch16.ADFPerturbation

/-! Probability limits of the stationary stack with an unrestricted intercept. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The population Gram of a centered stationary stack with an intercept. -/
def johansenInterceptAugmentedGram {s : ℕ} (C : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin (s+1)) (Fin (s+1)) ℝ :=
  (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private theorem johansen_matrix_entries_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s m : ℕ} {X : ℕ → Ω → Matrix (Fin s) (Fin m) ℝ}
    (C : Matrix (Fin s) (Fin m) ℝ)
    (h : ∀ i j, TendstoInMeasure P (fun n ω => X n ω i j) atTop (fun _ => C i j)) :
    TendstoInMeasure P X atTop (fun _ => C) := by
  let f (z : Fin s → Fin m → ℝ) : Matrix (Fin s) (Fin m) ℝ := Matrix.of z
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply i)
  have hF : TendstoInMeasure P (fun n ω i j => X n ω i j) atTop (fun _ i j => C i j) :=
    adf_tendstoInMeasure_pi fun i => adf_tendstoInMeasure_pi fun j => h i j
  exact tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt hF

set_option maxHeartbeats 1400000 in
/-- ECON Theorem 16.22. Appending an intercept preserves the stationary innovation score
limit and appends a unit population Gram block. -/
theorem johansen_augmented_stationary_blocks_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m s : ℕ}
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin s) (Fin s) ℝ)
    (hG : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((W n ω)ᵀ*W n ω)) i j) atTop (fun _ => C i j))
    (hF : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((W n ω)ᵀ*E n ω)) i j) atTop (fun _ => 0))
    (hW : ∀ i, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹*∑ t : Fin n,W n ω t i)
      atTop (fun _ => 0))
    (hE : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹*∑ t : Fin n,E n ω t j)
      atTop (fun _ => 0)) :
    let Z (n : ℕ) (ω : Ω) := johansenStationaryStackWithIntercept (W n ω)
    TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((Z n ω)ᵀ*Z n ω),(n:ℝ)⁻¹ • ((Z n ω)ᵀ*E n ω)))
      atTop (fun _ => (johansenInterceptAugmentedGram C,0)) := by
  intro Z
  let e : (Fin s ⊕ Fin 1) ≃ Fin (s+1) := finSumFinEquiv
  have hSt (n : ℕ) (ω : Ω) (i : Fin s) (t : Fin n) : Z n ω t (e (Sum.inl i)) = W n ω t i := by
    simp only [Z,johansenStationaryStackWithIntercept,Matrix.submatrix_apply,id_eq,e,
      Equiv.symm_apply_apply]
    rfl
  have hDet (n : ℕ) (ω : Ω) (i : Fin 1) (t : Fin n) : Z n ω t (e (Sum.inr i)) = 1 := by
    change (Matrix.fromCols (W n ω) (fun _ _ => 1 : Matrix (Fin n) (Fin 1) ℝ)) t
      (e.symm (e (Sum.inr i))) = 1
    rw [e.symm_apply_apply]
    rfl
  have hAug : TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((Z n ω)ᵀ*Z n ω))
      atTop (fun _ => johansenInterceptAugmentedGram C) := by
    apply johansen_matrix_entries_tendstoInMeasure
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    have hC (i j : Fin s ⊕ Fin 1) : johansenInterceptAugmentedGram C (e i) (e j) =
        Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
      simp only [johansenInterceptAugmentedGram,Matrix.submatrix_apply,e,Equiv.symm_apply_apply]
    cases i with
    | inl i => cases j with
      | inl j =>
        simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
          hSt,hC,Matrix.fromBlocks_apply₁₁] using hG i j
      | inr j =>
        simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
          hSt,hDet,hC,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,mul_one] using hW i
    | inr i => cases j with
      | inl j =>
        simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
          hSt,hDet,hC,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply,one_mul] using hW j
      | inr j =>
        have hOne : (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = 1 := by
          rw [Subsingleton.elim i j]
          exact Matrix.one_apply_eq _
        have hConst : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (1:ℝ)) atTop (fun _ => 1) := by
          rw [tendstoInMeasure_iff_dist]
          intro ε hε
          simp [hε.not_ge]
        let g (n : ℕ) (ω : Ω) := ((n:ℝ)⁻¹ • ((Z n ω)ᵀ*Z n ω)) (e (Sum.inr i)) (e (Sum.inr j))
        have hg : ∀ᶠ n in atTop, (fun _ : Ω => (1:ℝ)) =ᵐ[P] g n := by
          filter_upwards [eventually_gt_atTop 0] with n hn
          apply ae_of_all
          intro ω
          simp only [g,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
            hDet,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
          exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')).symm
        have hLim : TendstoInMeasure P g atTop (fun _ => 1) := TendstoInMeasure.congr' hg EventuallyEq.rfl hConst
        simpa only [g,hC,Matrix.fromBlocks_apply₂₂,hOne] using hLim
  have hScore : TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((Z n ω)ᵀ*E n ω))
      atTop (fun _ => 0) := by
    apply johansen_matrix_entries_tendstoInMeasure
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i =>
      simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hSt,Matrix.zero_apply] using hF i j
    | inr i =>
      simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hDet,one_mul,Matrix.zero_apply]
        using hE j
  exact tendstoInMeasure_prodMk_const hAug hScore

end Hansen_METRICS.Ch16
