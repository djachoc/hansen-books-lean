import Hansen_METRICS.Ch16.JohansenTraceApproximation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact covariance congruences and reciprocal roots for the Johansen pencil. -/

noncomputable section
open Matrix Finset
open scoped Matrix
namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The reciprocal root map turns nonincreasing, nonnegative generalized roots
into nondecreasing roots in the unit interval. -/
theorem johansen_reciprocal_root_order {ι : Type*} [Preorder ι]
    {u : ι → ℝ} (hOrd : Antitone u) (hNonneg : ∀ i, 0 ≤ u i)
    {c : ℝ} (hc : 0 ≤ c) :
    Monotone (fun i => (1+c*u i)⁻¹) ∧
      ∀ i, (1+c*u i)⁻¹ ∈ Set.Icc (0:ℝ) 1 := by
  have hb (i : ι) : 1 ≤ 1+c*u i := by linarith [mul_nonneg hc (hNonneg i)]
  have hp (i : ι) : 0 < 1+c*u i := zero_lt_one.trans_le (hb i)
  refine ⟨fun i j hij => ?_, fun i => ⟨(inv_pos.mpr (hp i)).le, ?_⟩⟩
  · apply inv_anti₀ (hp j)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hOrd hij) hc)
  · exact inv_le_one_of_one_le₀ (hb i)

private theorem diagonal_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (lam : ι → ℝ) :
    Matrix.diagonal (fun i => 1+c*lam i) = 1 + c • Matrix.diagonal lam := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private theorem diagonal_mul_inv_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (hβ : ∀ i, β i ≠ 0) :
    Matrix.diagonal β * Matrix.diagonal (fun i => (β i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal']
  convert Matrix.diagonal_one (α := ℝ) using 2
  funext i
  exact mul_inv_cancel₀ (hβ i)

private theorem matrix_isUnit_transpose_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : IsUnit D) : IsUnit Dᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det D).1 hD

/-- ECON Theorem 16.22. For any invertible change of coordinates, the normalized reciprocal
pencil has roots exactly (1 + c lam)⁻¹. The congruence can balance two blocks
whose sample rates differ. -/
theorem johansen_reciprocal_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q G D V : Matrix ι ι ℝ) (lam : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hD : IsUnit D) (hNorm : Vᵀ*G*V = 1)
    (hEig : Q*V = G*V*Matrix.diagonal lam) (hNonneg : ∀ i, 0 ≤ lam i) :
    let M := Dᵀ*(c • Q+G)*D
    let N := Dᵀ*G*D
    let W := D⁻¹*V
    IsUnit M ∧ IsUnit W ∧ M⁻¹*N*W =
      W*Matrix.diagonal (fun i => (1+c*lam i)⁻¹) := by
  intro M N W
  have hNorm' : IsUnit (Vᵀ*G*V) := hNorm ▸ isUnit_one
  have hV : IsUnit V := isUnit_of_mul_isUnit_right hNorm'
  have hG : IsUnit G := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hNorm')
  have hDT : IsUnit Dᵀ := matrix_isUnit_transpose_of_isUnit hD
  have hN : IsUnit N := (hDT.mul hG).mul hD
  have hDinv : IsUnit D⁻¹ := isUnit_of_mul_isUnit_right
    ((Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).1 hD)).symm ▸ isUnit_one)
  have hW : IsUnit W := hDinv.mul hV
  let β (i : ι) := 1+c*lam i
  have hβ (i : ι) : β i ≠ 0 := by
    have hh := mul_nonneg hc (hNonneg i)
    dsimp only [β]
    linarith
  have hB : IsUnit (Matrix.diagonal β) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hβ i).isUnit
  have hBase : (c • Q + G)*V = G*V*Matrix.diagonal β := by
    rw [Matrix.add_mul, smul_mul_assoc, hEig, show Matrix.diagonal β = _ from diagonal_add_smul c lam,
      Matrix.mul_add, Matrix.mul_one, mul_smul_comm, add_comm]
  have hDW : D*W = V := by
    dsimp only [W]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hD),
      Matrix.one_mul]
  have hMW : M*W = N*W*Matrix.diagonal β := by
    dsimp only [M,N]
    rw [Matrix.mul_assoc _ D W, Matrix.mul_assoc _ D W, hDW]
    rw [Matrix.mul_assoc, hBase]
    simp only [Matrix.mul_assoc]
  have hM : IsUnit M := isUnit_of_mul_isUnit_left (hMW ▸ (hN.mul hW).mul hB)
  let Γ := Matrix.diagonal (fun i => (β i)⁻¹)
  have hDiag : Matrix.diagonal β * Γ = 1 := diagonal_mul_inv_diagonal β hβ
  refine ⟨hM,hW,?_⟩
  calc
    M⁻¹*N*W = (((M⁻¹*N)*W)*Matrix.diagonal β)*Γ := by
      rw [Matrix.mul_assoc _ (Matrix.diagonal β) Γ, hDiag, Matrix.mul_one]
    _ = (M⁻¹*(M*W))*Γ := by
      have he : ((M⁻¹*N)*W)*diagonal β = M⁻¹*(N*W*diagonal β) := by
        simp only [Matrix.mul_assoc]
      rw [he, ← hMW]
    _ = W*Γ := by
      rw [← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
        Matrix.one_mul]

/-- ECON Theorem 16.22. Positive definite innovation and Gram blocks make the limiting reciprocal
pencil invertible, with zero stationary block and an explicit Schur block. -/
theorem johansen_reciprocal_limit_blocks {i j : Type*}
    [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (A : Matrix i i ℝ) (B : Matrix i j ℝ) (C : Matrix j i ℝ)
    (D G : Matrix j j ℝ)
    (hA : IsUnit A) (hS : IsUnit (D+G-C*A⁻¹*B)) :
    let M := Matrix.fromBlocks A B C (D+G)
    let N := Matrix.fromBlocks (0 : Matrix i i ℝ) (0 : Matrix i j ℝ) (0 : Matrix j i ℝ) G
    let E := (D+G-C*A⁻¹*B)⁻¹*G
    IsUnit M ∧ M⁻¹*N = Matrix.fromBlocks 0 (-(A⁻¹*B*E)) 0 E := by
  intro M N E
  let T := Matrix.fromBlocks (1 : Matrix i i ℝ) 0 (-(C*A⁻¹)) (1 : Matrix j j ℝ)
  have hAi := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hTM : T*M = Matrix.fromBlocks A B 0 (D+G-C*A⁻¹*B) := by
    simp only [T,M,Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, sub_eq_add_neg]
    have h0 : C * A⁻¹ * A = C := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAi, Matrix.mul_one]
    rw [h0, neg_add_cancel]
    abel_nf
  have hM : IsUnit M := by
    have hU : IsUnit (T*M) := by
      rw [hTM, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
      exact hAi.mul ((Matrix.isUnit_iff_isUnit_det _).1 hS)
    exact isUnit_of_mul_isUnit_right hU
  refine ⟨hM,?_⟩
  let R : Matrix (i ⊕ j) (i ⊕ j) ℝ := Matrix.fromBlocks 0 (-(A⁻¹*B*E)) 0 E
  have hEq : M*R = N := by
    dsimp only [M,N,R]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_neg]
    have hz : A*(A⁻¹*B*E) = B*E := calc
      _ = (A*A⁻¹)*B*E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hAi, Matrix.one_mul]
    rw [hz, neg_add_cancel]
    have hW : (D+G)*E - (C*A⁻¹*B)*E = G := by
      rw [← Matrix.sub_mul]
      dsimp only [E]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS),
        Matrix.one_mul]
    rw [show -(C*(A⁻¹*B*E)) + (D+G)*E = (D+G)*E - (C*A⁻¹*B)*E by
      simp only [Matrix.mul_assoc]; abel_nf, hW]
  change M⁻¹*N = R
  rw [← hEq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
    Matrix.one_mul]

end Hansen_METRICS.Ch16
