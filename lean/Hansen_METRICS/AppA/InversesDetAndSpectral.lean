import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
ECON Appendix A, Part A: Trace, Inverses, Determinants, Spectral Theory and Matrix Decompositions.

Formalizes the first group of results of Appendix A (*Matrix Algebra*) of Bruce E. Hansen (2022),
*Econometrics* (`result_A_5_trace_matrix_product` through `result_A_13_singular_value_decomposition`),
together with native Moore-Penrose generalized inverse existence and uniqueness.
-/

noncomputable section

open Matrix Finset Polynomial

namespace Hansen_METRICS.AppA

/-! ### Result (A.5 trace of a matrix product) -/

/-- ECON Result (A.5 trace of a matrix product).
For conformable real matrices `A : Matrix m n ℝ` and `B : Matrix n m ℝ`,
`trace (A * B) = trace (B * A)`. -/
theorem result_A_5_trace_matrix_product {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) :
    Matrix.trace (A * B) = Matrix.trace (B * A) :=
  Matrix.trace_mul_comm A B

/-! ### Result (A.6 basic properties of matrix inverses) -/

private theorem isUnit_nonsing_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hd, Matrix.mul_nonsing_inv A hd⟩, rfl⟩

/-- ECON Result (A.6 basic properties of matrix inverses).
Sum-inverse identities: if square real matrices `A`, `C`, and `A + C` are nonsingular (`IsUnit`),
then `A⁻¹ + C⁻¹` is nonsingular, `(A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹`, and
`A⁻¹ - (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹`. -/
theorem result_A_6_add_inv_identities {n : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℝ} (hA : IsUnit A) (hC : IsUnit C) (hAC : IsUnit (A + C)) :
    IsUnit (A⁻¹ + C⁻¹) ∧
      (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹ ∧
      A⁻¹ - (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹ := by
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdC := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hfac : C * (A⁻¹ + C⁻¹) * A = A + C := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_nonsing_inv C hdC, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdA, Matrix.mul_one, add_comm]
  have hsum_eq : A⁻¹ + C⁻¹ = C⁻¹ * (A + C) * A⁻¹ := by
    calc A⁻¹ + C⁻¹
      _ = 1 * (A⁻¹ + C⁻¹) * 1 := by simp
      _ = (C⁻¹ * C) * (A⁻¹ + C⁻¹) * (A * A⁻¹) := by
        rw [Matrix.nonsing_inv_mul C hdC, Matrix.mul_nonsing_inv A hdA]
      _ = C⁻¹ * (C * (A⁻¹ + C⁻¹) * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * (A + C) * A⁻¹ := by rw [hfac]
  have hSumUnit : IsUnit (A⁻¹ + C⁻¹) := by
    rw [hsum_eq]
    exact ((isUnit_nonsing_inv_of_isUnit hC).mul hAC).mul (isUnit_nonsing_inv_of_isUnit hA)
  have hdSum := (Matrix.isUnit_iff_isUnit_det (A⁻¹ + C⁻¹)).mp hSumUnit
  have h1 : (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹ := by
    rw [← hfac, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have h2 : A⁻¹ - (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹ := by
    rw [h1]
    calc A⁻¹ - A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹
      _ = A⁻¹ * ((A⁻¹ + C⁻¹)⁻¹ * (A⁻¹ + C⁻¹)) - A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹ := by
        rw [Matrix.nonsing_inv_mul (A⁻¹ + C⁻¹) hdSum, Matrix.mul_one]
      _ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹ + A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹ -
            A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹ := by
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹ := add_sub_cancel_right _ _
  exact ⟨hSumUnit, h1, h2⟩

/-- ECON Result (A.6 basic properties of matrix inverses).
For nonsingular `A` and `C`, `A + C` is nonsingular if and only if `A⁻¹ + C⁻¹` is, and then also
`(A + C)⁻¹ = C⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹` (the symmetric Searle and Hua form). -/
theorem result_A_6_add_inv_identities_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℝ} (hA : IsUnit A) (hC : IsUnit C) :
    (IsUnit (A + C) ↔ IsUnit (A⁻¹ + C⁻¹)) ∧
      (IsUnit (A + C) → (A + C)⁻¹ = C⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹) := by
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdC := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hfac : C * (A⁻¹ + C⁻¹) * A = A + C := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_nonsing_inv C hdC, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdA, Matrix.mul_one, add_comm]
  refine ⟨⟨fun hAC => (result_A_6_add_inv_identities hA hC hAC).1, fun hS => ?_⟩, fun hAC => ?_⟩
  · rw [← hfac]
    exact (hC.mul hS).mul hA
  · have h := (result_A_6_add_inv_identities hC hA (by rwa [add_comm])).2.1
    rw [add_comm C A, add_comm C⁻¹ A⁻¹] at h
    exact h

/-- ECON Result (A.6 basic properties of matrix inverses).
Square orthonormal matrix properties: if `Hᵀ * H = 1`, then `H` is nonsingular (`IsUnit H`),
`H⁻¹ = Hᵀ`, `H * Hᵀ = 1`, and `(Hᵀ)⁻¹ = H`. -/
theorem result_A_6_orthonormal_inv {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : Hᵀ * H = 1) :
    IsUnit H ∧ H⁻¹ = Hᵀ ∧ H * Hᵀ = 1 ∧ (Hᵀ)⁻¹ = H := by
  have hdet_mul : H.det * H.det = 1 := by
    have h := congr_arg Matrix.det hH
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  have hdH : IsUnit H.det :=
    isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_mul] at hdet_mul; exact zero_ne_one hdet_mul)
  have huH : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr hdH
  have hinv : H⁻¹ = Hᵀ := by
    calc H⁻¹ = 1 * H⁻¹ := (Matrix.one_mul H⁻¹).symm
      _ = (Hᵀ * H) * H⁻¹ := by rw [hH]
      _ = Hᵀ * (H * H⁻¹) := Matrix.mul_assoc _ _ _
      _ = Hᵀ := by rw [Matrix.mul_nonsing_inv H hdH, Matrix.mul_one]
  have hHHt : H * Hᵀ = 1 := by
    rw [← hinv, Matrix.mul_nonsing_inv H hdH]
  have hdHt : IsUnit Hᵀ.det := by simpa [Matrix.det_transpose] using hdH
  have hHt_inv : (Hᵀ)⁻¹ = H := by
    calc (Hᵀ)⁻¹ = 1 * (Hᵀ)⁻¹ := (Matrix.one_mul _).symm
      _ = (H * Hᵀ) * (Hᵀ)⁻¹ := by rw [hHHt]
      _ = H * (Hᵀ * (Hᵀ)⁻¹) := Matrix.mul_assoc _ _ _
      _ = H := by rw [Matrix.mul_nonsing_inv Hᵀ hdHt, Matrix.mul_one]
  exact ⟨huH, hinv, hHHt, hHt_inv⟩

/-- ECON Result (A.6 basic properties of matrix inverses).
Combined properties of matrix inverses: two-sided inverse, transpose inverse, reverse-order product
inverse, Searle/Hua sum-inverse identities, and square orthonormal matrix inversion. -/
theorem result_A_6_basic_properties_matrix_inverses {n : Type*} [Fintype n] [DecidableEq n] :
    (∀ {A C : Matrix n n ℝ}, IsUnit A → IsUnit C →
      A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧ (A⁻¹)ᵀ = (Aᵀ)⁻¹ ∧ (A * C)⁻¹ = C⁻¹ * A⁻¹) ∧
    (∀ {A C : Matrix n n ℝ}, IsUnit A → IsUnit C → IsUnit (A + C) →
      IsUnit (A⁻¹ + C⁻¹) ∧
        (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹ ∧
        A⁻¹ - (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹) ∧
    (∀ {H : Matrix n n ℝ}, Hᵀ * H = 1 →
      IsUnit H ∧ H⁻¹ = Hᵀ ∧ H * Hᵀ = 1 ∧ (Hᵀ)⁻¹ = H) := by
  refine ⟨?_, fun hA hC hAC => result_A_6_add_inv_identities hA hC hAC,
    fun hH => result_A_6_orthonormal_inv hH⟩
  intro A C hA _
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨Matrix.mul_nonsing_inv A hdA, Matrix.nonsing_inv_mul A hdA,
    Matrix.transpose_nonsing_inv A, Matrix.mul_inv_rev A C⟩

/-! ### Result (A.6 Woodbury matrix identity) -/

/-- ECON Result (A.6 Woodbury matrix identity).
For conformable real matrices `A : Matrix n n ℝ`, `B : Matrix n m ℝ`, `C : Matrix m m ℝ`, and
`D : Matrix m n ℝ`, if `A` and `C + C * D * A⁻¹ * B * C` are nonsingular, then
`(A + B * C * D)⁻¹ = A⁻¹ - A⁻¹ * B * C * (C + C * D * A⁻¹ * B * C)⁻¹ * C * D * A⁻¹`. -/
theorem result_A_6_woodbury_matrix_identity {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m m ℝ)
    (D : Matrix m n ℝ) (hA : IsUnit A) (hM : IsUnit (C + C * D * A⁻¹ * B * C)) :
    (A + B * C * D)⁻¹ =
      A⁻¹ - A⁻¹ * B * C * (C + C * D * A⁻¹ * B * C)⁻¹ * C * D * A⁻¹ :=
  Matrix.add_mul_mul_inv_eq_sub' A B C D hA hM

/-- ECON Result (A.6 Woodbury matrix identity).
Under the hypotheses of `result_A_6_woodbury_matrix_identity` (`A` and
`C + C * D * A⁻¹ * B * C` nonsingular), the middle factor `C` is necessarily nonsingular, the
updated matrix `A + B * C * D` is nonsingular, and the Woodbury identity holds. -/
theorem result_A_6_woodbury_matrix_identity_isUnit {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m m ℝ)
    (D : Matrix m n ℝ) (hA : IsUnit A) (hM : IsUnit (C + C * D * A⁻¹ * B * C)) :
    IsUnit C ∧ IsUnit (A + B * C * D) ∧
      (A + B * C * D)⁻¹ =
        A⁻¹ - A⁻¹ * B * C * (C + C * D * A⁻¹ * B * C)⁻¹ * C * D * A⁻¹ := by
  refine ⟨?_, ?_, result_A_6_woodbury_matrix_identity A B C D hA hM⟩
  · have hfac : C + C * D * A⁻¹ * B * C = C * (1 + D * A⁻¹ * B * C) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [hfac] at hM
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hM
    rw [Matrix.det_mul] at hd
    exact (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_of_mul_isUnit_left hd)
  · obtain ⟨_⟩ := hA.nonempty_invertible
    obtain ⟨ih⟩ := hM.nonempty_invertible
    simp only [← invOf_eq_nonsing_inv] at ih
    let := Matrix.invertibleAddMulMul' A B C D
    exact isUnit_of_invertible _

/-! ### Result (A.6 Sherman-Morrison formula) -/

private theorem vecMulVec_mul_mul_vecMulVec {n : Type*} [Fintype n]
    (u v : n → ℝ) (M : Matrix n n ℝ) :
    Matrix.vecMulVec u v * M * Matrix.vecMulVec u v =
      (v ⬝ᵥ (M *ᵥ u)) • Matrix.vecMulVec u v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem nonsing_inv_eq_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hXY : X * Y = 1) (hYX : Y * X = 1) :
    IsUnit X ∧ X⁻¹ = Y := by
  have hu : IsUnit X := ⟨⟨X, Y, hXY, hYX⟩, rfl⟩
  have hd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hu
  have hinv : X⁻¹ = Y := by
    calc X⁻¹ = X⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = X⁻¹ * (X * Y) := by rw [hXY]
      _ = (X⁻¹ * X) * Y := (Matrix.mul_assoc _ _ _).symm
      _ = Y := by rw [Matrix.nonsing_inv_mul X hd, Matrix.one_mul]
  exact ⟨hu, hinv⟩

/-- ECON Result (A.6 Sherman-Morrison formula).
Rank-one positive update: if `A` is nonsingular and `1 + b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0`, then
`A + vecMulVec b b` is nonsingular with inverse
`A⁻¹ - (1 + b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * vecMulVec b b * A⁻¹)`. -/
theorem result_A_6_sherman_morrison_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : n → ℝ) (hA : IsUnit A) (hb : 1 + b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0) :
    IsUnit (A + Matrix.vecMulVec b b) ∧
      (A + Matrix.vecMulVec b b)⁻¹ =
        A⁻¹ - (1 + b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * Matrix.vecMulVec b b * A⁻¹) := by
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  set M := Matrix.vecMulVec b b
  set s := b ⬝ᵥ (A⁻¹ *ᵥ b)
  set R := A⁻¹ - (1 + s)⁻¹ • (A⁻¹ * M * A⁻¹)
  have hMAM : M * A⁻¹ * M = s • M := vecMulVec_mul_mul_vecMulVec b b A⁻¹
  have hA1 : A * (A⁻¹ * M * A⁻¹) = M * A⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdA, Matrix.one_mul]
  have hM1 : M * (A⁻¹ * M * A⁻¹) = s • (M * A⁻¹) := by
    calc M * (A⁻¹ * M * A⁻¹) = (M * A⁻¹ * M) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (s • M) * A⁻¹ := by rw [hMAM]
      _ = s • (M * A⁻¹) := Matrix.smul_mul s M A⁻¹
  have hA2 : (A⁻¹ * M * A⁻¹) * A = A⁻¹ * M := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdA, Matrix.mul_one]
  have hM2 : (A⁻¹ * M * A⁻¹) * M = s • (A⁻¹ * M) := by
    calc (A⁻¹ * M * A⁻¹) * M = A⁻¹ * (M * A⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (s • M) := by rw [hMAM]
      _ = s • (A⁻¹ * M) := Matrix.mul_smul A⁻¹ s M
  have h1 : (A + M) * R = 1 := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_nonsing_inv A hdA, hA1, hM1]
    have hcomb : (1 + s)⁻¹ • (M * A⁻¹ + s • (M * A⁻¹)) = M * A⁻¹ := by
      have : M * A⁻¹ + s • (M * A⁻¹) = (1 + s) • (M * A⁻¹) := by rw [add_smul, one_smul]
      rw [this, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [hcomb, add_sub_cancel_right]
  have h2 : R * (A + M) = 1 := by
    dsimp only [R]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.nonsing_inv_mul A hdA, hA2, hM2]
    have hcomb : (1 + s)⁻¹ • (A⁻¹ * M + s • (A⁻¹ * M)) = A⁻¹ * M := by
      have : A⁻¹ * M + s • (A⁻¹ * M) = (1 + s) • (A⁻¹ * M) := by rw [add_smul, one_smul]
      rw [this, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [hcomb, add_sub_cancel_right]
  exact nonsing_inv_eq_of_mul_eq_one h1 h2

/-- ECON Result (A.6 Sherman-Morrison formula).
Rank-one negative update (A.2): if `A` is nonsingular and `1 - b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0`, then
`A - vecMulVec b b` is nonsingular with inverse
`A⁻¹ + (1 - b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * vecMulVec b b * A⁻¹)`. -/
theorem result_A_6_sherman_morrison_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : n → ℝ) (hA : IsUnit A) (hb : 1 - b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0) :
    IsUnit (A - Matrix.vecMulVec b b) ∧
      (A - Matrix.vecMulVec b b)⁻¹ =
        A⁻¹ + (1 - b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * Matrix.vecMulVec b b * A⁻¹) := by
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  set M := Matrix.vecMulVec b b
  set s := b ⬝ᵥ (A⁻¹ *ᵥ b)
  set R := A⁻¹ + (1 - s)⁻¹ • (A⁻¹ * M * A⁻¹)
  have hMAM : M * A⁻¹ * M = s • M := vecMulVec_mul_mul_vecMulVec b b A⁻¹
  have hA1 : A * (A⁻¹ * M * A⁻¹) = M * A⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdA, Matrix.one_mul]
  have hM1 : M * (A⁻¹ * M * A⁻¹) = s • (M * A⁻¹) := by
    calc M * (A⁻¹ * M * A⁻¹) = (M * A⁻¹ * M) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (s • M) * A⁻¹ := by rw [hMAM]
      _ = s • (M * A⁻¹) := Matrix.smul_mul s M A⁻¹
  have hA2 : (A⁻¹ * M * A⁻¹) * A = A⁻¹ * M := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdA, Matrix.mul_one]
  have hM2 : (A⁻¹ * M * A⁻¹) * M = s • (A⁻¹ * M) := by
    calc (A⁻¹ * M * A⁻¹) * M = A⁻¹ * (M * A⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (s • M) := by rw [hMAM]
      _ = s • (A⁻¹ * M) := Matrix.mul_smul A⁻¹ s M
  have h1 : (A - M) * R = 1 := by
    dsimp only [R]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_nonsing_inv A hdA, hA1, hM1]
    have hcomb : (1 - s)⁻¹ • (M * A⁻¹ - s • (M * A⁻¹)) = M * A⁻¹ := by
      have : M * A⁻¹ - s • (M * A⁻¹) = (1 - s) • (M * A⁻¹) := by rw [sub_smul, one_smul]
      rw [this, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [hcomb, sub_add_cancel]
  have h2 : R * (A - M) = 1 := by
    dsimp only [R]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.nonsing_inv_mul A hdA, hA2, hM2]
    have hcomb : (1 - s)⁻¹ • (A⁻¹ * M - s • (A⁻¹ * M)) = A⁻¹ * M := by
      have : A⁻¹ * M - s • (A⁻¹ * M) = (1 - s) • (A⁻¹ * M) := by rw [sub_smul, one_smul]
      rw [this, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [hcomb, sub_add_cancel]
  exact nonsing_inv_eq_of_mul_eq_one h1 h2

/-- ECON Result (A.6 Sherman-Morrison formula).
Both positive and negative rank-one update formulas `(A + bb')⁻¹` and `(A - bb')⁻¹` (A.2). -/
theorem result_A_6_sherman_morrison_formula {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : n → ℝ) (hA : IsUnit A) :
    (1 + b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0 →
      (A + Matrix.vecMulVec b b)⁻¹ =
        A⁻¹ - (1 + b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * Matrix.vecMulVec b b * A⁻¹)) ∧
    (1 - b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0 →
      (A - Matrix.vecMulVec b b)⁻¹ =
        A⁻¹ + (1 - b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * Matrix.vecMulVec b b * A⁻¹)) :=
  ⟨fun hb => (result_A_6_sherman_morrison_add b hA hb).2,
   fun hb => (result_A_6_sherman_morrison_sub b hA hb).2⟩

/-! ### Result (A.6 partitioned matrix inverse) & alternative expressions -/

private theorem fromBlocks_inv_eq₁₁ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A₁₁ : Matrix m m ℝ) (A₁₂ : Matrix m n ℝ) (A₂₁ : Matrix n m ℝ) (A₂₂ : Matrix n n ℝ)
    (h11 : IsUnit A₁₁) (hS2 : IsUnit (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)) :
    IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ∧
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
        Matrix.fromBlocks
          (A₁₁⁻¹ + A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹)
          (-(A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹))
          (-((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹))
          (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ := by
  cases h11.nonempty_invertible
  have hS2' : IsUnit (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) := by
    rwa [invOf_eq_nonsing_inv]
  cases hS2'.nonempty_invertible
  have hdet : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det := by
    rw [Matrix.det_fromBlocks₁₁]
    exact ((Matrix.isUnit_iff_isUnit_det A₁₁).mp h11).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hS2')
  have hM : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  cases hM.nonempty_invertible
  refine ⟨hM, ?_⟩
  have hinv := Matrix.invOf_fromBlocks₁₁_eq A₁₁ A₁₂ A₂₁ A₂₂
  simpa only [invOf_eq_nonsing_inv] using hinv

private theorem fromBlocks_inv_eq₂₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A₁₁ : Matrix m m ℝ) (A₁₂ : Matrix m n ℝ) (A₂₁ : Matrix n m ℝ) (A₂₂ : Matrix n n ℝ)
    (h22 : IsUnit A₂₂) (hS1 : IsUnit (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)) :
    IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ∧
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
        Matrix.fromBlocks
          (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹
          (-((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹))
          (-(A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹))
          (A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹) := by
  cases h22.nonempty_invertible
  have hS1' : IsUnit (A₁₁ - A₁₂ * ⅟A₂₂ * A₂₁) := by
    rwa [invOf_eq_nonsing_inv]
  cases hS1'.nonempty_invertible
  have hdet : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det := by
    rw [Matrix.det_fromBlocks₂₂]
    exact ((Matrix.isUnit_iff_isUnit_det A₂₂).mp h22).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hS1')
  have hM : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  cases hM.nonempty_invertible
  refine ⟨hM, ?_⟩
  have hinv := Matrix.invOf_fromBlocks₂₂_eq A₁₁ A₁₂ A₂₁ A₂₂
  simpa only [invOf_eq_nonsing_inv] using hinv

private theorem posDef_fromBlocks_blocks_and_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A₁₁ : Matrix m m ℝ} {A₁₂ : Matrix m n ℝ} {A₂₁ : Matrix n m ℝ} {A₂₂ : Matrix n n ℝ}
    (hPD : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).PosDef) :
    A₁₁.PosDef ∧ A₂₂.PosDef ∧
      (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).PosDef ∧ (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).PosDef ∧
      IsUnit A₁₁ ∧ IsUnit A₂₂ ∧
      IsUnit (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) ∧ IsUnit (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) := by
  have hH := hPD.isHermitian
  have hH_blocks : A₁₁.IsHermitian ∧ A₁₂ᴴ = A₂₁ ∧ A₂₁ᴴ = A₁₂ ∧ A₂₂.IsHermitian := by
    have hb : Matrix.fromBlocks A₁₁ᴴ A₂₁ᴴ A₁₂ᴴ A₂₂ᴴ = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
      rw [← Matrix.fromBlocks_conjTranspose]
      exact hH.eq
    rcases Matrix.fromBlocks_inj.mp hb with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h3, h2, h4⟩
  have hPD11 : A₁₁.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_blocks.1 fun x hx => ?_
    have hne : Sum.elim x (0 : n → ℝ) ≠ 0 :=
      fun h0 => hx (funext fun i => congr_fun h0 (Sum.inl i))
    have hp := hPD.dotProduct_mulVec_pos hne
    simpa [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] using hp
  have hPD22 : A₂₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_blocks.2.2.2 fun y hy => ?_
    have hne : Sum.elim (0 : m → ℝ) y ≠ 0 :=
      fun h0 => hy (funext fun j => congr_fun h0 (Sum.inr j))
    have hp := hPD.dotProduct_mulVec_pos hne
    simpa [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] using hp
  have hu11 : IsUnit A₁₁ := hPD11.isUnit
  have hu22 : IsUnit A₂₂ := hPD22.isUnit
  have hd11 := (Matrix.isUnit_iff_isUnit_det A₁₁).mp hu11
  have hd22 := (Matrix.isUnit_iff_isUnit_det A₂₂).mp hu22
  have hHS1 : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH_blocks.1.eq,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
      hH_blocks.2.1, hH_blocks.2.2.1, hH_blocks.2.2.2.eq, Matrix.mul_assoc]
  have hHS2 : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH_blocks.2.2.2.eq,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
      hH_blocks.2.1, hH_blocks.2.2.1, hH_blocks.1.eq, Matrix.mul_assoc]
  have hPDS1 : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHS1 fun x hx => ?_
    let v : m ⊕ n → ℝ := Sum.elim x (-((A₂₂⁻¹ * A₂₁) *ᵥ x))
    have hv : v ≠ 0 := fun h0 => hx (funext fun i => congr_fun h0 (Sum.inl i))
    have hp := hPD.dotProduct_mulVec_pos hv
    have hmv : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ v =
        Sum.elim ((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) *ᵥ x) (0 : n → ℝ) := by
      dsimp only [v]
      rw [Matrix.fromBlocks_mulVec]
      congr 1
      · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, ← sub_eq_add_neg, Matrix.sub_mulVec]
      · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A₂₂ hd22, Matrix.one_mul, add_neg_cancel]
    rw [hmv] at hp
    simpa [v] using hp
  have hPDS2 : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHS2 fun y hy => ?_
    let v : m ⊕ n → ℝ := Sum.elim (-((A₁₁⁻¹ * A₁₂) *ᵥ y)) y
    have hv : v ≠ 0 := fun h0 => hy (funext fun j => congr_fun h0 (Sum.inr j))
    have hp := hPD.dotProduct_mulVec_pos hv
    have hmv : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ v =
        Sum.elim (0 : m → ℝ) ((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) *ᵥ y) := by
      dsimp only [v]
      rw [Matrix.fromBlocks_mulVec]
      congr 1
      · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A₁₁ hd11, Matrix.one_mul, neg_add_cancel]
      · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, add_comm, ← sub_eq_add_neg, Matrix.sub_mulVec]
    rw [hmv] at hp
    simpa [v] using hp
  exact ⟨hPD11, hPD22, hPDS1, hPDS2, hu11, hu22, hPDS1.isUnit, hPDS2.isUnit⟩

/-- ECON Result (A.6 partitioned matrix inverse).
Partitioned inverse formula (A.3) when `A₁₁`, `A₂₂`, and both Schur complements
`A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁` and `A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂` are nonsingular, together with the fact
that positive definiteness of the partitioned matrix implies all four invertibility hypotheses. -/
theorem result_A_6_partitioned_matrix_inverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A₁₁ : Matrix m m ℝ) (A₁₂ : Matrix m n ℝ) (A₂₁ : Matrix n m ℝ) (A₂₂ : Matrix n n ℝ) :
    (IsUnit A₁₁ → IsUnit A₂₂ →
      IsUnit (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) → IsUnit (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) →
      IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ∧
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
          Matrix.fromBlocks
            (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹
            (-((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹))
            (-((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹))
            (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹) ∧
    ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).PosDef →
      IsUnit A₁₁ ∧ IsUnit A₂₂ ∧
        IsUnit (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) ∧ IsUnit (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)) := by
  refine ⟨?_, fun hPD => ?_⟩
  · intro h11 h22 hS1 hS2
    obtain ⟨hM, eq1⟩ := fromBlocks_inv_eq₁₁ A₁₁ A₁₂ A₂₁ A₂₂ h11 hS2
    obtain ⟨_, eq2⟩ := fromBlocks_inv_eq₂₂ A₁₁ A₁₂ A₂₁ A₂₂ h22 hS1
    have hinj := Matrix.fromBlocks_inj.mp (eq1.symm.trans eq2)
    refine ⟨hM, ?_⟩
    rw [eq2, ← hinj.2.2.1, ← hinj.2.2.2]
  · obtain ⟨_, _, _, _, hu11, hu22, huS1, huS2⟩ := posDef_fromBlocks_blocks_and_schur hPD
    exact ⟨hu11, hu22, huS1, huS2⟩

/-- ECON Result (A.6 partitioned matrix inverse).
If the partitioned matrix `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` is positive definite, then the diagonal
blocks `A₁₁`, `A₂₂` and both Schur complements `A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁` and
`A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂` are positive definite. -/
theorem result_A_6_partitioned_matrix_inverse_posDef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A₁₁ : Matrix m m ℝ} {A₁₂ : Matrix m n ℝ} {A₂₁ : Matrix n m ℝ} {A₂₂ : Matrix n n ℝ}
    (hPD : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).PosDef) :
    A₁₁.PosDef ∧ A₂₂.PosDef ∧
      (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).PosDef ∧ (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).PosDef := by
  obtain ⟨h11, h22, hS1, hS2, -⟩ := posDef_fromBlocks_blocks_and_schur hPD
  exact ⟨h11, h22, hS1, hS2⟩

/-- ECON Result (A.6 alternative partitioned inverse expressions).
Alternative Schur-complement / Woodbury block inverse representations:
(1) the `A^{11}` and `A^{12}` formulas hold assuming only `IsUnit A₁₁` and `IsUnit A₂₂·₁`,
(2) the `A^{22}` and `A^{21}` formulas hold assuming only `IsUnit A₂₂` and `IsUnit A₁₁·₂`, and
(3) when all four are nonsingular, the alternative block expressions equal those in (A.3). -/
theorem result_A_6_alternative_partitioned_inverse_expressions {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₁₁ : Matrix m m ℝ) (A₁₂ : Matrix m n ℝ) (A₂₁ : Matrix n m ℝ) (A₂₂ : Matrix n n ℝ) :
    (IsUnit A₁₁ → IsUnit (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) →
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
        Matrix.fromBlocks
          (A₁₁⁻¹ + A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹)
          (-(A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹))
          (-((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹))
          (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹) ∧
    (IsUnit A₂₂ → IsUnit (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) →
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
        Matrix.fromBlocks
          (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹
          (-((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹))
          (-(A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹))
          (A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹)) ∧
    (IsUnit A₁₁ → IsUnit A₂₂ →
      IsUnit (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) → IsUnit (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) →
      (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ =
        A₁₁⁻¹ + A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹ ∧
      (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ =
        A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹ ∧
      -((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹) =
        -(A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹) ∧
      -((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹) =
        -(A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹)) := by
  refine ⟨fun h11 hS2 => (fromBlocks_inv_eq₁₁ A₁₁ A₁₂ A₂₁ A₂₂ h11 hS2).2,
    fun h22 hS1 => (fromBlocks_inv_eq₂₂ A₁₁ A₁₂ A₂₁ A₂₂ h22 hS1).2, ?_⟩
  intro h11 h22 hS1 hS2
  have eq1 := (fromBlocks_inv_eq₁₁ A₁₁ A₁₂ A₂₁ A₂₂ h11 hS2).2
  have eq2 := (fromBlocks_inv_eq₂₂ A₁₁ A₁₂ A₂₁ A₂₂ h22 hS1).2
  rcases Matrix.fromBlocks_inj.mp (eq2.symm.trans eq1) with ⟨b11, b12, b21, b22⟩
  exact ⟨b11, b22.symm, b12, b21.symm⟩

/-- ECON Result (A.6 alternative partitioned inverse expressions).
The partitioned matrix is nonsingular as soon as `A₁₁` and `A₂₂·₁ = A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂` are
nonsingular, or as soon as `A₂₂` and `A₁₁·₂ = A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁` are nonsingular (the
hypotheses of items (1) and (2) of `result_A_6_alternative_partitioned_inverse_expressions`). -/
theorem result_A_6_alternative_partitioned_inverse_expressions_isUnit {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₁₁ : Matrix m m ℝ) (A₁₂ : Matrix m n ℝ) (A₂₁ : Matrix n m ℝ) (A₂₂ : Matrix n n ℝ) :
    (IsUnit A₁₁ → IsUnit (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) →
      IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)) ∧
    (IsUnit A₂₂ → IsUnit (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) →
      IsUnit (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)) := by
  refine ⟨fun h11 hS2 => ?_, fun h22 hS1 => ?_⟩
  · cases h11.nonempty_invertible
    have hS2' : IsUnit (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) := by
      rwa [invOf_eq_nonsing_inv]
    cases hS2'.nonempty_invertible
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [Matrix.det_fromBlocks₁₁]
    exact ((Matrix.isUnit_iff_isUnit_det A₁₁).mp h11).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hS2')
  · cases h22.nonempty_invertible
    have hS1' : IsUnit (A₁₁ - A₁₂ * ⅟A₂₂ * A₂₁) := by
      rwa [invOf_eq_nonsing_inv]
    cases hS1'.nonempty_invertible
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [Matrix.det_fromBlocks₂₂]
    exact ((Matrix.isUnit_iff_isUnit_det A₂₂).mp h22).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hS1')

/-! ### Moore-Penrose Generalized Inverse (Section A.6) -/

/-- ECON Theorem A.4.
Book Definition (A.6 Moore-Penrose generalized inverse): `G` is a Moore-Penrose generalized inverse
of real matrix `A` when it satisfies the four Penrose equations `A * G * A = A`, `G * A * G = G`,
`(A * G)ᵀ = A * G`, and `(G * A)ᵀ = G * A`. -/
def IsMoorePenroseInverse {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (G : Matrix n m ℝ) : Prop :=
  A * G * A = A ∧ G * A * G = G ∧ (A * G)ᵀ = A * G ∧ (G * A)ᵀ = G * A

/-- ECON Theorem A.4.
Uniqueness of the Moore-Penrose generalized inverse (Definition A.6) for any conformable real
matrix `A`. -/
theorem isMoorePenroseInverse_unique {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {G H : Matrix n m ℝ}
    (hG : IsMoorePenroseInverse A G) (hH : IsMoorePenroseInverse A H) :
    G = H := by
  have hGAHA : (G * A) * (H * A) = G * A := by
    calc (G * A) * (H * A) = G * (A * H * A) := by simp only [Matrix.mul_assoc]
      _ = G * A := by rw [hH.1]
  have hHAGA : (H * A) * (G * A) = H * A := by
    calc (H * A) * (G * A) = H * (A * G * A) := by simp only [Matrix.mul_assoc]
      _ = H * A := by rw [hG.1]
  have hGAeqHA : G * A = H * A := by
    have ht := congr_arg Matrix.transpose hGAHA
    have ht' : (H * A) * (G * A) = G * A := by
      simpa only [Matrix.transpose_mul, hH.2.2.2, hG.2.2.2] using ht
    exact (hHAGA.symm.trans ht').symm
  have hAGAH : (A * G) * (A * H) = A * H := by
    calc (A * G) * (A * H) = (A * G * A) * H := by simp only [Matrix.mul_assoc]
      _ = A * H := by rw [hG.1]
  have hAHAG : (A * H) * (A * G) = A * G := by
    calc (A * H) * (A * G) = (A * H * A) * G := by simp only [Matrix.mul_assoc]
      _ = A * G := by rw [hH.1]
  have hAGeqAH : A * G = A * H := by
    have ht := congr_arg Matrix.transpose hAGAH
    have ht' : (A * H) * (A * G) = A * H := by
      simpa only [Matrix.transpose_mul, hH.2.2.1, hG.2.2.1] using ht
    exact hAHAG.symm.trans ht'
  calc G = G * A * G := hG.2.1.symm
    _ = H * A * G := by rw [hGAeqHA]
    _ = H * (A * G) := Matrix.mul_assoc _ _ _
    _ = H * (A * H) := by rw [hAGeqAH]
    _ = H * A * H := (Matrix.mul_assoc _ _ _).symm
    _ = H := hH.2.1

/-! ### Theorem A.1 (Properties of the determinant) -/

/-- ECON Theorem A.1.
Cofactor matrix `C = (C_{ij})` of a `(k + 1) × (k + 1)` real matrix `A`, where
`C_{ij} = (-1)^(i + j) det(A_{-i, -j})`. -/
def cofactorMatrix {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix i.succAbove j.succAbove).det

/-- ECON Theorem A.1.
All twelve properties of the determinant (with item 12 in transposed-cofactor form
`A⁻¹ = (det A)⁻¹ • (cofactorMatrix A)ᵀ = (det A)⁻¹ • A.adjugate`). -/
theorem theorem_A_1 :
    -- (1) det(A) = det(A')
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      A.det = Aᵀ.det) ∧
    -- (2) det(c A) = c^k det A
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) (A : Matrix n n ℝ),
      (c • A).det = c ^ Fintype.card n * A.det) ∧
    -- (3) det(AB) = det(BA) = (det A)(det B)
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ),
      (A * B).det = (B * A).det ∧ (A * B).det = A.det * B.det) ∧
    -- (4) det(A⁻¹) = (det A)⁻¹
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      (A⁻¹).det = (A.det)⁻¹) ∧
    -- (5) block determinant via D when det D ≠ 0
    (∀ {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q p ℝ) (D : Matrix q q ℝ),
      D.det ≠ 0 → (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det) ∧
    -- (6) block-triangular determinants
    (∀ {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q p ℝ) (D : Matrix q q ℝ),
      (Matrix.fromBlocks A B 0 D).det = A.det * D.det ∧
        (Matrix.fromBlocks A 0 C D).det = A.det * D.det) ∧
    -- (7) Sylvester's determinant identity det(I_p + AB) = det(I_q + BA)
    (∀ {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (A : Matrix p q ℝ) (B : Matrix q p ℝ),
      (1 + A * B).det = (1 + B * A).det) ∧
    -- (8) Schur-complement determinant ratio identity
    (∀ {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q p ℝ) (D : Matrix q q ℝ),
      IsUnit A → IsUnit D →
      (A - B * D⁻¹ * C).det = (A.det / D.det) * (D - C * A⁻¹ * B).det) ∧
    -- (9) det A ≠ 0 iff A is nonsingular
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      A.det ≠ 0 ↔ IsUnit A) ∧
    -- (10) triangular determinant equals product of diagonal entries
    (∀ {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] (A : Matrix n n ℝ),
      (A.IsUpperTriangular ∨ A.IsLowerTriangular) → A.det = ∏ i, A i i) ∧
    -- (11) square orthonormal matrix has det A = ±1
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      Aᵀ * A = 1 → A.det = 1 ∨ A.det = -1) ∧
    -- (12) corrected cofactor inverse formula A⁻¹ = (det A)⁻¹ C' = (det A)⁻¹ adj(A)
    ((∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
        A⁻¹ = (A.det)⁻¹ • A.adjugate) ∧
      ∀ {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
        (cofactorMatrix A)ᵀ = A.adjugate ∧ A⁻¹ = (A.det)⁻¹ • (cofactorMatrix A)ᵀ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _ A; exact (Matrix.det_transpose A).symm
  · intro n _ _ c A; exact Matrix.det_smul A c
  · intro n _ _ A B; exact ⟨Matrix.det_mul_comm A B, Matrix.det_mul A B⟩
  · intro n _ _ A; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  · intro p q _ _ _ _ A B C D hD
    have huD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hD)
    cases huD.nonempty_invertible
    simpa only [invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ A B C D
  · intro p q _ _ _ _ A B C D
    exact ⟨Matrix.det_fromBlocks_zero₂₁ A B D, Matrix.det_fromBlocks_zero₁₂ A C D⟩
  · intro p q _ _ _ _ A B; exact Matrix.det_one_add_mul_comm A B
  · intro p q _ _ _ _ A B C D hA hD
    cases hA.nonempty_invertible
    cases hD.nonempty_invertible
    have h1 : (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
      simpa only [invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ A B C D
    have h2 : (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
      simpa only [invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ A B C D
    have hdD : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp hD)
    have heq : D.det * (A - B * D⁻¹ * C).det = A.det * (D - C * A⁻¹ * B).det :=
      h2.symm.trans h1
    calc (A - B * D⁻¹ * C).det
      _ = (D.det * (A - B * D⁻¹ * C).det) / D.det := (mul_div_cancel_left₀ _ hdD).symm
      _ = (A.det * (D - C * A⁻¹ * B).det) / D.det := by rw [heq]
      _ = (A.det / D.det) * (D - C * A⁻¹ * B).det := by ring
  · intro n _ _ A
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro n _ _ _ A htri
    rcases htri with hU | hL
    · exact Matrix.det_of_isUpperTriangular hU
    · exact Matrix.det_of_isLowerTriangular A hL
  · intro n _ _ A hAA
    have hsq : A.det ^ 2 = 1 := by
      have h := congr_arg Matrix.det hAA
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
      exact h
    exact sq_eq_one_iff.mp hsq
  · refine ⟨fun A => by rw [Matrix.inv_def, Ring.inverse_eq_inv'], fun A => ?_⟩
    have hC : (cofactorMatrix A)ᵀ = A.adjugate := by
      ext i j
      rw [Matrix.transpose_apply, cofactorMatrix, Matrix.of_apply,
        Matrix.adjugate_fin_succ_eq_det_submatrix]
    refine ⟨hC, ?_⟩
    rw [hC, Matrix.inv_def, Ring.inverse_eq_inv']

/-! ### Theorem A.2 (Properties of eigenvalues) -/

private theorem charpoly_map_algebraMap {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (A.map (algebraMap ℝ ℂ)).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
  have hd := (RingHom.map_det (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (Matrix.charmatrix A)).symm
  change ((Polynomial.mapRingHom (algebraMap ℝ ℂ)).mapMatrix A.charmatrix).det =
    A.charpoly.map (algebraMap ℝ ℂ) at hd
  rw [← hd, Matrix.charpoly]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

/-- ECON Theorem A.2.
Eigenvalue multiset (with algebraic multiplicity over `ℂ`) of a square real matrix `A`, defined as
the roots of `(A.map (algebraMap ℝ ℂ)).charpoly`. -/
def complexEigenvalues {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Multiset ℂ :=
  (A.map (algebraMap ℝ ℂ)).charpoly.roots

/-- ECON Theorem A.2.
All six properties of eigenvalues and eigenvectors:
(1) `det A = ∏ λ_i`, (2) `tr A = ∑ λ_i`, (3) `IsUnit A ↔ ∀ λ_i, λ_i ≠ 0`,
(4) `X^q χ_{AB} = X^p χ_{BA}` and identical nonzero eigenvalues (with multiplicity) of `AB` and `BA`,
(5) similarity invariance `χ_{B⁻¹AB} = χ_A` and identical eigenvalue multisets when `IsUnit B`,
(6) shift property `A *ᵥ h = λ • h → (1 - A) *ᵥ h = (1 - λ) • h`. -/
theorem theorem_A_2 :
    -- (1) det(A) = ∏ λ_i
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      (A.det : ℂ) = (complexEigenvalues A).prod) ∧
    -- (2) tr(A) = ∑ λ_i
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      (A.trace : ℂ) = (complexEigenvalues A).sum) ∧
    -- (3) A is nonsingular iff all eigenvalues are nonzero
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      IsUnit A ↔ ∀ z ∈ complexEigenvalues A, z ≠ 0) ∧
    -- (4) X^q charpoly(AB) = X^p charpoly(BA) and identical nonzero eigenvalue multiplicities
    (∀ {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (A : Matrix p q ℝ) (B : Matrix q p ℝ),
      Polynomial.X ^ Fintype.card q * (A * B).charpoly =
        Polynomial.X ^ Fintype.card p * (B * A).charpoly ∧
      ∀ z : ℂ, z ≠ 0 →
        Multiset.count z (complexEigenvalues (A * B)) =
          Multiset.count z (complexEigenvalues (B * A))) ∧
    -- (5) similarity preserves charpoly and eigenvalues
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ),
      IsUnit B → (B⁻¹ * A * B).charpoly = A.charpoly ∧
        complexEigenvalues (B⁻¹ * A * B) = complexEigenvalues A) ∧
    -- (6) eigenvector shift (I - A)h = (1 - λ)h
    (∀ {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
      (A : Matrix n n K) (lam : K) (h : n → K),
      A *ᵥ h = lam • h → (1 - A) *ᵥ h = (1 - lam) • h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _ A
    let AC : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
    have hsp : AC.charpoly.Splits := IsAlgClosed.splits AC.charpoly
    have hdet : AC.det = (algebraMap ℝ ℂ) A.det :=
      (RingHom.map_det (algebraMap ℝ ℂ) A).symm
    rw [complexEigenvalues, ← Matrix.det_eq_prod_roots_charpoly_of_splits hsp]
    exact hdet.symm
  · intro n _ _ A
    let AC : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
    have hsp : AC.charpoly.Splits := IsAlgClosed.splits AC.charpoly
    have htr : AC.trace = (algebraMap ℝ ℂ) A.trace := by
      simp [AC, Matrix.trace]
    rw [complexEigenvalues, ← Matrix.trace_eq_sum_roots_charpoly_of_splits hsp]
    exact htr.symm
  · intro n _ _ A
    let AC : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
    have hsp : AC.charpoly.Splits := IsAlgClosed.splits AC.charpoly
    have hdet : (A.det : ℂ) = (complexEigenvalues A).prod := by
      have hd : AC.det = (algebraMap ℝ ℂ) A.det := (RingHom.map_det (algebraMap ℝ ℂ) A).symm
      rw [complexEigenvalues, ← Matrix.det_eq_prod_roots_charpoly_of_splits hsp]
      exact hd.symm
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hcast : A.det ≠ 0 ↔ (A.det : ℂ) ≠ 0 := by simp
    rw [hcast, hdet, ne_eq, Multiset.prod_eq_zero_iff]
    constructor
    · intro h0 z hz hzeq
      exact h0 (hzeq ▸ hz)
    · intro hall hz
      exact hall 0 hz rfl
  · intro p q _ _ _ _ A B
    have hcp := Matrix.charpoly_mul_comm' A B
    refine ⟨hcp, ?_⟩
    intro z hz
    let AC : Matrix p q ℂ := A.map (algebraMap ℝ ℂ)
    let BC : Matrix q p ℂ := B.map (algebraMap ℝ ℂ)
    have hAB : (A * B).map (algebraMap ℝ ℂ) = AC * BC := by
      ext i j; simp [AC, BC, Matrix.mul_apply]
    have hBA : (B * A).map (algebraMap ℝ ℂ) = BC * AC := by
      ext i j; simp [AC, BC, Matrix.mul_apply]
    have hcpC := Matrix.charpoly_mul_comm' AC BC
    rw [complexEigenvalues, complexEigenvalues, hAB, hBA]
    rw [Polynomial.count_roots, Polynomial.count_roots]
    have hX1 : Polynomial.rootMultiplicity z (Polynomial.X ^ Fintype.card q : ℂ[X]) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      simp [Polynomial.IsRoot, hz]
    have hX2 : Polynomial.rootMultiplicity z (Polynomial.X ^ Fintype.card p : ℂ[X]) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      simp [Polynomial.IsRoot, hz]
    have hm1 : Polynomial.rootMultiplicity z
        ((Polynomial.X ^ Fintype.card q : ℂ[X]) * (AC * BC).charpoly) =
        Polynomial.rootMultiplicity z (AC * BC).charpoly := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Matrix.charpoly_monic _).ne_zero), hX1, zero_add]
    have hm2 : Polynomial.rootMultiplicity z
        ((Polynomial.X ^ Fintype.card p : ℂ[X]) * (BC * AC).charpoly) =
        Polynomial.rootMultiplicity z (BC * AC).charpoly := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Matrix.charpoly_monic _).ne_zero), hX2, zero_add]
    rw [← hm1, hcpC, hm2]
  · intro n _ _ A B hB
    have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
    have hcp : (B⁻¹ * A * B).charpoly = A.charpoly := by
      rw [Matrix.charpoly_mul_comm (B⁻¹ * A) B, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv B hd, Matrix.one_mul]
    refine ⟨hcp, ?_⟩
    unfold complexEigenvalues
    rw [charpoly_map_algebraMap, charpoly_map_algebraMap, hcp]
  · intro K n _ _ _ A lam h hh
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hh, sub_smul, one_smul]

/-! ### Theorem A.3 (Spectral Decomposition) & Result A.9 -/

private theorem diagonal_nonsing_inv_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {lam : n → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i => (lam i)⁻¹) := by
  have h1 : Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hlam i)
  have h2 : Matrix.diagonal (fun i => (lam i)⁻¹) * Matrix.diagonal lam = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact inv_mul_cancel₀ (hlam i)
  exact (nonsing_inv_eq_of_mul_eq_one h1 h2).2

/-- ECON Theorem A.3.
Ordered real spectral decomposition for `k × k` symmetric real matrices: `A = H * diagonal lam * Hᵀ`
with `Antitone lam` (`lam 0 ≥ lam 1 ≥ ...`), `Hᵀ * H = 1`, `H * Hᵀ = 1`, and `A * H = H * diagonal lam`. -/
theorem ordered_spectral_decomposition {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) :
    ∃ (H : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ),
      Antitone lam ∧ Hᵀ * H = 1 ∧ H * Hᵀ = 1 ∧
      A = H * Matrix.diagonal lam * Hᵀ ∧
      A * H = H * Matrix.diagonal lam ∧
      A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i)) := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let hSym : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by
    simp [finrank_euclideanSpace]
  let b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    hSym.eigenvectorBasis hcard
  let lam : Fin k → ℝ := hSym.eigenvalues hcard
  have hanti : Antitone lam := hSym.eigenvalues_antitone hcard
  let H : Matrix (Fin k) (Fin k) ℝ :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.toMatrix b.toBasis
  have hmemU : H ∈ Matrix.unitaryGroup (Fin k) ℝ :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  have hHtH : Hᵀ * H = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hmemU)
  have hHHt : H * Hᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hmemU)
  have hHb : ∀ j : Fin k, H *ᵥ Pi.single j 1 = (b j).ofLp := by
    intro j
    ext i
    rw [Matrix.mulVec_single_one]
    rfl
  have hAb : ∀ j : Fin k, A *ᵥ (b j).ofLp = lam j • (b j).ofLp := by
    intro j
    exact congr_arg WithLp.ofLp (hSym.apply_eigenvectorBasis hcard j)
  have hAH : A * H = H * Matrix.diagonal lam := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hHb, hAb, ← Matrix.mulVec_mulVec,
      Matrix.diagonal_mulVec_single, mul_one]
    have hps : Pi.single j (lam j) = lam j • Pi.single j (1 : ℝ) := by
      ext x; simp [Pi.single_apply, mul_ite]
    rw [hps, Matrix.mulVec_smul, hHb]
  have hspec : A = H * Matrix.diagonal lam * Hᵀ := by
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (H * Hᵀ) := by rw [hHHt]
      _ = (A * H) * Hᵀ := (Matrix.mul_assoc A H Hᵀ).symm
      _ = H * Matrix.diagonal lam * Hᵀ := by rw [hAH]
  have hcp : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i)) := by
    rw [hspec, Matrix.charpoly_mul_comm (H * Matrix.diagonal lam) Hᵀ, ← Matrix.mul_assoc,
      hHtH, Matrix.one_mul, Matrix.charpoly_diagonal]
  exact ⟨H, lam, hanti, hHtH, hHHt, hspec, hAH, hcp⟩

/-- ECON Theorem A.3.
Spectral decomposition of a real symmetric matrix `A`: there exist an orthogonal eigenvector matrix
`H` (`Hᵀ * H = 1`, `H * Hᵀ = 1`) and real eigenvalues `lam` (`A * H = H * diagonal lam`) such that
`A = H * diagonal lam * Hᵀ`, and all complex characteristic roots of `A` are real. -/
theorem theorem_A_3 {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (∃ (H : Matrix n n ℝ) (lam : n → ℝ),
      Hᵀ * H = 1 ∧ H * Hᵀ = 1 ∧
      A = H * Matrix.diagonal lam * Hᵀ ∧
      A * H = H * Matrix.diagonal lam) ∧
    (∀ z ∈ complexEigenvalues A, z.im = 0) := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let H : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hH.eigenvalues
  have hHtH : Hᵀ * H = 1 := by
    simpa [H, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  have hHHt : H * Hᵀ = 1 := by
    simpa [H, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
  have hspec : A = H * Matrix.diagonal lam * Hᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hcast : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = lam := rfl
    simpa [H, hcast, Matrix.star_eq_conjTranspose] using hs
  have hAH : A * H = H * Matrix.diagonal lam := by
    calc A * H = (H * Matrix.diagonal lam * Hᵀ) * H := by rw [hspec]
      _ = H * Matrix.diagonal lam * (Hᵀ * H) := Matrix.mul_assoc _ _ _
      _ = H * Matrix.diagonal lam := by rw [hHtH, Matrix.mul_one]
  refine ⟨⟨H, lam, hHtH, hHHt, hspec, hAH⟩, ?_⟩
  intro z hz
  have hcpC : (A.map (algebraMap ℝ ℂ)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (lam i : ℂ)) := by
    rw [charpoly_map_algebraMap, hH.charpoly_eq]
    change (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (∏ i, (Polynomial.X - Polynomial.C (lam i))) = _
    simp
  rw [complexEigenvalues, hcpC, Polynomial.roots_prod] at hz
  · simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
      Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hz
    rcases hz with ⟨i, rfl⟩
    exact Complex.ofReal_im (lam i)
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- ECON Result (A.9 spectral decomposition of a symmetric matrix inverse).
If `A` is real symmetric and nonsingular, then for its spectral decomposition `A = H * diagonal lam * Hᵀ`
(`Hᵀ * H = 1`), every `lam i ≠ 0`, `A⁻¹ = H * (diagonal lam)⁻¹ * Hᵀ = H * diagonal (lam⁻¹) * Hᵀ`,
and `A⁻¹ * H = H * diagonal (lam⁻¹)`. -/
theorem result_A_9_spectral_decomposition_symmetric_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hu : IsUnit A) :
    ∃ (H : Matrix n n ℝ) (lam : n → ℝ),
      Hᵀ * H = 1 ∧ A = H * Matrix.diagonal lam * Hᵀ ∧
      (∀ i, lam i ≠ 0) ∧
      (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i => (lam i)⁻¹) ∧
      A⁻¹ = H * Matrix.diagonal (fun i => (lam i)⁻¹) * Hᵀ ∧
      A⁻¹ * H = H * Matrix.diagonal (fun i => (lam i)⁻¹) := by
  obtain ⟨⟨H, lam, hHtH, _, hspec, _⟩, _⟩ := theorem_A_3 hA
  obtain ⟨_, hHinv, _, hHt_inv⟩ := result_A_6_orthonormal_inv hHtH
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  have hlam_ne : ∀ i, lam i ≠ 0 := by
    have hd : A.det = ∏ i, lam i := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
      have hHdet : H.det * H.det = 1 := by
        have h := congr_arg Matrix.det hHtH
        simpa [Matrix.det_mul, Matrix.det_transpose] using h
      calc H.det * (∏ i, lam i) * H.det = (H.det * H.det) * ∏ i, lam i := by ring
        _ = ∏ i, lam i := by rw [hHdet, one_mul]
    rw [hd, Finset.prod_ne_zero_iff] at hdet_ne
    exact fun i => hdet_ne i (Finset.mem_univ i)
  have hdiag_inv : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i => (lam i)⁻¹) :=
    diagonal_nonsing_inv_of_ne_zero hlam_ne
  have hAinv : A⁻¹ = H * Matrix.diagonal (fun i => (lam i)⁻¹) * Hᵀ := by
    rw [hspec, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hHt_inv, hHinv, hdiag_inv, Matrix.mul_assoc]
  have hAinvH : A⁻¹ * H = H * Matrix.diagonal (fun i => (lam i)⁻¹) := by
    rw [hAinv, Matrix.mul_assoc, hHtH, Matrix.mul_one]
  exact ⟨H, lam, hHtH, hspec, hlam_ne, hdiag_inv, hAinv, hAinvH⟩

/-! ### Theorem A.4 (Properties of PSD / PD matrices) -/

private theorem rank_orthogonal_conj_diagonal {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hHtH : Hᵀ * H = 1) (lam : Fin k → ℝ) :
    (H * Matrix.diagonal lam * Hᵀ).rank = Fintype.card {i : Fin k // lam i ≠ 0} := by
  have hle1 : (H * Matrix.diagonal lam * Hᵀ).rank ≤ (Matrix.diagonal lam).rank :=
    (Matrix.rank_mul_le_left _ Hᵀ).trans (Matrix.rank_mul_le_right H _)
  have hle2 : (Matrix.diagonal lam).rank ≤ (H * Matrix.diagonal lam * Hᵀ).rank := by
    have hid : Hᵀ * (H * Matrix.diagonal lam * Hᵀ) * H = Matrix.diagonal lam := by
      calc Hᵀ * (H * Matrix.diagonal lam * Hᵀ) * H
        _ = (Hᵀ * H) * Matrix.diagonal lam * (Hᵀ * H) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hHtH, Matrix.one_mul, Matrix.mul_one]
    calc (Matrix.diagonal lam).rank = (Hᵀ * (H * Matrix.diagonal lam * Hᵀ) * H).rank := by rw [hid]
      _ ≤ (Hᵀ * (H * Matrix.diagonal lam * Hᵀ)).rank := Matrix.rank_mul_le_left _ H
      _ ≤ (H * Matrix.diagonal lam * Hᵀ).rank := Matrix.rank_mul_le_right Hᵀ _
  rw [le_antisymm hle1 hle2, Matrix.rank_diagonal]

private theorem antitone_nonneg_pos_iff_lt_card {k : ℕ} {lam : Fin k → ℝ}
    (hanti : Antitone lam) (hnn : ∀ i, 0 ≤ lam i) (i : Fin k) :
    0 < lam i ↔ (i : ℕ) < Fintype.card {j : Fin k // lam j ≠ 0} := by
  let S : Finset (Fin k) := Finset.univ.filter (fun j => lam j ≠ 0)
  have hScard : S.card = Fintype.card {j : Fin k // lam j ≠ 0} :=
    (Fintype.card_of_subtype S (fun j => by simp [S])).symm
  rw [← hScard]
  constructor
  · intro hpos
    have hsub : Finset.Iic i ⊆ S := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (lt_of_lt_of_le hpos (hanti hj)).ne'
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hlt
    by_contra hnotpos
    have hzero : lam i = 0 := le_antisymm (le_of_not_gt hnotpos) (hnn i)
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hni
      have hij : i ≤ j := le_of_not_gt hni
      have hle0 : lam j ≤ 0 := hzero ▸ hanti hij
      exact hj (le_antisymm hle0 (hnn j))
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

/-- ECON Theorem A.4.
All seven properties of positive semi-definite and positive definite real matrices:
(1) congruence `G' B G ≥ 0` (and `> 0` under full column rank),
(2) `A > 0 → IsUnit A ∧ A⁻¹ > 0`,
(3) `A > 0 ↔` symmetric with all eigenvalues strictly positive,
(4) `A ≥ 0 →` spectral eigenvalues `≥ 0` (and `> 0 ↔ A > 0`),
(5) `A ≥ 0 → rank A = #{i : λ_i > 0}`,
(6) `A > 0 → A⁻¹ = H Λ⁻¹ H'`,
(7) `A ≥ 0 →` Moore-Penrose inverse `A⁻ = H Λ⁻ H'` with `Λ⁻ = diag(λ_1⁻¹, ..., λ_r⁻¹, 0, ..., 0)`. -/
theorem theorem_A_4 :
    -- (1) Congruence preservation of PSD and PD
    (∀ {m k : Type*} [Fintype m] [Fintype k] {B : Matrix m m ℝ} (G : Matrix m k ℝ),
      (B.PosSemidef → (Gᵀ * B * G).PosSemidef) ∧
      (B.PosDef → Function.Injective G.mulVec → (Gᵀ * B * G).PosDef)) ∧
    -- (2) PD implies nonsingular and PD inverse
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
      A.PosDef → IsUnit A ∧ A⁻¹.PosDef) ∧
    -- (3) PD iff symmetric and all eigenvalues positive
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      A.PosDef ↔ ∃ hS : A.IsSymm,
        ∀ i : n, 0 < (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues i) ∧
    -- (4) PSD spectral decomposition has non-negative diagonal (strictly positive iff PD)
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
      A.PosSemidef →
        ∃ (H : Matrix n n ℝ) (lam : n → ℝ),
          Hᵀ * H = 1 ∧ A = H * Matrix.diagonal lam * Hᵀ ∧
          (∀ i, 0 ≤ lam i) ∧ ((∀ i, 0 < lam i) ↔ A.PosDef)) ∧
    -- (5) Rank of PSD matrix equals count of strictly positive eigenvalues
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosSemidef),
      A.rank = Fintype.card {i : n // 0 < hA.isHermitian.eigenvalues i}) ∧
    -- (6) PD spectral inverse A⁻¹ = H Λ⁻¹ H'
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
      A.PosDef →
        ∃ (H : Matrix n n ℝ) (lam : n → ℝ),
          Hᵀ * H = 1 ∧ A = H * Matrix.diagonal lam * Hᵀ ∧
          (∀ i, 0 < lam i) ∧ A⁻¹ = H * Matrix.diagonal (fun i => (lam i)⁻¹) * Hᵀ) ∧
    -- (7) PSD Moore-Penrose inverse H Λ⁻ H' with Λ⁻ = diag(λ₁⁻¹, ..., λ_r⁻¹, 0, ..., 0)
    (∀ {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ},
      A.PosSemidef →
        ∃ (H : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ),
          Antitone lam ∧ Hᵀ * H = 1 ∧ A = H * Matrix.diagonal lam * Hᵀ ∧
          (∀ i : Fin k, ((i : ℕ) < A.rank ↔ 0 < lam i) ∧ (A.rank ≤ (i : ℕ) → lam i = 0)) ∧
          IsMoorePenroseInverse A
            (H * Matrix.diagonal (fun i : Fin k => if (i : ℕ) < A.rank then (lam i)⁻¹ else 0) * Hᵀ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m k _ _ B G
    refine ⟨fun hB => ?_, fun hB hinj => ?_⟩
    · simpa only [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same G
    · simpa only [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same hinj
  · intro n _ _ A hA
    exact ⟨hA.isUnit, hA.inv⟩
  · intro n _ _ A
    constructor
    · intro hA
      refine ⟨hA.isHermitian.isSymm, ?_⟩
      exact hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA
    · rintro ⟨hS, hpos⟩
      exact (Matrix.isHermitian_iff_isSymm.mpr hS).posDef_iff_eigenvalues_pos.mpr hpos
  · intro n _ _ A hA
    let hH := hA.isHermitian
    let H : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
    let lam : n → ℝ := hH.eigenvalues
    have hHtH : Hᵀ * H = 1 := by
      simpa [H, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
    have hspec : A = H * Matrix.diagonal lam * Hᵀ := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      have hcast : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = lam := rfl
      simpa [H, hcast, Matrix.star_eq_conjTranspose] using hs
    have hnn : ∀ i, 0 ≤ lam i := hH.posSemidef_iff_eigenvalues_nonneg.mp hA
    have hpd : (∀ i, 0 < lam i) ↔ A.PosDef := hH.posDef_iff_eigenvalues_pos.symm
    exact ⟨H, lam, hHtH, hspec, hnn, hpd⟩
  · intro n _ _ A hA
    rw [hA.isHermitian.rank_eq_card_non_zero_eigs]
    have hnn : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i :=
      hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hne => lt_of_le_of_ne (hnn i) hne.symm, fun hlt => hlt.ne'⟩)
  · intro n _ _ A hA
    let hH := hA.isHermitian
    let H : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
    let lam : n → ℝ := hH.eigenvalues
    have hHtH : Hᵀ * H = 1 := by
      simpa [H, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
    have hspec : A = H * Matrix.diagonal lam * Hᵀ := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      have hcast : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = lam := rfl
      simpa [H, hcast, Matrix.star_eq_conjTranspose] using hs
    have hpos : ∀ i, 0 < lam i := hH.posDef_iff_eigenvalues_pos.mp hA
    obtain ⟨_, hHinv, _, hHt_inv⟩ := result_A_6_orthonormal_inv hHtH
    have hdiag_inv : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i => (lam i)⁻¹) :=
      diagonal_nonsing_inv_of_ne_zero (fun i => (hpos i).ne')
    have hAinv : A⁻¹ = H * Matrix.diagonal (fun i => (lam i)⁻¹) * Hᵀ := by
      rw [hspec, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hHt_inv, hHinv, hdiag_inv,
        Matrix.mul_assoc]
    exact ⟨H, lam, hHtH, hspec, hpos, hAinv⟩
  · intro k A hA
    obtain ⟨H, lam, hanti, hHtH, _, hspec, hAH, _⟩ :=
      ordered_spectral_decomposition hA.isHermitian.isSymm
    have hnn : ∀ i : Fin k, 0 ≤ lam i := by
      intro i
      let v : Fin k → ℝ := H *ᵥ Pi.single i 1
      have hvA : A *ᵥ v = lam i • v := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, hAH, ← Matrix.mulVec_mulVec,
          Matrix.diagonal_mulVec_single, mul_one]
        have hps : Pi.single i (lam i) = lam i • Pi.single i (1 : ℝ) := by
          ext x; simp [Pi.single_apply, mul_ite]
        rw [hps, Matrix.mulVec_smul]
      have hvv : v ⬝ᵥ v = 1 := by
        have h := congr_fun (congr_fun hHtH i) i
        simpa [v, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using h
      have hpsd := hA.dotProduct_mulVec_nonneg v
      rw [star_trivial, hvA, dotProduct_smul, smul_eq_mul, hvv, mul_one] at hpsd
      exact hpsd
    have hrank : A.rank = Fintype.card {j : Fin k // lam j ≠ 0} := by
      rw [hspec]
      exact rank_orthogonal_conj_diagonal hHtH lam
    have hpos_iff : ∀ i : Fin k, (i : ℕ) < A.rank ↔ 0 < lam i := by
      intro i
      rw [hrank]
      exact (antitone_nonneg_pos_iff_lt_card hanti hnn i).symm
    have hzero : ∀ i : Fin k, A.rank ≤ (i : ℕ) → lam i = 0 := by
      intro i hi
      by_contra hne
      have hp : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm hne)
      have hlt := (hpos_iff i).mpr hp
      omega
    set d : Fin k → ℝ := fun i => if (i : ℕ) < A.rank then (lam i)⁻¹ else 0
    have hld : Matrix.diagonal lam * Matrix.diagonal d =
        Matrix.diagonal (fun i : Fin k => if (i : ℕ) < A.rank then (1 : ℝ) else 0) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hi : (i : ℕ) < A.rank
      · have hp : lam i ≠ 0 := ((hpos_iff i).mp hi).ne'
        simp [d, hi, mul_inv_cancel₀ hp]
      · simp [d, hi]
    have hdl : Matrix.diagonal d * Matrix.diagonal lam =
        Matrix.diagonal (fun i : Fin k => if (i : ℕ) < A.rank then (1 : ℝ) else 0) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hi : (i : ℕ) < A.rank
      · have hp : lam i ≠ 0 := ((hpos_iff i).mp hi).ne'
        simp [d, hi, inv_mul_cancel₀ hp]
      · simp [d, hi]
    have hMP : IsMoorePenroseInverse A (H * Matrix.diagonal d * Hᵀ) := by
      set P := Matrix.diagonal (fun i : Fin k => if (i : ℕ) < A.rank then (1 : ℝ) else 0)
      have hPl : P * Matrix.diagonal lam = Matrix.diagonal lam := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hi : (i : ℕ) < A.rank
        · simp [hi]
        · simp [hi, hzero i (Nat.le_of_not_lt hi)]
      have hPd : P * Matrix.diagonal d = Matrix.diagonal d := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hi : (i : ℕ) < A.rank <;> simp [d, hi]
      have hAG : A * (H * Matrix.diagonal d * Hᵀ) = H * P * Hᵀ := by
        calc A * (H * Matrix.diagonal d * Hᵀ)
          _ = H * Matrix.diagonal lam * (Hᵀ * H) * Matrix.diagonal d * Hᵀ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
          _ = H * (Matrix.diagonal lam * Matrix.diagonal d) * Hᵀ := by
            rw [hHtH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = H * P * Hᵀ := by rw [hld]
      have hGA : (H * Matrix.diagonal d * Hᵀ) * A = H * P * Hᵀ := by
        calc (H * Matrix.diagonal d * Hᵀ) * A
          _ = H * Matrix.diagonal d * (Hᵀ * H) * Matrix.diagonal lam * Hᵀ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
          _ = H * (Matrix.diagonal d * Matrix.diagonal lam) * Hᵀ := by
            rw [hHtH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = H * P * Hᵀ := by rw [hdl]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc A * (H * Matrix.diagonal d * Hᵀ) * A
          _ = (H * P * Hᵀ) * (H * Matrix.diagonal lam * Hᵀ) := by rw [hAG, hspec]
          _ = H * P * (Hᵀ * H) * Matrix.diagonal lam * Hᵀ := by simp only [Matrix.mul_assoc]
          _ = H * (P * Matrix.diagonal lam) * Hᵀ := by
            rw [hHtH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = A := by rw [hPl, ← hspec]
      · calc (H * Matrix.diagonal d * Hᵀ) * A * (H * Matrix.diagonal d * Hᵀ)
          _ = (H * P * Hᵀ) * (H * Matrix.diagonal d * Hᵀ) := by rw [hGA]
          _ = H * P * (Hᵀ * H) * Matrix.diagonal d * Hᵀ := by simp only [Matrix.mul_assoc]
          _ = H * (P * Matrix.diagonal d) * Hᵀ := by
            rw [hHtH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = H * Matrix.diagonal d * Hᵀ := by rw [hPd]
      · rw [hAG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      · rw [hGA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
    exact ⟨H, lam, hanti, hHtH, hspec, fun i => ⟨hpos_iff i, hzero i⟩, hMP⟩

/-! ### Result A.11 (Idempotent Matrices) -/

/-- ECON Result (A.11 spectral decomposition and trace of symmetric idempotent matrices).
For any square idempotent real matrix `A` (`A * A = A`, without assuming symmetry),
`trace A = rank A`. -/
theorem result_A_11_trace_eq_rank_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hIdem : A * A = A) :
    A.trace = (A.rank : ℝ) := by
  let e : Module.End ℝ (n → ℝ) := Matrix.toLin' A
  have he : IsIdempotentElem e := by
    change Matrix.toLin' A ∘ₗ Matrix.toLin' A = Matrix.toLin' A
    rw [← Matrix.toLin'_mul, hIdem]
  have hp : LinearMap.IsProj (LinearMap.range e) e := LinearMap.IsIdempotentElem.isProj_range e he
  rw [← Matrix.trace_toLin'_eq A]
  exact hp.trace

/-- ECON Result (A.11 spectral decomposition and trace of symmetric idempotent matrices).
(1) For any square idempotent real matrix `A` (`A * A = A`, without assuming symmetry),
`trace A = rank A`.
(2) If `A : Matrix (Fin k) (Fin k) ℝ` is symmetric and idempotent, then `A` is positive
semi-definite, `trace A = rank A`, and `A` admits an ordered spectral decomposition
`A = H * diag(I_r, 0_{k-r}) * Hᵀ` (`r = A.rank`, `Hᵀ * H = 1`) with `r` unit eigenvalues and
`k - r` zero eigenvalues. -/
theorem result_A_11_spectral_decomposition_trace_symmetric :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ},
      A * A = A → A.trace = (A.rank : ℝ)) ∧
    (∀ {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ},
      A.IsSymm → A * A = A →
        A.PosSemidef ∧ A.trace = (A.rank : ℝ) ∧
        ∃ (H : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ),
          Hᵀ * H = 1 ∧
          A = H * Matrix.diagonal lam * Hᵀ ∧
          (∀ i : Fin k, lam i = if (i : ℕ) < A.rank then (1 : ℝ) else 0)) := by
  refine ⟨fun hIdem => result_A_11_trace_eq_rank_idempotent hIdem, ?_⟩
  intro k A hSymm hIdem
  have hPSD : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun c => ?_
    have hq : star c ⬝ᵥ (A *ᵥ c) = (A *ᵥ c) ⬝ᵥ (A *ᵥ c) := by
      rw [star_trivial]
      calc c ⬝ᵥ (A *ᵥ c) = c ⬝ᵥ ((Aᵀ * A) *ᵥ c) := by rw [hSymm.eq, hIdem]
        _ = (A *ᵥ c) ⬝ᵥ (A *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hq]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨H, lam, _, hHtH, hspec, hrank_lam, _⟩ :=
    (theorem_A_4.{0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2) hPSD
  have hlam_idem : ∀ i : Fin k, lam i * lam i = lam i := by
    have hA2 : H * Matrix.diagonal (fun i => lam i * lam i) * Hᵀ = H * Matrix.diagonal lam * Hᵀ := by
      calc H * Matrix.diagonal (fun i => lam i * lam i) * Hᵀ
        _ = H * (Matrix.diagonal lam * Matrix.diagonal lam) * Hᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
        _ = (H * Matrix.diagonal lam * Hᵀ) * (H * Matrix.diagonal lam * Hᵀ) := by
          calc H * (Matrix.diagonal lam * Matrix.diagonal lam) * Hᵀ
            _ = H * Matrix.diagonal lam * (Hᵀ * H) * Matrix.diagonal lam * Hᵀ := by
              rw [hHtH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (H * Matrix.diagonal lam * Hᵀ) * (H * Matrix.diagonal lam * Hᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = A * A := by rw [← hspec]
        _ = H * Matrix.diagonal lam * Hᵀ := by rw [hIdem, hspec]
    have hdiag : Matrix.diagonal (fun i => lam i * lam i) = Matrix.diagonal lam := by
      calc Matrix.diagonal (fun i => lam i * lam i)
        _ = Hᵀ * (H * Matrix.diagonal (fun i => lam i * lam i) * Hᵀ) * H := by
          calc Matrix.diagonal (fun i => lam i * lam i)
            _ = (Hᵀ * H) * Matrix.diagonal (fun i => lam i * lam i) * (Hᵀ * H) := by
              rw [hHtH, Matrix.one_mul, Matrix.mul_one]
            _ = Hᵀ * (H * Matrix.diagonal (fun i => lam i * lam i) * Hᵀ) * H := by
              simp only [Matrix.mul_assoc]
        _ = Hᵀ * (H * Matrix.diagonal lam * Hᵀ) * H := by rw [hA2]
        _ = (Hᵀ * H) * Matrix.diagonal lam * (Hᵀ * H) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hHtH, Matrix.one_mul, Matrix.mul_one]
    intro i
    simpa using congr_fun (congr_fun hdiag i) i
  refine ⟨hPSD, result_A_11_trace_eq_rank_idempotent hIdem, H, lam, hHtH, hspec, ?_⟩
  intro i
  by_cases hi : (i : ℕ) < A.rank
  · have hpos : 0 < lam i := (hrank_lam i).1.mp hi
    have h1 : lam i = 1 := by
      have hsub : lam i * (lam i - 1) = 0 := by linarith [hlam_idem i]
      rcases mul_eq_zero.mp hsub with h0 | h1
      · linarith
      · linarith
    simp [hi, h1]
  · simp [hi, (hrank_lam i).2 (Nat.le_of_not_lt hi)]

/-- ECON Result (A.11 spectral decomposition and trace of symmetric idempotent matrices).
Every complex eigenvalue of an idempotent real matrix (`A * A = A`, symmetry not assumed) is
`0` or `1`. -/
theorem result_A_11_spectral_decomposition_trace_symmetric_eigenvalues {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hIdem : A * A = A) :
    ∀ z ∈ complexEigenvalues A, z = 0 ∨ z = 1 := by
  intro z hz
  have hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z := Polynomial.isRoot_of_mem_roots hz
  have hspec : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) :=
    Matrix.mem_spectrum_of_isRoot_charpoly hroot
  have hidem : IsIdempotentElem (A.map (algebraMap ℝ ℂ)) := by
    unfold IsIdempotentElem
    rw [← Matrix.map_mul, hIdem]
  have h01 := IsIdempotentElem.spectrum_subset ℂ hidem hspec
  simpa using h01

/-- ECON Result (A.11 Moore-Penrose generalized inverse of a symmetric idempotent matrix).
If `A` is real symmetric and idempotent (`Aᵀ = A` and `A * A = A`), then `A` is its own unique
Moore-Penrose generalized inverse (`A⁻ = A`). -/
theorem result_A_11_moore_penrose_generalized_inverse {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hIdem : A * A = A) :
    IsMoorePenroseInverse A A ∧ ∀ G : Matrix n n ℝ, IsMoorePenroseInverse A G ↔ G = A := by
  have hMP : IsMoorePenroseInverse A A := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hIdem, hIdem]
    · rw [hIdem, hIdem]
    · rw [hIdem, hSymm.eq]
    · rw [hIdem, hSymm.eq]
  exact ⟨hMP, fun G => ⟨fun hG => isMoorePenroseInverse_unique hG hMP, fun h => h ▸ hMP⟩⟩

/-- ECON Result (A.11 quadratic form bounds for idempotent matrices).
(1) If `A * A = A`, then `(1 - A) * (1 - A) = 1 - A` (without requiring symmetry).
(2) If `A` is symmetric and idempotent (`Aᵀ = A` and `A * A = A`), then for every conformable
vector `c`, `0 ≤ c'Ac ≤ c'c` and `0 ≤ c'(I - A)c ≤ c'c` (A.5)-(A.6). -/
theorem result_A_11_quadratic_form_bounds_idempotent {n : Type*} [Fintype n] [DecidableEq n] :
    (∀ {A : Matrix n n ℝ}, A * A = A → (1 - A) * (1 - A) = 1 - A) ∧
    (∀ {A : Matrix n n ℝ}, A.IsSymm → A * A = A → ∀ c : n → ℝ,
      (0 ≤ c ⬝ᵥ (A *ᵥ c) ∧ c ⬝ᵥ (A *ᵥ c) ≤ c ⬝ᵥ c) ∧
      (0 ≤ c ⬝ᵥ ((1 - A) *ᵥ c) ∧ c ⬝ᵥ ((1 - A) *ᵥ c) ≤ c ⬝ᵥ c)) := by
  have hidem_sub : ∀ {A : Matrix n n ℝ}, A * A = A → (1 - A) * (1 - A) = 1 - A := by
    intro A hIdem
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hIdem, sub_self, sub_zero]
  refine ⟨hidem_sub, ?_⟩
  intro A hSymm hIdem c
  have h1 : 0 ≤ c ⬝ᵥ (A *ᵥ c) := by
    have hq : c ⬝ᵥ (A *ᵥ c) = (A *ᵥ c) ⬝ᵥ (A *ᵥ c) := by
      calc c ⬝ᵥ (A *ᵥ c) = c ⬝ᵥ ((Aᵀ * A) *ᵥ c) := by rw [hSymm.eq, hIdem]
        _ = (A *ᵥ c) ⬝ᵥ (A *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hq]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hSymmB : (1 - A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hSymm.eq]
  have hIdemB : (1 - A) * (1 - A) = 1 - A := hidem_sub hIdem
  have h2 : 0 ≤ c ⬝ᵥ ((1 - A) *ᵥ c) := by
    have hq : c ⬝ᵥ ((1 - A) *ᵥ c) = ((1 - A) *ᵥ c) ⬝ᵥ ((1 - A) *ᵥ c) := by
      calc c ⬝ᵥ ((1 - A) *ᵥ c) = c ⬝ᵥ (((1 - A)ᵀ * (1 - A)) *ᵥ c) := by rw [hSymmB.eq, hIdemB]
        _ = ((1 - A) *ᵥ c) ⬝ᵥ ((1 - A) *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hq]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsum : c ⬝ᵥ (A *ᵥ c) + c ⬝ᵥ ((1 - A) *ᵥ c) = c ⬝ᵥ c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, add_sub_cancel]
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

/-- ECON Result (A.11 quadratic form bounds for idempotent matrices).
(1) If `A * A = A` (symmetry not assumed), then `rank (1 - A) + rank A = k`.
(2) If `A` is symmetric and idempotent, the equality cases of (A.5)-(A.6) are
`c'Ac = c'c ↔ A c = c` (that is, `c ∈ col A`) and `c'(I - A)c = c'c ↔ A c = 0`
(that is, `c ∈ ker A`). -/
theorem result_A_11_quadratic_form_bounds_idempotent_eq {n : Type*} [Fintype n]
    [DecidableEq n] :
    (∀ {A : Matrix n n ℝ}, A * A = A → (1 - A).rank + A.rank = Fintype.card n) ∧
    (∀ {A : Matrix n n ℝ}, A.IsSymm → A * A = A → ∀ c : n → ℝ,
      (c ⬝ᵥ (A *ᵥ c) = c ⬝ᵥ c ↔ A *ᵥ c = c) ∧
      (c ⬝ᵥ ((1 - A) *ᵥ c) = c ⬝ᵥ c ↔ A *ᵥ c = 0)) := by
  have hidem_sub : ∀ {A : Matrix n n ℝ}, A * A = A → (1 - A) * (1 - A) = 1 - A := by
    intro A hIdem
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hIdem, sub_self, sub_zero]
  refine ⟨fun {A} hIdem => ?_, fun {A} hSymm hIdem c => ?_⟩
  · have h1 := result_A_11_trace_eq_rank_idempotent (hidem_sub hIdem)
    have h2 := result_A_11_trace_eq_rank_idempotent hIdem
    rw [Matrix.trace_sub, Matrix.trace_one, h2] at h1
    have h3 : ((1 - A).rank : ℝ) + (A.rank : ℝ) = (Fintype.card n : ℝ) := by linarith
    exact_mod_cast h3
  · have hqA : c ⬝ᵥ (A *ᵥ c) = (A *ᵥ c) ⬝ᵥ (A *ᵥ c) := by
      calc c ⬝ᵥ (A *ᵥ c) = c ⬝ᵥ ((Aᵀ * A) *ᵥ c) := by rw [hSymm.eq, hIdem]
        _ = (A *ᵥ c) ⬝ᵥ (A *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hSymmB : (1 - A).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hSymm.eq]
    have hIdemB : (1 - A) * (1 - A) = 1 - A := hidem_sub hIdem
    have hqB : c ⬝ᵥ ((1 - A) *ᵥ c) = ((1 - A) *ᵥ c) ⬝ᵥ ((1 - A) *ᵥ c) := by
      calc c ⬝ᵥ ((1 - A) *ᵥ c) = c ⬝ᵥ (((1 - A)ᵀ * (1 - A)) *ᵥ c) := by
            rw [hSymmB.eq, hIdemB]
        _ = ((1 - A) *ᵥ c) ⬝ᵥ ((1 - A) *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hsum : c ⬝ᵥ (A *ᵥ c) + c ⬝ᵥ ((1 - A) *ᵥ c) = c ⬝ᵥ c := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, add_sub_cancel]
    have hIA : (1 - A) *ᵥ c = c - A *ᵥ c := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h0 : ((1 - A) *ᵥ c) ⬝ᵥ ((1 - A) *ᵥ c) = 0 := by linarith
      rw [dotProduct_self_eq_zero, hIA, sub_eq_zero] at h0
      exact h0.symm
    · have h0 : c ⬝ᵥ ((1 - A) *ᵥ c) = 0 := by rw [hIA, h, sub_self, dotProduct_zero]
      linarith
    · have h0 : (A *ᵥ c) ⬝ᵥ (A *ᵥ c) = 0 := by linarith
      exact dotProduct_self_eq_zero.mp h0
    · have h0 : c ⬝ᵥ (A *ᵥ c) = 0 := by rw [h, dotProduct_zero]
      linarith

/-! ### Result (A.13 eigendecomposition) -/

private theorem diagonalize_of_distinct_roots {K : Type*} [Field K] {n : Type*}
    [Fintype n] [DecidableEq n] (M : Matrix n n K) (lam : n → K)
    (hinj : Function.Injective lam) (hroot : ∀ i, M.charpoly.IsRoot (lam i)) :
    ∃ P : Matrix n n K, IsUnit P ∧
      M * P = P * Matrix.diagonal lam ∧
      M = P * Matrix.diagonal lam * P⁻¹ ∧
      P⁻¹ * M * P = Matrix.diagonal lam := by
  have hex : ∀ i : n, ∃ v : n → K, v ≠ 0 ∧ M *ᵥ v = lam i • v := by
    intro i
    have hdet : (Matrix.scalar n (lam i) - M).det = 0 := by
      have hm : (Matrix.charmatrix M).map (Polynomial.eval (lam i)) =
          Matrix.scalar n (lam i) - M := by
        ext r s
        by_cases hrs : r = s <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hrs]
      have hd := RingHom.map_det (Polynomial.evalRingHom (lam i)) (Matrix.charmatrix M)
      change Polynomial.eval (lam i) M.charpoly =
        ((Matrix.charmatrix M).map (Polynomial.eval (lam i))).det at hd
      rw [hm] at hd
      exact hd.symm.trans (hroot i)
    obtain ⟨v, hv0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsc : (Matrix.diagonal fun _ : n => lam i) *ᵥ v = lam i • v := by
      ext j; simp [Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, Matrix.scalar_apply, hsc, sub_eq_zero] at hker
    exact ⟨v, hv0, hker.symm⟩
  let v : n → (n → K) := fun i => Classical.choose (hex i)
  have hv_ne : ∀ i, v i ≠ 0 := fun i => (Classical.choose_spec (hex i)).1
  have hv_ev : ∀ i, M *ᵥ v i = lam i • v i := fun i => (Classical.choose_spec (hex i)).2
  let f : Module.End K (n → K) := Matrix.toLin' M
  have hhas : ∀ i, f.HasEigenvector (lam i) (v i) := by
    intro i
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨hv_ev i, hv_ne i⟩
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' f lam hinj v hhas
  let P : Matrix n n K := Matrix.of (fun r c => v c r)
  have hP_col : ∀ c, P *ᵥ Pi.single c 1 = v c := by
    intro c; ext r; simp [P]
  have hP_det : P.det ≠ 0 := by
    intro hd0
    obtain ⟨c, hc0, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ j, c j • v j = 0 := by
      ext r
      simpa [P, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hPc r
    exact hc0 (funext fun j => Fintype.linearIndependent_iff.mp hli c hsum j)
  have huP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP_det)
  have hdP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  have hMP : M * P = P * Matrix.diagonal lam := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hP_col, hv_ev, ← Matrix.mulVec_mulVec,
      Matrix.diagonal_mulVec_single, mul_one]
    have hps : Pi.single j (lam j) = lam j • Pi.single j (1 : K) := by
      ext x; simp [Pi.single_apply, mul_ite]
    rw [hps, Matrix.mulVec_smul, hP_col]
  have hM_eq : M = P * Matrix.diagonal lam * P⁻¹ := by
    calc M = M * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hdP, Matrix.mul_one]
      _ = (M * P) * P⁻¹ := (Matrix.mul_assoc M P P⁻¹).symm
      _ = P * Matrix.diagonal lam * P⁻¹ := by rw [hMP]
  have hPinvMP : P⁻¹ * M * P = Matrix.diagonal lam := by
    rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdP, Matrix.one_mul]
  exact ⟨P, huP, hMP, hM_eq, hPinvMP⟩

/-- ECON Result (A.13 eigendecomposition).
If a `k × k` real matrix `A` has `k` distinct eigenvalues (over `ℂ`, i.e., `(complexEigenvalues A).Nodup`),
then `A` is diagonalizable over `ℂ` via an invertible eigenvector matrix `P` (`A = P Λ P⁻¹` and
`P⁻¹ A P = Λ`), and `A` admits a real diagonalization `A = P_ℝ Λ_ℝ P_ℝ⁻¹` if and only if all
eigenvalues of `A` are real. -/
theorem result_A_13_eigendecomposition {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hdist : (complexEigenvalues A).Nodup) :
    (∃ (P : Matrix n n ℂ) (lam : n → ℂ),
      IsUnit P ∧
      A.map (algebraMap ℝ ℂ) * P = P * Matrix.diagonal lam ∧
      A.map (algebraMap ℝ ℂ) = P * Matrix.diagonal lam * P⁻¹ ∧
      P⁻¹ * A.map (algebraMap ℝ ℂ) * P = Matrix.diagonal lam) ∧
    ((∃ (P : Matrix n n ℝ) (lam : n → ℝ),
      IsUnit P ∧ A = P * Matrix.diagonal lam * P⁻¹ ∧
      P⁻¹ * A * P = Matrix.diagonal lam) ↔
      ∀ z ∈ complexEigenvalues A, z.im = 0) := by
  let AC : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  have hsp : AC.charpoly.Splits := IsAlgClosed.splits AC.charpoly
  have hcard_roots : (complexEigenvalues A).card = Fintype.card n := by
    rw [complexEigenvalues, Polynomial.splits_iff_card_roots.mp hsp,
      Matrix.charpoly_natDegree_eq_dim]
  let S : Finset ℂ := ⟨complexEigenvalues A, hdist⟩
  have hScard : S.card = Fintype.card n := hcard_roots
  let e : n ≃ S := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let lamC : n → ℂ := fun i => (e i : ℂ)
  have hinjC : Function.Injective lamC := Subtype.coe_injective.comp e.injective
  have hrootC : ∀ i : n, AC.charpoly.IsRoot (lamC i) := by
    intro i
    have hmem : lamC i ∈ AC.charpoly.roots := (e i).property
    exact Polynomial.isRoot_of_mem_roots hmem
  obtain ⟨PC, huPC, hMPC, hAC_eq, hPCinv⟩ := diagonalize_of_distinct_roots AC lamC hinjC hrootC
  refine ⟨⟨PC, lamC, huPC, hMPC, hAC_eq, hPCinv⟩, ?_⟩
  constructor
  · rintro ⟨PR, lamR, huPR, hAR_eq, _⟩ z hz
    have hdPR : IsUnit PR.det := (Matrix.isUnit_iff_isUnit_det PR).mp huPR
    have hcpR : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamR i)) := by
      rw [hAR_eq, Matrix.charpoly_mul_comm (PR * Matrix.diagonal lamR) PR⁻¹,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul PR hdPR, Matrix.one_mul,
        Matrix.charpoly_diagonal]
    have hcpC : AC.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamR i : ℂ)) := by
      rw [charpoly_map_algebraMap, hcpR]
      change (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (∏ i, (Polynomial.X - Polynomial.C (lamR i))) = _
      simp
    rw [complexEigenvalues, hcpC, Polynomial.roots_prod] at hz
    · simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
        Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hz
      rcases hz with ⟨i, rfl⟩
      exact Complex.ofReal_im (lamR i)
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  · intro hall_real
    let lamR : n → ℝ := fun i => (lamC i).re
    have hcoe : ∀ i, (lamR i : ℂ) = lamC i := by
      intro i
      have him : (lamC i).im = 0 := hall_real (lamC i) (e i).property
      exact Complex.ext rfl him.symm
    have hinjR : Function.Injective lamR := by
      intro i j hij
      apply hinjC
      rw [← hcoe i, ← hcoe j, hij]
    have hrootR : ∀ i : n, A.charpoly.IsRoot (lamR i) := by
      intro i
      have hc0 : Polynomial.eval (lamC i) AC.charpoly = 0 := hrootC i
      rw [← hcoe i, charpoly_map_algebraMap, Polynomial.eval_map] at hc0
      change Polynomial.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (lamR i)) A.charpoly = 0 at hc0
      rw [Polynomial.eval₂_hom] at hc0
      exact (FaithfulSMul.algebraMap_injective ℝ ℂ) (by simpa using hc0)
    obtain ⟨PR, huPR, _, hAR_eq, hPRinv⟩ := diagonalize_of_distinct_roots A lamR hinjR hrootR
    exact ⟨PR, lamR, huPR, hAR_eq, hPRinv⟩

/-! ### Result (A.13 singular value decomposition) & Moore-Penrose Existence -/

/-- ECON Result (A.13 singular value decomposition).
Singular Value Decomposition of a `k × r` real matrix `A`: there exist orthogonal matrices
`U : Matrix (Fin k) (Fin k) ℝ` (`Uᵀ * U = 1`, `U * Uᵀ = 1`), `V : Matrix (Fin r) (Fin r) ℝ`
(`Vᵀ * V = 1`, `V * Vᵀ = 1`), antitone non-negative singular values `σ : Fin r → ℝ` whose squares
are the eigenvalues of `Aᵀ * A` (with `σ j = 0` whenever `k ≤ j`), and rectangular diagonal matrix
`Λ : Matrix (Fin k) (Fin r) ℝ` (`Λ i j = σ j` for `(i : ℕ) = (j : ℕ)` and `0` off the main diagonal)
such that `A = U * Λ * Vᵀ`. -/
theorem result_A_13_singular_value_decomposition {k r : ℕ} (A : Matrix (Fin k) (Fin r) ℝ) :
    ∃ (U : Matrix (Fin k) (Fin k) ℝ) (Λ : Matrix (Fin k) (Fin r) ℝ)
      (V : Matrix (Fin r) (Fin r) ℝ) (σ : Fin r → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      Antitone σ ∧ (∀ j, 0 ≤ σ j) ∧ (∀ j : Fin r, k ≤ (j : ℕ) → σ j = 0) ∧
      Aᵀ * A = V * Matrix.diagonal (fun j => (σ j) ^ 2) * Vᵀ ∧
      (∀ (i : Fin k) (j : Fin r), Λ i j = if (i : ℕ) = (j : ℕ) then σ j else 0) ∧
      A = U * Λ * Vᵀ := by
  have hSymmATA : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨V, μ, hantiμ, hVtV, hVVt, hATA, _, _⟩ := ordered_spectral_decomposition hSymmATA
  have hAVtAV : (A * V)ᵀ * (A * V) = Matrix.diagonal μ := by
    calc (A * V)ᵀ * (A * V) = Vᵀ * (Aᵀ * A) * V := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᵀ * (V * Matrix.diagonal μ * Vᵀ) * V := by rw [hATA]
      _ = (Vᵀ * V) * Matrix.diagonal μ * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
  let colVec : Fin r → EuclideanSpace ℝ (Fin k) :=
    fun j => WithLp.toLp 2 (fun x => (A * V) x j)
  have hinner_col : ∀ j₁ j₂ : Fin r,
      inner ℝ (colVec j₁) (colVec j₂) = if j₁ = j₂ then μ j₁ else 0 := by
    intro j₁ j₂
    have hentry := congr_fun (congr_fun hAVtAV j₁) j₂
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at hentry
    simpa [colVec, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hentry
  have hnnμ : ∀ j : Fin r, 0 ≤ μ j := by
    intro j
    have h := hinner_col j j
    simp only [↓reduceIte] at h
    rw [← h]
    exact real_inner_self_nonneg
  let σ : Fin r → ℝ := fun j => Real.sqrt (μ j)
  have hnnσ : ∀ j, 0 ≤ σ j := fun j => Real.sqrt_nonneg (μ j)
  have hsqσ : ∀ j, (σ j) ^ 2 = μ j := fun j => Real.sq_sqrt (hnnμ j)
  have hantiσ : Antitone σ := fun i j hij => Real.sqrt_le_sqrt (hantiμ hij)
  have hσ_lt_k : ∀ j : Fin r, 0 < σ j → (j : ℕ) < k := by
    intro j hpos
    let w : Finset.Iic j → EuclideanSpace ℝ (Fin k) :=
      fun i => (σ i.1)⁻¹ • colVec i.1
    have hw_orth : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]
      intro i₁ i₂
      dsimp only [w]
      rw [real_inner_smul_left, real_inner_smul_right, hinner_col]
      by_cases hij : i₁ = i₂
      · subst hij
        have hpos₁ : 0 < σ i₁.1 := lt_of_lt_of_le hpos (hantiσ (Finset.mem_Iic.mp i₁.2))
        simp only [↓reduceIte, ← hsqσ]
        field_simp [hpos₁.ne']
      · have hij' : i₁.1 ≠ i₂.1 := fun h => hij (Subtype.ext h)
        simp [hij, hij']
    have hli : LinearIndependent ℝ w := hw_orth.linearIndependent
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Fin.card_Iic, finrank_euclideanSpace, Fintype.card_fin] at hcard
    omega
  let s : Set (Fin k) := {i : Fin k | ∃ h : (i : ℕ) < r, 0 < σ ⟨i, h⟩}
  let u₀ : Fin k → EuclideanSpace ℝ (Fin k) :=
    fun i => if h : (i : ℕ) < r then (σ ⟨i, h⟩)⁻¹ • colVec ⟨i, h⟩ else 0
  have hu₀_orth : Orthonormal ℝ (s.domRestrict u₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i₁, hr₁, hσ₁⟩ ⟨i₂, hr₂, _⟩
    simp only [Set.domRestrict_apply, u₀, hr₁, hr₂, ↓reduceDIte, Subtype.mk.injEq]
    rw [real_inner_smul_left, real_inner_smul_right, hinner_col]
    by_cases hij : i₁ = i₂
    · subst hij
      simp only [↓reduceIte, ← hsqσ]
      field_simp [hσ₁.ne']
    · have hij' : (⟨i₁, hr₁⟩ : Fin r) ≠ ⟨i₂, hr₂⟩ :=
        fun h => hij (Fin.ext (congr_arg (Fin.val : Fin r → ℕ) h))
      simp [hij, hij']
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Fintype.card (Fin k) := by
    simp [finrank_euclideanSpace]
  obtain ⟨uBasis, huBasis⟩ :=
    hu₀_orth.exists_orthonormalBasis_extension_of_card_eq hfinrank
  let U : Matrix (Fin k) (Fin k) ℝ :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.toMatrix uBasis.toBasis
  have hmemU : U ∈ Matrix.unitaryGroup (Fin k) ℝ :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toMatrix_orthonormalBasis_mem_unitary uBasis
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hmemU)
  have hUUt : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hmemU)
  have hU_apply : ∀ (x i : Fin k), U x i = (uBasis i).ofLp x := fun _ _ => rfl
  let Λ : Matrix (Fin k) (Fin r) ℝ :=
    Matrix.of fun (i : Fin k) (j : Fin r) => if (i : ℕ) = (j : ℕ) then σ j else 0
  have hAV_eq_UΛ : A * V = U * Λ := by
    ext x j
    conv_rhs => rw [Matrix.mul_apply]
    by_cases hσ : 0 < σ j
    · have hjk : (j : ℕ) < k := hσ_lt_k j hσ
      let i₀ : Fin k := ⟨j, hjk⟩
      have hsum : (∑ i : Fin k, U x i * Λ i j) = U x i₀ * σ j := by
        rw [Finset.sum_eq_single i₀]
        · simp [Λ, i₀]
        · intro i _ hi
          have hval : (i : ℕ) ≠ (j : ℕ) := fun hv => hi (Fin.ext hv)
          simp [Λ, hval]
        · intro hni; exact absurd (Finset.mem_univ i₀) hni
      have hi₀_mem : i₀ ∈ s := ⟨j.isLt, by simpa [i₀] using hσ⟩
      have hu_eq : uBasis i₀ = u₀ i₀ := huBasis i₀ hi₀_mem
      have hUx : U x i₀ = (σ j)⁻¹ * (A * V) x j := by
        rw [hU_apply, hu_eq]
        simp [u₀, i₀, j.isLt, colVec]
      rw [hsum, hUx, mul_right_comm, inv_mul_cancel₀ hσ.ne', one_mul]
    · have hσ0 : σ j = 0 := le_antisymm (le_of_not_gt hσ) (hnnσ j)
      have hrhs : (∑ i : Fin k, U x i * Λ i j) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [Λ, hσ0]
      have hμ0 : μ j = 0 := by rw [← hsqσ j, hσ0, sq, zero_mul]
      have hnorm0 : inner ℝ (colVec j) (colVec j) = 0 := by
        have hc := hinner_col j j
        simp only [↓reduceIte, hμ0] at hc
        exact hc
      have hcol0 : colVec j = 0 := inner_self_eq_zero.mp hnorm0
      have hlhs : (A * V) x j = 0 := congr_fun (congr_arg WithLp.ofLp hcol0) x
      rw [hlhs, hrhs]
  have hA_svd : A = U * Λ * Vᵀ := by
    calc A = A * (V * Vᵀ) := by rw [hVVt, Matrix.mul_one]
      _ = (A * V) * Vᵀ := (Matrix.mul_assoc A V Vᵀ).symm
      _ = U * Λ * Vᵀ := by rw [hAV_eq_UΛ]
  have hσ_ge_k : ∀ j : Fin r, k ≤ (j : ℕ) → σ j = 0 := by
    intro j hkj
    by_contra hne
    have hp : 0 < σ j := lt_of_le_of_ne (hnnσ j) (Ne.symm hne)
    have hlt := hσ_lt_k j hp
    omega
  have hATA' : Aᵀ * A = V * Matrix.diagonal (fun j => (σ j) ^ 2) * Vᵀ := by
    simpa only [hsqσ] using hATA
  exact ⟨U, Λ, V, σ, hUtU, hUUt, hVtV, hVVt, hantiσ, hnnσ, hσ_ge_k, hATA',
    fun i j => rfl, hA_svd⟩

private theorem reindex_mul_reindex {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (el : l ≃ l') (em : m ≃ m') (en : n ≃ n') (X : Matrix l m ℝ) (Y : Matrix m n ℝ) :
    Matrix.reindex el em X * Matrix.reindex em en Y = Matrix.reindex el en (X * Y) := by
  ext i k
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, ← em.symm.sum_comp]

/-- ECON Theorem A.4.
Existence and uniqueness of the Moore-Penrose generalized inverse (Definition A.6) for any finite
rectangular real matrix `A`. -/
theorem existsUnique_moorePenroseInverse {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ∃! G : Matrix n m ℝ, IsMoorePenroseInverse A G := by
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    Matrix.reindex em en A
  obtain ⟨U, Λ, V, σ, hUtU, _, hVtV, _, _, _, hσ_ge_k, _, hΛ, hA'⟩ :=
    result_A_13_singular_value_decomposition A'
  let Λp : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) ℝ :=
    Matrix.of fun j i => if (i : ℕ) = (j : ℕ) then (σ j)⁻¹ else 0
  have hΛΛp : Λ * Λp = Matrix.diagonal (fun i : Fin (Fintype.card m) =>
      if h : (i : ℕ) < Fintype.card n then (if σ ⟨i, h⟩ = 0 then 0 else 1) else 0) := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hi1n : (i₁ : ℕ) < Fintype.card n
    · let j₀ : Fin (Fintype.card n) := ⟨i₁, hi1n⟩
      rw [Finset.sum_eq_single j₀]
      · by_cases hi12 : i₁ = i₂
        · subst hi12
          by_cases hσ0 : σ j₀ = 0 <;> simp [hΛ, Λp, j₀, hi1n, hσ0]
        · have hv : (i₂ : ℕ) ≠ (j₀ : ℕ) := fun h => hi12 (Fin.ext h.symm)
          simp [hΛ, Λp, j₀, hi12, hv]
      · intro j _ hj
        have hv : (i₁ : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        simp [hΛ, hv]
      · intro hni; exact absurd (Finset.mem_univ j₀) hni
    · have hsum0 : (∑ j : Fin (Fintype.card n), Λ i₁ j * Λp j i₂) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hv : (i₁ : ℕ) ≠ (j : ℕ) := by omega
        simp [hΛ, hv]
      rw [hsum0]
      simp [hi1n]
  have hΛpΛ : Λp * Λ = Matrix.diagonal (fun j : Fin (Fintype.card n) =>
      if σ j = 0 then (0 : ℝ) else 1) := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hσ0 : σ j₁ = 0
    · have hsum0 : (∑ i : Fin (Fintype.card m), Λp j₁ i * Λ i j₂) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [Λp, hσ0]
      rw [hsum0]
      simp [hσ0]
    · have hj1m : (j₁ : ℕ) < Fintype.card m := by
        by_contra hge
        exact hσ0 (hσ_ge_k j₁ (Nat.le_of_not_lt hge))
      let i₀ : Fin (Fintype.card m) := ⟨j₁, hj1m⟩
      rw [Finset.sum_eq_single i₀]
      · by_cases hj12 : j₁ = j₂
        · subst hj12
          simp [Λp, hΛ, i₀, hσ0]
        · have hv : (i₀ : ℕ) ≠ (j₂ : ℕ) := fun h => hj12 (Fin.ext h)
          simp [Λp, hΛ, i₀, hj12, hv]
      · intro i _ hi
        have hv : (i : ℕ) ≠ (j₁ : ℕ) := fun h => hi (Fin.ext h)
        simp [Λp, hv]
      · intro hni; exact absurd (Finset.mem_univ i₀) hni
  have hΛΛpΛ : Λ * Λp * Λ = Λ := by
    rw [hΛΛp]
    ext i j
    rw [Matrix.diagonal_mul, hΛ i j]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hin : (i : ℕ) < Fintype.card n := hij ▸ j.isLt
      have hj_eq : (⟨i, hin⟩ : Fin (Fintype.card n)) = j := Fin.ext hij
      simp only [hin, ↓reduceDIte, hj_eq]
      by_cases hσ0 : σ j = 0 <;> simp [hij, hσ0]
    · simp [hij]
  have hΛpΛΛp : Λp * Λ * Λp = Λp := by
    rw [hΛpΛ]
    ext j i
    rw [Matrix.diagonal_mul]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · by_cases hσ0 : σ j = 0 <;> simp [Λp, hij, hσ0]
    · simp [Λp, hij]
  let G' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) ℝ := V * Λp * Uᵀ
  have hMP' : IsMoorePenroseInverse A' G' := by
    have hAG' : A' * G' = U * (Λ * Λp) * Uᵀ := by
      calc A' * G' = U * Λ * (Vᵀ * V) * Λp * Uᵀ := by
            rw [hA']; simp only [G', Matrix.mul_assoc]
        _ = U * (Λ * Λp) * Uᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hGA' : G' * A' = V * (Λp * Λ) * Vᵀ := by
      calc G' * A' = V * Λp * (Uᵀ * U) * Λ * Vᵀ := by
            rw [hA']; simp only [G', Matrix.mul_assoc]
        _ = V * (Λp * Λ) * Vᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A' * G' * A' = (U * (Λ * Λp) * Uᵀ) * (U * Λ * Vᵀ) := by rw [hAG', hA']
        _ = U * (Λ * Λp) * (Uᵀ * U) * Λ * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Λ * Λp * Λ) * Vᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A' := by rw [hΛΛpΛ, ← hA']
    · calc G' * A' * G' = (V * (Λp * Λ) * Vᵀ) * (V * Λp * Uᵀ) := by rw [hGA']
        _ = V * (Λp * Λ) * (Vᵀ * V) * Λp * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (Λp * Λ * Λp) * Uᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = G' := by rw [hΛpΛΛp]
    · rw [hAG', hΛΛp, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    · rw [hGA', hΛpΛ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
  let G : Matrix n m ℝ := Matrix.reindex en.symm em.symm G'
  have hA_eq : A = Matrix.reindex em.symm en.symm A' := by simp [A']
  have hMP : IsMoorePenroseInverse A G := by
    rcases hMP' with ⟨h1, h2, h3, h4⟩
    have hAG : A * G = Matrix.reindex em.symm em.symm (A' * G') := by
      calc A * G = Matrix.reindex em.symm en.symm A' * Matrix.reindex en.symm em.symm G' := by
            rw [← hA_eq]
        _ = Matrix.reindex em.symm em.symm (A' * G') := reindex_mul_reindex _ _ _ A' G'
    have hGA : G * A = Matrix.reindex en.symm en.symm (G' * A') := by
      calc G * A = Matrix.reindex en.symm em.symm G' * Matrix.reindex em.symm en.symm A' := by
            rw [← hA_eq]
        _ = Matrix.reindex en.symm en.symm (G' * A') := reindex_mul_reindex _ _ _ G' A'
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A * G * A
        _ = Matrix.reindex em.symm em.symm (A' * G') * Matrix.reindex em.symm en.symm A' := by
          rw [hAG, ← hA_eq]
        _ = Matrix.reindex em.symm en.symm (A' * G' * A') := reindex_mul_reindex _ _ _ _ A'
        _ = A := by rw [h1, ← hA_eq]
    · calc G * A * G
        _ = Matrix.reindex en.symm en.symm (G' * A') * Matrix.reindex en.symm em.symm G' := by
          rw [hGA]
        _ = Matrix.reindex en.symm em.symm (G' * A' * G') := reindex_mul_reindex _ _ _ _ G'
        _ = G := by rw [h2]
    · calc (A * G)ᵀ
        _ = (Matrix.reindex em.symm em.symm (A' * G'))ᵀ := by rw [hAG]
        _ = Matrix.reindex em.symm em.symm (A' * G')ᵀ := rfl
        _ = Matrix.reindex em.symm em.symm (A' * G') := by rw [h3]
        _ = A * G := hAG.symm
    · calc (G * A)ᵀ
        _ = (Matrix.reindex en.symm en.symm (G' * A'))ᵀ := by rw [hGA]
        _ = Matrix.reindex en.symm en.symm (G' * A')ᵀ := rfl
        _ = Matrix.reindex en.symm en.symm (G' * A') := by rw [h4]
        _ = G * A := hGA.symm
  exact ⟨G, hMP, fun H hH => isMoorePenroseInverse_unique hH hMP⟩

/-- ECON Theorem A.4.
Canonical Moore-Penrose generalized inverse `A⁻` (Definition A.6) of a finite rectangular real
matrix `A`. -/
def moorePenroseInverse {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix n m ℝ :=
  (existsUnique_moorePenroseInverse A).choose

/-- ECON Theorem A.4.
The canonical Moore-Penrose generalized inverse `moorePenroseInverse A` satisfies all four Penrose
equations. -/
theorem moorePenroseInverse_spec {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    IsMoorePenroseInverse A (moorePenroseInverse A) :=
  (existsUnique_moorePenroseInverse A).choose_spec.1

/-- ECON Theorem A.4.
Characterization of `moorePenroseInverse A` as the unique matrix satisfying `IsMoorePenroseInverse A G`. -/
theorem isMoorePenroseInverse_iff_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {G : Matrix n m ℝ} :
    IsMoorePenroseInverse A G ↔ G = moorePenroseInverse A :=
  ⟨fun hG => isMoorePenroseInverse_unique hG (moorePenroseInverse_spec A),
   fun h => h ▸ moorePenroseInverse_spec A⟩

end Hansen_METRICS.AppA
