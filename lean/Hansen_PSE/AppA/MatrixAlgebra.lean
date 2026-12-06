import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
PSE Appendix A, Part 4: Matrix Algebra (Section A.11).
-/

noncomputable section

open Matrix Finset

namespace Hansen_PSE.AppA

/-- PSE Result (A.11 matrix inverse properties).
Book Definition (A.11 nonsingular matrix): a square real matrix `A` is nonsingular if there
is no nonzero vector `c` with `A *ᵥ c = 0`. -/
def IsBookNonsingular {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ¬∃ c : n → ℝ, c ≠ 0 ∧ A *ᵥ c = 0

/-- PSE Result (A.11 matrix inverse properties).
Equivalence between the book's trivial-kernel definition of nonsingularity, `A.det ≠ 0`, and
matrix invertibility `IsUnit A`. -/
theorem isBookNonsingular_iff_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    IsBookNonsingular A ↔ IsUnit A := by
  rw [IsBookNonsingular, Matrix.exists_mulVec_eq_zero_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- PSE Result (A.11 cyclic property of trace).
For conformable real matrices `A : Matrix m n ℝ` and `B : Matrix n m ℝ`,
`trace (A * B) = trace (B * A)`. -/
theorem result_A_11_cyclic_property_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) :
    Matrix.trace (A * B) = Matrix.trace (B * A) :=
  Matrix.trace_mul_comm A B

/-- PSE Result (A.11 matrix inverse properties).
For square real matrices `A` and `C`, `(A⁻¹)ᵀ = (Aᵀ)⁻¹` and `(A * C)⁻¹ = C⁻¹ * A⁻¹`
(holds for all nonsingular `A, C`, and unconditionally for Mathlib's nonsingular inverse). -/
theorem result_A_11_matrix_inverse_properties {n : Type*} [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℝ) :
    (A⁻¹)ᵀ = (Aᵀ)⁻¹ ∧ (A * C)⁻¹ = C⁻¹ * A⁻¹ :=
  ⟨Matrix.transpose_nonsing_inv A, Matrix.mul_inv_rev A C⟩

/-- PSE Result (A.11 positive definite matrix properties).
Part 1: if `B` is positive semidefinite and `G` is any conformable real matrix, then `Gᵀ * B * G`
is positive semidefinite. -/
theorem result_A_11_positive_definite_matrix_part1 {m k : Type*} [Fintype m] [Fintype k]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) (G : Matrix m k ℝ) :
    (Gᵀ * B * G).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same G

/-- PSE Result (A.11 positive definite matrix properties).
Part 2: if `A` is positive definite, then `A` is nonsingular (`IsBookNonsingular A` and
`IsUnit A`), `A * A⁻¹ = 1`, `A⁻¹ * A = 1`, and `A⁻¹` is positive definite. -/
theorem result_A_11_positive_definite_matrix_part2 {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) :
    IsBookNonsingular A ∧ IsUnit A ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧ A⁻¹.PosDef := by
  have hu : IsUnit A := hA.isUnit
  have hudet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  exact ⟨(isBookNonsingular_iff_isUnit A).mpr hu, hu,
    Matrix.mul_nonsing_inv A hudet, Matrix.nonsing_inv_mul A hudet, hA.inv⟩

/-- PSE Result (A.11 positive definite matrix properties).
Part 3: if `A` is positive definite, then there exists a nonsingular matrix `C` (`IsUnit C`)
such that `A = C * Cᵀ`. -/
theorem result_A_11_positive_definite_matrix_part3 {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) :
    ∃ C : Matrix k k ℝ, IsUnit C ∧ A = C * Cᵀ := by
  have hH : A.IsHermitian := hA.isHermitian
  let U : Matrix k k ℝ := (hH.eigenvectorUnitary : Matrix k k ℝ)
  let d : k → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let D : Matrix k k ℝ := Matrix.diagonal d
  have hU : IsUnit U := Unitary.isUnit_coe
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    exact (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
  refine ⟨U * D, hU.mul hD, ?_⟩
  have hDD : D * Dᵀ = Matrix.diagonal (hH.eigenvalues) := by
    dsimp only [D, d]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  calc A
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := hspec
    _ = U * (D * Dᵀ) * Uᵀ := by
      have hcast : (RCLike.ofReal ∘ hH.eigenvalues : k → ℝ) = hH.eigenvalues := rfl
      rw [hcast, ← hDD, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    _ = (U * D) * (U * D)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- PSE Result (A.11 positive definite matrix properties).
Combined properties of positive semidefinite and positive definite real matrices. -/
theorem result_A_11_positive_definite_matrix :
    (∀ {m k : Type*} [Fintype m] [Fintype k] {B : Matrix m m ℝ},
      B.PosSemidef → ∀ G : Matrix m k ℝ, (Gᵀ * B * G).PosSemidef) ∧
    (∀ {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ},
      A.PosDef → IsBookNonsingular A ∧ IsUnit A ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧ A⁻¹.PosDef) ∧
    (∀ {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ},
      A.PosDef → ∃ C : Matrix k k ℝ, IsUnit C ∧ A = C * Cᵀ) :=
  ⟨fun hB G => result_A_11_positive_definite_matrix_part1 hB G,
   fun hA => result_A_11_positive_definite_matrix_part2 hA,
   fun hA => result_A_11_positive_definite_matrix_part3 hA⟩

/-- PSE Result (A.11 determinant properties).
Part 1: `det A = 0` if and only if `A` is singular (`∃ v ≠ 0, A *ᵥ v = 0`, equivalently
`¬IsBookNonsingular A`). -/
theorem result_A_11_determinant_properties_part1 {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) :
    (A.det = 0 ↔ ∃ v : k → ℝ, v ≠ 0 ∧ A *ᵥ v = 0) ∧
      (A.det = 0 ↔ ¬IsBookNonsingular A) := by
  have h := (Matrix.exists_mulVec_eq_zero_iff (M := A)).symm
  exact ⟨h, h.trans (not_not.symm)⟩

/-- PSE Result (A.11 determinant properties).
Part 2: `(A⁻¹).det = 1 / A.det` (holds for all real square matrices `A`, and in particular for
nonsingular `A` where `A.det ≠ 0`). -/
theorem result_A_11_determinant_properties_part2 {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) :
    (A⁻¹).det = 1 / A.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', one_div]

/-- PSE Result (A.11 determinant properties).
Combined singularity characterization and inverse determinant identity. -/
theorem result_A_11_determinant_properties {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) :
    (A.det = 0 ↔ ∃ v : k → ℝ, v ≠ 0 ∧ A *ᵥ v = 0) ∧ (A⁻¹).det = 1 / A.det :=
  ⟨(result_A_11_determinant_properties_part1 A).1,
   result_A_11_determinant_properties_part2 A⟩

end Hansen_PSE.AppA
