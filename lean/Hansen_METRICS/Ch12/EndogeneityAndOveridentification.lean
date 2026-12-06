import Hansen_METRICS.Ch12.TwoSLSAndAsymptotics
import Hansen_PSE.Common.StudentT
import Hansen_PSE.Common.FisherF

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch12

open Hansen_PSE.Common

/-! ### Clean Block-Matrix Bridge (`stackCols` ↔ `Sum.elim` / `Matrix.fromBlocks`) -/

private lemma stackCols_submatrix_finSumFin {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ) :
    (stackCols A B).submatrix id finSumFinEquiv =
      Matrix.of fun (i : Fin n) (c : Fin m₁ ⊕ Fin m₂) =>
        match c with
        | Sum.inl a => A i a
        | Sum.inr b => B i b := by
  ext i c
  cases c with
  | inl a =>
    change stackCols A B i (Fin.castAdd m₂ a) = A i a
    simp [stackCols, a.isLt]
  | inr b =>
    change stackCols A B i (Fin.natAdd m₁ b) = B i b
    have hb : ¬ ((Fin.natAdd m₁ b).1 < m₁) := by simp
    simp only [stackCols, Matrix.of_apply, hb, ↓reduceDIte]
    exact congrArg (B i) (Fin.ext (by simp))

private lemma stackCols_castAdd {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ)
    (i : Fin n) (a : Fin m₁) :
    stackCols A B i (Fin.castAdd m₂ a) = A i a := by
  simp [stackCols, a.isLt]

private lemma stackCols_natAdd {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ)
    (i : Fin n) (b : Fin m₂) :
    stackCols A B i (Fin.natAdd m₁ b) = B i b := by
  have hb : ¬ ((Fin.natAdd m₁ b).1 < m₁) := by simp
  simp only [stackCols, Matrix.of_apply, hb, ↓reduceDIte]
  exact congrArg (B i) (Fin.ext (by simp))

private lemma dotProduct_mulVec_adj {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (u : Fin m → ℝ) (v : Fin p → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma mul_stackCols {p n m₁ m₂ : ℕ}
    (M : Matrix (Fin p) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ) :
    M * stackCols A B = stackCols (M * A) (M * B) := by
  ext i j
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective j
  cases c with
  | inl a =>
    change (M * stackCols A B) i (Fin.castAdd m₂ a) =
      stackCols (M * A) (M * B) i (Fin.castAdd m₂ a)
    simp [Matrix.mul_apply, stackCols_castAdd]
  | inr b =>
    change (M * stackCols A B) i (Fin.natAdd m₁ b) =
      stackCols (M * A) (M * B) i (Fin.natAdd m₁ b)
    simp [Matrix.mul_apply, stackCols_natAdd]

private lemma stackCols_mulVec_sumElim {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ)
    (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) :
    stackCols A B *ᵥ (Sum.elim v₁ v₂ ∘ finSumFinEquiv.symm) = A *ᵥ v₁ + B *ᵥ v₂ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Function.comp_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [finSumFinEquiv.symm_apply_apply]
    change stackCols A B i (Fin.castAdd m₂ a) * v₁ a = A i a * v₁ a
    rw [stackCols_castAdd]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [finSumFinEquiv.symm_apply_apply]
    change stackCols A B i (Fin.natAdd m₁ b) * v₂ b = B i b * v₂ b
    rw [stackCols_natAdd]

private lemma transpose_stackCols_mulVec_finSum {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ) (y : Fin n → ℝ) :
    ((stackCols A B)ᵀ *ᵥ y) ∘ finSumFinEquiv = Sum.elim (Aᵀ *ᵥ y) (Bᵀ *ᵥ y) := by
  ext c
  cases c with
  | inl a =>
    change ((stackCols A B)ᵀ *ᵥ y) (Fin.castAdd m₂ a) = (Aᵀ *ᵥ y) a
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stackCols_castAdd]
  | inr b =>
    change ((stackCols A B)ᵀ *ᵥ y) (Fin.natAdd m₁ b) = (Bᵀ *ᵥ y) b
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stackCols_natAdd]

private lemma gram_stackCols_submatrix {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ) :
    ((stackCols A B)ᵀ * stackCols A B).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (Aᵀ * A) (Aᵀ * B) (Bᵀ * A) (Bᵀ * B) := by
  ext r c
  cases r with
  | inl a₁ =>
    cases c with
    | inl a₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.castAdd m₂ a₁) (Fin.castAdd m₂ a₂) =
        (Aᵀ * A) a₁ a₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_castAdd]
    | inr b₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.castAdd m₂ a₁) (Fin.natAdd m₁ b₂) =
        (Aᵀ * B) a₁ b₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_castAdd, stackCols_natAdd]
  | inr b₁ =>
    cases c with
    | inl a₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.natAdd m₁ b₁) (Fin.castAdd m₂ a₂) =
        (Bᵀ * A) b₁ a₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_castAdd, stackCols_natAdd]
    | inr b₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₂) =
        (Bᵀ * B) b₁ b₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_natAdd]

private lemma sum_elim_dotProduct_elim {m₁ m₂ : ℕ}
    (u₁ v₁ : Fin m₁ → ℝ) (u₂ v₂ : Fin m₂ → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma inv_mul_eq_of_mul_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (h1 : A * B = 1) (h2 : B * A = 1) :
    IsUnit A ∧ IsUnit A.det ∧ A⁻¹ = B := by
  have hu : IsUnit A := ⟨⟨A, B, h1, h2⟩, rfl⟩
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hinv : A⁻¹ = B := by
    calc A⁻¹ = A⁻¹ * (A * B) := by rw [h1, Matrix.mul_one]
      _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  exact ⟨hu, hd, hinv⟩

private lemma submatrix_inv_equiv {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : J ≃ I) {A : Matrix I I ℝ} (hA : IsUnit A.det) :
    (A⁻¹).submatrix e e = (A.submatrix e e)⁻¹ := by
  refine ((inv_mul_eq_of_mul_eq_one ?_ ?_).2.2).symm
  · ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.sum_comp (fun j => A (e r) j * A⁻¹ j (e c))]
    change (A * A⁻¹) (e r) (e c) = _
    rw [Matrix.mul_nonsing_inv _ hA, Matrix.one_apply]
    by_cases hrc : r = c <;> simp [hrc]
  · ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.sum_comp (fun j => A⁻¹ (e r) j * A j (e c))]
    change (A⁻¹ * A) (e r) (e c) = _
    rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_apply]
    by_cases hrc : r = c <;> simp [hrc]

private lemma posDef_fromBlocks_diag {m₁ m₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin m₁) ℝ} {B : Matrix (Fin m₂) (Fin m₂) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have hAsym : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian
  have hBsym : Bᵀ = B := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hB.isHermitian
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hAsym, hBsym]
    simp
  · simp only [star_trivial]
    let v₁ : Fin m₁ → ℝ := v ∘ Sum.inl
    let v₂ : Fin m₂ → ℝ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim v₁ v₂ := by ext x; cases x <;> rfl
    rw [hv_eq, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      sum_elim_dotProduct_elim]
    have hne : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hv (by rw [hv_eq, hboth.1, hboth.2]; ext x; cases x <;> rfl)
    have hnn1 : 0 ≤ v₁ ⬝ᵥ (A *ᵥ v₁) := by
      by_cases h1 : v₁ = 0
      · simp [h1]
      · have hp : 0 < star v₁ ⬝ᵥ (A *ᵥ v₁) := hA.dotProduct_mulVec_pos h1
        rw [star_trivial] at hp; exact hp.le
    have hnn2 : 0 ≤ v₂ ⬝ᵥ (B *ᵥ v₂) := by
      by_cases h2 : v₂ = 0
      · simp [h2]
      · have hp : 0 < star v₂ ⬝ᵥ (B *ᵥ v₂) := hB.dotProduct_mulVec_pos h2
        rw [star_trivial] at hp; exact hp.le
    rcases hne with h1 | h2
    · have hp : 0 < star v₁ ⬝ᵥ (A *ᵥ v₁) := hA.dotProduct_mulVec_pos h1
      rw [star_trivial] at hp; linarith
    · have hp : 0 < star v₂ ⬝ᵥ (B *ᵥ v₂) := hB.dotProduct_mulVec_pos h2
      rw [star_trivial] at hp; linarith

private lemma fromBlocks_diag_inv {m₁ m₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin m₁) ℝ} {B : Matrix (Fin m₂) (Fin m₂) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := by
  refine (inv_mul_eq_of_mul_eq_one ?_ ?_).2.2
  · rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ hA, Matrix.mul_nonsing_inv _ hB, Matrix.fromBlocks_one]
  · rw [Matrix.fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, Matrix.fromBlocks_one]

private lemma posDef_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) {M : Matrix I I ℝ} (hM : M.PosDef) :
    (M.submatrix e.symm e.symm).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    have hs : Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian
    exact congrFun (congrArg (fun X => X (e.symm a)) hs) (e.symm b)
  · simp only [star_trivial]
    let u : I → ℝ := v ∘ e
    have hu_ne : u ≠ 0 := fun h0 => hv (by ext j; simpa [u] using congrFun h0 (e.symm j))
    have hdot : v ⬝ᵥ ((M.submatrix e.symm e.symm) *ᵥ v) = u ⬝ᵥ (M *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, u, Function.comp_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e.symm_apply_apply]
      congr 1
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => by rw [e.symm_apply_apply]
    rw [hdot]
    have hp : 0 < star u ⬝ᵥ (M *ᵥ u) := hM.dotProduct_mulVec_pos hu_ne
    rwa [star_trivial] at hp

private lemma projMat_symm_idem {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hAA : (Aᵀ * A).PosDef) :
    (projMat A)ᵀ = projMat A ∧
      projMat A * projMat A = projMat A ∧
      projMat A * A = A ∧
      (annihMat A)ᵀ = annihMat A ∧
      annihMat A * annihMat A = annihMat A ∧
      annihMat A * A = 0 ∧
      projMat A * annihMat A = 0 := by
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAA.isUnit
  have hinv_symm : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hAA.inv.isHermitian
  have hPsym : (projMat A)ᵀ = projMat A := by
    unfold projMat
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hinv_symm, Matrix.mul_assoc]
  have hPA : projMat A * A = A := by
    unfold projMat
    calc A * (Aᵀ * A)⁻¹ * Aᵀ * A = A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hPidem : projMat A * projMat A = projMat A := by
    unfold projMat
    calc (A * (Aᵀ * A)⁻¹ * Aᵀ) * (A * (Aᵀ * A)⁻¹ * Aᵀ)
        = (A * ((Aᵀ * A)⁻¹ * (Aᵀ * A))) * (Aᵀ * A)⁻¹ * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = A * (Aᵀ * A)⁻¹ * Aᵀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hMsym : (annihMat A)ᵀ = annihMat A := by
    unfold annihMat; rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym]
  have hMidem : annihMat A * annihMat A = annihMat A := by
    unfold annihMat
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self, sub_zero]
  have hMA : annihMat A * A = 0 := by
    unfold annihMat; rw [Matrix.sub_mul, Matrix.one_mul, hPA, sub_self]
  have hPM : projMat A * annihMat A = 0 := by
    unfold annihMat; rw [Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self]
  exact ⟨hPsym, hPidem, hPA, hMsym, hMidem, hMA, hPM⟩

private lemma posDef_gram_of_rank_eq {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hrk : M.rank = k) : (Mᵀ * M).PosDef := by
  have hinj : Function.Injective M.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec M).mp hrk
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj

/-! ### Result 12.28 (Algebraic Equivalence of Control Function OLS and 2SLS) -/

private lemma control_function_gram_inv_and_ols
    {n k₁ k₂ ℓ₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin k₂) ℝ)
    (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (Y : Fin n → ℝ)
    (hZZ : ((stackCols X₁ Z₂)ᵀ * stackCols X₁ Z₂).PosDef)
    (hrank_PZX : (projMat (stackCols X₁ Z₂) * stackCols X₁ X₂).rank = k₁ + k₂)
    (hX₂MZ : (X₂ᵀ * annihMat (stackCols X₁ Z₂) * X₂).PosDef) :
    let X := stackCols X₁ X₂
    let Z := stackCols X₁ Z₂
    let U_hat₂ := annihMat Z * X₂
    let D := stackCols X U_hat₂
    let θ_hat := (Dᵀ * D)⁻¹ *ᵥ (Dᵀ *ᵥ Y)
    (Dᵀ * D).PosDef ∧
      (fun j : Fin (k₁ + k₂) => θ_hat (Fin.castAdd k₂ j)) = twoSLSMat X Z Y ∧
      (fun j : Fin k₂ => θ_hat (Fin.natAdd (k₁ + k₂) j)) =
        (U_hat₂ᵀ * U_hat₂)⁻¹ *ᵥ (U_hat₂ᵀ *ᵥ Y) -
          (fun j : Fin k₂ => twoSLSMat X Z Y (Fin.natAdd k₁ j)) ∧
      ((Dᵀ * D)⁻¹).submatrix (Fin.natAdd (k₁ + k₂)) (Fin.natAdd (k₁ + k₂)) =
        ((Xᵀ * projMat Z * X)⁻¹).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁) +
          (U_hat₂ᵀ * U_hat₂)⁻¹ := by
  intro X Z U_hat₂ D θ_hat
  obtain ⟨hPsym, hPidem, _, hMsym, hMidem, _, hPM⟩ := projMat_symm_idem hZZ
  obtain ⟨hX₁_pd, _, _, hPZ_decomp, _⟩ := instrument_proj_decomp X₁ Z₂ hZZ
  obtain ⟨_, _, hP₁X₁, hM₁sym, _, hM₁X₁, _⟩ := projMat_symm_idem hX₁_pd
  have hPZX₁ : projMat Z * X₁ = X₁ := by
    rw [hPZ_decomp, Matrix.add_mul, hP₁X₁]
    have h0 : projMat (annihMat X₁ * Z₂) * X₁ = 0 := by
      unfold projMat
      calc annihMat X₁ * Z₂ * ((annihMat X₁ * Z₂)ᵀ * (annihMat X₁ * Z₂))⁻¹ * (annihMat X₁ * Z₂)ᵀ * X₁
          = annihMat X₁ * Z₂ * ((annihMat X₁ * Z₂)ᵀ * (annihMat X₁ * Z₂))⁻¹ *
              (Z₂ᵀ * (annihMat X₁ * X₁)) := by
                rw [Matrix.transpose_mul, hM₁sym]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hM₁X₁, Matrix.mul_zero, Matrix.mul_zero]
    rw [h0, add_zero]
  set W_hat := projMat Z * X
  have hW_split : W_hat = stackCols X₁ (projMat Z * X₂) := by
    dsimp [W_hat, X]; rw [mul_stackCols, hPZX₁]
  have hWW_eq : W_hatᵀ * W_hat = Xᵀ * projMat Z * X := by
    dsimp [W_hat]
    rw [Matrix.transpose_mul, hPsym]
    calc Xᵀ * projMat Z * (projMat Z * X)
        = Xᵀ * (projMat Z * projMat Z) * X := by simp only [Matrix.mul_assoc]
      _ = Xᵀ * projMat Z * X := by rw [hPidem]
  have hWW_pd : (W_hatᵀ * W_hat).PosDef := posDef_gram_of_rank_eq hrank_PZX
  have hWW_det : IsUnit (W_hatᵀ * W_hat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hWW_pd.isUnit
  have hUU_eq : U_hat₂ᵀ * U_hat₂ = X₂ᵀ * annihMat Z * X₂ := by
    dsimp [U_hat₂]
    rw [Matrix.transpose_mul, hMsym]
    calc X₂ᵀ * annihMat Z * (annihMat Z * X₂)
        = X₂ᵀ * (annihMat Z * annihMat Z) * X₂ := by simp only [Matrix.mul_assoc]
      _ = X₂ᵀ * annihMat Z * X₂ := by rw [hMidem]
  have hUU_pd : (U_hat₂ᵀ * U_hat₂).PosDef := by rwa [hUU_eq]
  have hUU_det : IsUnit (U_hat₂ᵀ * U_hat₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUU_pd.isUnit
  have hWU0 : W_hatᵀ * U_hat₂ = 0 := by
    dsimp [W_hat, U_hat₂]
    rw [Matrix.transpose_mul, hPsym]
    calc Xᵀ * projMat Z * (annihMat Z * X₂)
        = Xᵀ * (projMat Z * annihMat Z) * X₂ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPM, Matrix.mul_zero, Matrix.zero_mul]
  have hUW0 : U_hat₂ᵀ * W_hat = 0 := by
    ext a b
    simpa [Matrix.transpose_apply, Matrix.mul_apply, mul_comm] using
      congrFun (congrArg (fun M => M b) hWU0) a
  -- Work on Sum-indexed space Fin (k₁ + k₂) ⊕ Fin k₂ via e := finSumFinEquiv
  let e := (finSumFinEquiv : Fin (k₁ + k₂) ⊕ Fin k₂ ≃ Fin ((k₁ + k₂) + k₂))
  let S_sel : Matrix (Fin k₂) (Fin (k₁ + k₂)) ℝ :=
    Matrix.of fun j q => if q = Fin.natAdd k₁ j then 1 else 0
  have hS_mulVec : ∀ b : Fin (k₁ + k₂) → ℝ, S_sel *ᵥ b = fun j => b (Fin.natAdd k₁ j) := by
    intro b; ext j
    simp [S_sel, Matrix.mulVec, dotProduct]
  let R_sum : Matrix (Fin (k₁ + k₂) ⊕ Fin k₂) (Fin (k₁ + k₂) ⊕ Fin k₂) ℝ :=
    Matrix.fromBlocks 1 0 S_sel 1
  let R_sum_inv : Matrix (Fin (k₁ + k₂) ⊕ Fin k₂) (Fin (k₁ + k₂) ⊕ Fin k₂) ℝ :=
    Matrix.fromBlocks 1 0 (-S_sel) 1
  have hRR_sum : R_sum * R_sum_inv = 1 := by
    dsimp [R_sum, R_sum_inv]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hRinvR_sum : R_sum_inv * R_sum = 1 := by
    dsimp [R_sum, R_sum_inv]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  obtain ⟨hR_unit, hR_det, hR_inv_eq⟩ := inv_mul_eq_of_mul_eq_one hRR_sum hRinvR_sum
  have hR_inj : Function.Injective R_sum.mulVec := fun u v huv => by
    calc u = (R_sum_inv * R_sum) *ᵥ u := by rw [hRinvR_sum, Matrix.one_mulVec]
      _ = R_sum_inv *ᵥ (R_sum *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = R_sum_inv *ᵥ (R_sum *ᵥ v) := by rw [huv]
      _ = (R_sum_inv * R_sum) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = v := by rw [hRinvR_sum, Matrix.one_mulVec]
  set G := stackCols W_hat U_hat₂
  have hGG_sum : (Gᵀ * G).submatrix e e = Matrix.fromBlocks (W_hatᵀ * W_hat) 0 0 (U_hat₂ᵀ * U_hat₂) := by
    dsimp [G]
    rw [gram_stackCols_submatrix, hWU0, hUW0]
  -- Show D.submatrix id e = (G.submatrix id e) * R_sum
  have hD_eq_GR : D.submatrix id e = G.submatrix id e * R_sum := by
    apply Matrix.ext_of_mulVec_single
    intro c
    rw [← Matrix.mulVec_mulVec]
    set v := (Pi.single c (1 : ℝ) : Fin (k₁ + k₂) ⊕ Fin k₂ → ℝ)
    let v₁ : Fin (k₁ + k₂) → ℝ := v ∘ Sum.inl
    let v₂ : Fin k₂ → ℝ := v ∘ Sum.inr
    have hv : v = Sum.elim v₁ v₂ := by ext x; cases x <;> rfl
    have hRv : R_sum *ᵥ v = Sum.elim v₁ (S_sel *ᵥ v₁ + v₂) := by
      rw [hv]; dsimp [R_sum]; rw [Matrix.fromBlocks_mulVec]; simp
    have hsub_mv : ∀ M : Matrix (Fin n) (Fin ((k₁ + k₂) + k₂)) ℝ, ∀ w : Fin (k₁ + k₂) ⊕ Fin k₂ → ℝ,
        M.submatrix id e *ᵥ w = M *ᵥ (w ∘ e.symm) := by
      intro M w; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun x _ => by rw [e.symm_apply_apply]
    rw [hsub_mv D v, hRv, hsub_mv G, hv]
    dsimp [D, G]
    rw [stackCols_mulVec_sumElim X U_hat₂ v₁ v₂,
      stackCols_mulVec_sumElim W_hat U_hat₂ v₁ (S_sel *ᵥ v₁ + v₂)]
    let b₁ : Fin k₁ → ℝ := v₁ ∘ Fin.castAdd k₂
    let b₂ : Fin k₂ → ℝ := v₁ ∘ Fin.natAdd k₁
    have hv₁_eq : v₁ = Sum.elim b₁ b₂ ∘ finSumFinEquiv.symm := by
      ext q
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
      rw [Function.comp_apply, finSumFinEquiv.symm_apply_apply]
      cases s <;> rfl
    have hSv₁ : S_sel *ᵥ v₁ = b₂ := by rw [hS_mulVec]; rfl
    have hXv₁ : X *ᵥ v₁ = X₁ *ᵥ b₁ + X₂ *ᵥ b₂ := by
      dsimp [X]; rw [hv₁_eq, stackCols_mulVec_sumElim]
    have hWv₁ : W_hat *ᵥ v₁ = X₁ *ᵥ b₁ + (projMat Z * X₂) *ᵥ b₂ := by
      rw [hW_split, hv₁_eq, stackCols_mulVec_sumElim]
    have hX₂_split : (projMat Z * X₂) *ᵥ b₂ + U_hat₂ *ᵥ b₂ = X₂ *ᵥ b₂ := by
      dsimp [U_hat₂, annihMat]
      rw [← Matrix.add_mulVec, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
    rw [hXv₁, hWv₁, hSv₁, Matrix.mulVec_add]
    calc (X₁ *ᵥ b₁ + X₂ *ᵥ b₂) + U_hat₂ *ᵥ v₂
        = X₁ *ᵥ b₁ + ((projMat Z * X₂) *ᵥ b₂ + U_hat₂ *ᵥ b₂) + U_hat₂ *ᵥ v₂ := by
            rw [← hX₂_split, add_assoc]
      _ = (X₁ *ᵥ b₁ + (projMat Z * X₂) *ᵥ b₂) + (U_hat₂ *ᵥ b₂ + U_hat₂ *ᵥ v₂) := by abel
  have hDD_sum : (Dᵀ * D).submatrix e e =
      R_sumᵀ * Matrix.fromBlocks (W_hatᵀ * W_hat) 0 0 (U_hat₂ᵀ * U_hat₂) * R_sum := by
    have h1 : (Dᵀ * D).submatrix e e = (D.submatrix id e)ᵀ * (D.submatrix id e) := by
      ext r c; simp [Matrix.mul_apply, Matrix.submatrix_apply]
    have h2 : (Gᵀ * G).submatrix e e = (G.submatrix id e)ᵀ * (G.submatrix id e) := by
      ext r c; simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [h1, hD_eq_GR, Matrix.transpose_mul]
    calc R_sumᵀ * (G.submatrix id e)ᵀ * (G.submatrix id e * R_sum)
        = R_sumᵀ * ((G.submatrix id e)ᵀ * G.submatrix id e) * R_sum := by simp only [Matrix.mul_assoc]
      _ = R_sumᵀ * Matrix.fromBlocks (W_hatᵀ * W_hat) 0 0 (U_hat₂ᵀ * U_hat₂) * R_sum := by
            rw [← h2, hGG_sum]
  have hDD_sum_pd : ((Dᵀ * D).submatrix e e).PosDef := by
    rw [hDD_sum]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (posDef_fromBlocks_diag hWW_pd hUU_pd).conjTranspose_mul_mul_same hR_inj
  have hDD_pd : (Dᵀ * D).PosDef := by
    have hp := posDef_reindex e hDD_sum_pd
    have heq : ((Dᵀ * D).submatrix e e).submatrix e.symm e.symm = Dᵀ * D := by
      ext r c; simp [Matrix.submatrix_apply]
    rwa [heq] at hp
  have hDD_det : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hDD_pd.isUnit
  have hDD_sum_inv : ((Dᵀ * D).submatrix e e)⁻¹ =
      R_sum_inv * Matrix.fromBlocks (W_hatᵀ * W_hat)⁻¹ 0 0 (U_hat₂ᵀ * U_hat₂)⁻¹ * R_sum_invᵀ := by
    have hRt_inv : (R_sumᵀ)⁻¹ = R_sum_invᵀ := by
      rw [← Matrix.transpose_nonsing_inv, hR_inv_eq]
    rw [hDD_sum, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hR_inv_eq, hRt_inv,
      fromBlocks_diag_inv hWW_det hUU_det, Matrix.mul_assoc]
  have hinv_sub_comm : ((Dᵀ * D)⁻¹).submatrix e e = ((Dᵀ * D).submatrix e e)⁻¹ :=
    submatrix_inv_equiv e hDD_det
  -- Evaluate θ_hat ∘ e
  have hθ_sum : θ_hat ∘ e =
      R_sum_inv *ᵥ (Matrix.fromBlocks (W_hatᵀ * W_hat)⁻¹ 0 0 (U_hat₂ᵀ * U_hat₂)⁻¹ *ᵥ
        Sum.elim (W_hatᵀ *ᵥ Y) (U_hat₂ᵀ *ᵥ Y)) := by
    have h1 : θ_hat ∘ e = (((Dᵀ * D)⁻¹).submatrix e e) *ᵥ ((Dᵀ *ᵥ Y) ∘ e) := by
      ext r
      simp only [θ_hat, Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← e.sum_comp]
    have hDtY : (Dᵀ *ᵥ Y) ∘ e = R_sumᵀ *ᵥ Sum.elim (W_hatᵀ *ᵥ Y) (U_hat₂ᵀ *ᵥ Y) := by
      have hGY : (Gᵀ *ᵥ Y) ∘ e = Sum.elim (W_hatᵀ *ᵥ Y) (U_hat₂ᵀ *ᵥ Y) :=
        transpose_stackCols_mulVec_finSum W_hat U_hat₂ Y
      rw [← hGY]
      ext r
      have hD_tr : ((D.submatrix id e)ᵀ *ᵥ Y) r = ((Dᵀ *ᵥ Y) ∘ e) r := by
        simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← hD_tr, hD_eq_GR, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      congr 2
    rw [h1, hinv_sub_comm, hDD_sum_inv, hDtY]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hcanc : R_sum_invᵀ * R_sumᵀ = 1 := by
      rw [← Matrix.transpose_mul, hRR_sum, Matrix.transpose_one]
    congr 2
    rw [hcanc, Matrix.mul_one]
  have h2sls_eq : (W_hatᵀ * W_hat)⁻¹ *ᵥ (W_hatᵀ *ᵥ Y) = twoSLSMat X Z Y := by
    have hPsym' : (projMat Z)ᵀ = projMat Z := hPsym
    rw [hWW_eq]
    dsimp only [W_hat, twoSLSMat]
    rw [Matrix.transpose_mul, hPsym']
    unfold projMat
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hθ_eval : θ_hat ∘ e =
      Sum.elim (twoSLSMat X Z Y)
        ((U_hat₂ᵀ * U_hat₂)⁻¹ *ᵥ (U_hat₂ᵀ *ᵥ Y) -
          fun j : Fin k₂ => twoSLSMat X Z Y (Fin.natAdd k₁ j)) := by
    have hinner : Matrix.fromBlocks (W_hatᵀ * W_hat)⁻¹ 0 0 (U_hat₂ᵀ * U_hat₂)⁻¹ *ᵥ
        Sum.elim (W_hatᵀ *ᵥ Y) (U_hat₂ᵀ *ᵥ Y) =
        Sum.elim (twoSLSMat X Z Y) ((U_hat₂ᵀ * U_hat₂)⁻¹ *ᵥ (U_hat₂ᵀ *ᵥ Y)) := by
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
        h2sls_eq]
    rw [hθ_sum, hinner]
    dsimp only [R_sum_inv]
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, Matrix.neg_mulVec, hS_mulVec]
    ext x; cases x with
    | inl _ => rfl
    | inr j => simp [sub_eq_add_neg, add_comm]
  -- Bottom-right block of (Dᵀ * D)⁻¹
  have hD_αα_block :
      ((Dᵀ * D)⁻¹).submatrix (Fin.natAdd (k₁ + k₂)) (Fin.natAdd (k₁ + k₂)) =
        ((Xᵀ * projMat Z * X)⁻¹).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁) +
          (U_hat₂ᵀ * U_hat₂)⁻¹ := by
    ext a b
    change ((Dᵀ * D)⁻¹).submatrix e e (Sum.inr a) (Sum.inr b) = _
    rw [hinv_sub_comm, hDD_sum_inv]
    dsimp [R_sum_inv]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.transpose_one, Matrix.transpose_neg, Matrix.add_apply, hWW_eq]
    congr 1
    simp [S_sel, Matrix.mul_apply, Matrix.transpose_apply]
  refine ⟨hDD_pd, ?_, ?_, hD_αα_block⟩
  · ext q
    exact congrFun hθ_eval (Sum.inl q)
  · ext j
    exact congrFun hθ_eval (Sum.inr j)

/-- ECON Result (12.28 algebraic equivalence of control function OLS and 2SLS).
In the sample control-function regression `Y = X β̂ + Û₂ α̂ + ν̂` (12.60) where
`X = [X₁, X₂]`, `Z = [X₁, Z₂]`, `Û₂ = (I_n - P_Z) X₂`, and `D = [X, Û₂]`, under `(Z' Z).PosDef`,
`(projMat Z * X).rank = k₁ + k₂`, and `(X₂' (I_n - P_Z) X₂).PosDef`:
1. The control-function OLS Gram matrix `D' D` is positive definite.
2. The OLS slope subvector `β̂` on `X` in (12.60) equals `twoSLSMat X Z Y` identically.
3. The OLS slope subvector `α̂` on `Û₂` satisfies
   `α̂ = (Û₂' Û₂)⁻¹ Û₂' Y - β̂_{2sls,2}`. -/
theorem result_12_28_algebraic_equivalence_control_function
    {n k₁ k₂ ℓ₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin k₂) ℝ)
    (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (Y : Fin n → ℝ)
    (hZZ : ((stackCols X₁ Z₂)ᵀ * stackCols X₁ Z₂).PosDef)
    (hrank_PZX : (projMat (stackCols X₁ Z₂) * stackCols X₁ X₂).rank = k₁ + k₂)
    (hX₂MZ : (X₂ᵀ * annihMat (stackCols X₁ Z₂) * X₂).PosDef) :
    let X := stackCols X₁ X₂
    let Z := stackCols X₁ Z₂
    let U_hat₂ := annihMat Z * X₂
    let D := stackCols X U_hat₂
    let θ_hat := (Dᵀ * D)⁻¹ *ᵥ (Dᵀ *ᵥ Y)
    (Dᵀ * D).PosDef ∧
      (fun j : Fin (k₁ + k₂) => θ_hat (Fin.castAdd k₂ j)) = twoSLSMat X Z Y ∧
      (fun j : Fin k₂ => θ_hat (Fin.natAdd (k₁ + k₂) j)) =
        (U_hat₂ᵀ * U_hat₂)⁻¹ *ᵥ (U_hat₂ᵀ *ᵥ Y) -
          (fun j : Fin k₂ => twoSLSMat X Z Y (Fin.natAdd k₁ j)) := by
  obtain ⟨h1, h2, h3, _⟩ :=
    control_function_gram_inv_and_ols X₁ X₂ Z₂ Y hZZ hrank_PZX hX₂MZ
  exact ⟨h1, h2, h3⟩

/-! ### Result 12.29 (Durbin-Wu-Hausman Endogeneity Statistic Equivalence) -/

private lemma schur_gram_inv_and_ols_sum
    {n k₁ k₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin k₁) ℝ) (A₂ : Matrix (Fin n) (Fin k₂) ℝ)
    (Y : Fin n → ℝ)
    (hX₁ : (X₁ᵀ * X₁).PosDef)
    (hC : (A₂ᵀ * annihMat X₁ * A₂).PosDef) :
    let S := stackCols X₁ A₂
    let M₁ := annihMat X₁
    let C := A₂ᵀ * M₁ * A₂
    let Q := (X₁ᵀ * X₁)⁻¹ * (X₁ᵀ * A₂)
    let e := (finSumFinEquiv : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂))
    let R_up : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
      Matrix.fromBlocks 1 (-Q) 0 1
    (Sᵀ * S).PosDef ∧
      ((Sᵀ * S)⁻¹).submatrix e e =
        R_up * Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ 0 0 C⁻¹ * R_upᵀ ∧
      (fun j : Fin k₂ => ((Sᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ Y)) (Fin.natAdd k₁ j)) =
        C⁻¹ *ᵥ ((A₂ᵀ * M₁) *ᵥ Y) ∧
      (fun i : Fin k₁ => ((Sᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ Y)) (Fin.castAdd k₂ i)) =
        (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (Y - A₂ *ᵥ (C⁻¹ *ᵥ ((A₂ᵀ * M₁) *ᵥ Y)))) := by
  intro S M₁ C Q e R_up
  obtain ⟨_, _, _, hM₁sym, hM₁idem, hM₁X₁, _⟩ := projMat_symm_idem hX₁
  have hX₁_det : IsUnit (X₁ᵀ * X₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hX₁.isUnit
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  set A₂_tilde := M₁ * A₂
  have hA₂t_gram : A₂_tildeᵀ * A₂_tilde = C := by
    dsimp [A₂_tilde, C]
    rw [Matrix.transpose_mul, hM₁sym]
    calc A₂ᵀ * M₁ * (M₁ * A₂) = A₂ᵀ * (M₁ * M₁) * A₂ := by simp only [Matrix.mul_assoc]
      _ = A₂ᵀ * M₁ * A₂ := by rw [hM₁idem]
  have hX₁_A₂t : X₁ᵀ * A₂_tilde = 0 := by
    dsimp [A₂_tilde]
    have h0 : (M₁ * X₁)ᵀ = 0 := by rw [hM₁X₁, Matrix.transpose_zero]
    rw [Matrix.transpose_mul, hM₁sym] at h0
    rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]
  have hA₂t_X₁ : A₂_tildeᵀ * X₁ = 0 := by
    ext a b
    simpa [Matrix.transpose_apply, Matrix.mul_apply, mul_comm] using
      congrFun (congrArg (fun M => M b) hX₁_A₂t) a
  let R_up_inv : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
    Matrix.fromBlocks 1 Q 0 1
  have hRR : R_up * R_up_inv = 1 := by
    dsimp [R_up, R_up_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hRinvR : R_up_inv * R_up = 1 := by
    dsimp [R_up, R_up_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  obtain ⟨_, _, hRupinv_inv⟩ := inv_mul_eq_of_mul_eq_one hRinvR hRR
  have hRupinv_inj : Function.Injective R_up_inv.mulVec := fun u v huv => by
    calc u = (R_up * R_up_inv) *ᵥ u := by rw [hRR, Matrix.one_mulVec]
      _ = R_up *ᵥ (R_up_inv *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = R_up *ᵥ (R_up_inv *ᵥ v) := by rw [huv]
      _ = (R_up * R_up_inv) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = v := by rw [hRR, Matrix.one_mulVec]
  set G := stackCols X₁ A₂_tilde
  have hS_eq_GR : S.submatrix id e = G.submatrix id e * R_up_inv := by
    apply Matrix.ext_of_mulVec_single
    intro c
    rw [← Matrix.mulVec_mulVec]
    set v := (Pi.single c (1 : ℝ) : Fin k₁ ⊕ Fin k₂ → ℝ)
    let v₁ : Fin k₁ → ℝ := v ∘ Sum.inl
    let v₂ : Fin k₂ → ℝ := v ∘ Sum.inr
    have hv : v = Sum.elim v₁ v₂ := by ext x; cases x <;> rfl
    have hRv : R_up_inv *ᵥ v = Sum.elim (v₁ + Q *ᵥ v₂) v₂ := by
      rw [hv]; dsimp [R_up_inv]; rw [Matrix.fromBlocks_mulVec]; simp
    have hsub_mv : ∀ M : Matrix (Fin n) (Fin (k₁ + k₂)) ℝ, ∀ w : Fin k₁ ⊕ Fin k₂ → ℝ,
        M.submatrix id e *ᵥ w = M *ᵥ (w ∘ e.symm) := by
      intro M w; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun x _ => by rw [e.symm_apply_apply]
    rw [hsub_mv S v, hRv, hsub_mv G, hv]
    dsimp [S, G]
    rw [stackCols_mulVec_sumElim X₁ A₂ v₁ v₂,
      stackCols_mulVec_sumElim X₁ A₂_tilde (v₁ + Q *ᵥ v₂) v₂, Matrix.mulVec_add]
    have hXQ : X₁ *ᵥ (Q *ᵥ v₂) + A₂_tilde *ᵥ v₂ = A₂ *ᵥ v₂ := by
      dsimp [Q, A₂_tilde, M₁, annihMat, projMat]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rw [add_assoc, hXQ]
  have hGG_sum : (Gᵀ * G).submatrix e e = Matrix.fromBlocks (X₁ᵀ * X₁) 0 0 C := by
    dsimp [G]; rw [gram_stackCols_submatrix, hX₁_A₂t, hA₂t_X₁, hA₂t_gram]
  have hSS_sum : (Sᵀ * S).submatrix e e =
      R_up_invᵀ * Matrix.fromBlocks (X₁ᵀ * X₁) 0 0 C * R_up_inv := by
    have h1 : (Sᵀ * S).submatrix e e = (S.submatrix id e)ᵀ * (S.submatrix id e) := by
      ext r c; simp [Matrix.mul_apply, Matrix.submatrix_apply]
    have h2 : (Gᵀ * G).submatrix e e = (G.submatrix id e)ᵀ * (G.submatrix id e) := by
      ext r c; simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [h1, hS_eq_GR, Matrix.transpose_mul]
    calc R_up_invᵀ * (G.submatrix id e)ᵀ * (G.submatrix id e * R_up_inv)
        = R_up_invᵀ * ((G.submatrix id e)ᵀ * G.submatrix id e) * R_up_inv := by
            simp only [Matrix.mul_assoc]
      _ = R_up_invᵀ * Matrix.fromBlocks (X₁ᵀ * X₁) 0 0 C * R_up_inv := by rw [← h2, hGG_sum]
  have hSS_sum_pd : ((Sᵀ * S).submatrix e e).PosDef := by
    rw [hSS_sum]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (posDef_fromBlocks_diag hX₁ hC).conjTranspose_mul_mul_same hRupinv_inj
  have hSS_pd : (Sᵀ * S).PosDef := by
    have hp := posDef_reindex e hSS_sum_pd
    have heq : ((Sᵀ * S).submatrix e e).submatrix e.symm e.symm = Sᵀ * S := by
      ext r c; simp [Matrix.submatrix_apply]
    rwa [heq] at hp
  have hSS_det : IsUnit (Sᵀ * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hSS_pd.isUnit
  have hSS_sum_inv : ((Sᵀ * S).submatrix e e)⁻¹ =
      R_up * Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ 0 0 C⁻¹ * R_upᵀ := by
    have hRt_inv : (R_up_invᵀ)⁻¹ = R_upᵀ := by
      rw [← Matrix.transpose_nonsing_inv, hRupinv_inv]
    rw [hSS_sum, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hRupinv_inv, hRt_inv,
      fromBlocks_diag_inv hX₁_det hC_det, Matrix.mul_assoc]
  have hinv_sub_comm : ((Sᵀ * S)⁻¹).submatrix e e = ((Sᵀ * S).submatrix e e)⁻¹ :=
    submatrix_inv_equiv e hSS_det
  have hb_sum : (((Sᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ Y)) ∘ e) =
      R_up *ᵥ (Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ 0 0 C⁻¹ *ᵥ
        Sum.elim (X₁ᵀ *ᵥ Y) ((A₂ᵀ * M₁) *ᵥ Y)) := by
    have h1 : (((Sᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ Y)) ∘ e) =
        (((Sᵀ * S)⁻¹).submatrix e e) *ᵥ ((Sᵀ *ᵥ Y) ∘ e) := by
      ext r
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← e.sum_comp]
    have hAt : A₂_tildeᵀ = A₂ᵀ * M₁ := by
      dsimp [A₂_tilde]; rw [Matrix.transpose_mul, hM₁sym]
    have hStY : (Sᵀ *ᵥ Y) ∘ e = R_up_invᵀ *ᵥ Sum.elim (X₁ᵀ *ᵥ Y) ((A₂ᵀ * M₁) *ᵥ Y) := by
      have hGY : (Gᵀ *ᵥ Y) ∘ e = Sum.elim (X₁ᵀ *ᵥ Y) ((A₂ᵀ * M₁) *ᵥ Y) := by
        rw [← hAt]; exact transpose_stackCols_mulVec_finSum X₁ A₂_tilde Y
      rw [← hGY]
      ext r
      have hS_tr : ((S.submatrix id e)ᵀ *ᵥ Y) r = ((Sᵀ *ᵥ Y) ∘ e) r := by
        simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← hS_tr, hS_eq_GR, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      congr 2
    rw [h1, hinv_sub_comm, hSS_sum_inv, hStY]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hcanc : R_upᵀ * R_up_invᵀ = 1 := by
      rw [← Matrix.transpose_mul, hRinvR, Matrix.transpose_one]
    congr 2
    rw [hcanc, Matrix.mul_one]
  have hb_eval : (((Sᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ Y)) ∘ e) =
      Sum.elim
        ((X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (Y - A₂ *ᵥ (C⁻¹ *ᵥ ((A₂ᵀ * M₁) *ᵥ Y)))))
        (C⁻¹ *ᵥ ((A₂ᵀ * M₁) *ᵥ Y)) := by
    have hinner : Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ 0 0 C⁻¹ *ᵥ
        Sum.elim (X₁ᵀ *ᵥ Y) ((A₂ᵀ * M₁) *ᵥ Y) =
        Sum.elim ((X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ Y)) (C⁻¹ *ᵥ ((A₂ᵀ * M₁) *ᵥ Y)) := by
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    rw [hb_sum, hinner]
    dsimp only [R_up]
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      zero_add, Matrix.neg_mulVec]
    ext x; cases x with
    | inl i =>
      dsimp [Q]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg, Pi.add_apply,
        Pi.neg_apply]
    | inr j => rfl
  refine ⟨hSS_pd, hinv_sub_comm.trans hSS_sum_inv, ?_, ?_⟩
  · ext j; exact congrFun hb_eval (Sum.inr j)
  · ext i; exact congrFun hb_eval (Sum.inl i)

/-- ECON Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic).
In the partitioned linear IV model with `X = [X₁, X₂]`, `Z = [X₁, Z₂]`, `P_Z = projMat Z`,
`P₁ = projMat X₁`, `M₁ = annihMat X₁`, `Û₂ = annihMat Z * X₂`, and `D = [X, Û₂]`, under
`(Z' Z).PosDef`, `(projMat Z * X).rank = k₁ + k₂`, and `(X₂' (I_n - P_Z) X₂).PosDef`:
1. `(X' X).PosDef`, `(X₂' (P_Z - P₁) X₂).PosDef`, `(X₂' M₁ X₂).PosDef`,
   `V_Δ2 = (X₂' (P_Z - P₁) X₂)⁻¹ - (X₂' M₁ X₂)⁻¹` is positive definite, and
   `D_αα = [(D' D)⁻¹]_{αα}` is positive definite.
2. First-block contrast linearity:
   `β̂_{ols,1} - β̃_{2sls,1} = (X₁' X₁)⁻¹ X₁' X₂ (β̃_{2sls,2} - β̂_{ols,2})`.
3. Full-contrast variance factorization:
   `(X' P_Z X)⁻¹ - (X' X)⁻¹ = L * V_Δ2 * Lᵀ` where `L = [-(X₁' X₁)⁻¹ X₁' X₂; I_{k₂}]`.
4. Exact algebraic equivalence of the Durbin-Wu-Hausman subvector statistic `T` (12.64), the
   full-contrast Moore-Penrose statistic `T_full`, and the control-function homoskedastic Wald
   statistic `W⁰` for every variance denominator `σ_hat_sq : ℝ`:
   `T = W⁰ ∧ T_full = T ∧ T_full = W⁰`. -/
theorem result_12_29_durbin_wu_hausman_endogeneity
    {n k₁ k₂ ℓ₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin k₂) ℝ)
    (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (Y : Fin n → ℝ)
    (σ_hat_sq : ℝ)
    (hZZ : ((stackCols X₁ Z₂)ᵀ * stackCols X₁ Z₂).PosDef)
    (hrank_PZX : (projMat (stackCols X₁ Z₂) * stackCols X₁ X₂).rank = k₁ + k₂)
    (hX₂MZ : (X₂ᵀ * annihMat (stackCols X₁ Z₂) * X₂).PosDef) :
    let X := stackCols X₁ X₂
    let Z := stackCols X₁ Z₂
    let P_Z := projMat Z
    let P₁ := projMat X₁
    let M₁ := annihMat X₁
    let U_hat₂ := annihMat Z * X₂
    let D := stackCols X U_hat₂
    let β_ols := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)
    let β_2sls := twoSLSMat X Z Y
    let β_ols₁ : Fin k₁ → ℝ := fun i => β_ols (Fin.castAdd k₂ i)
    let β_ols₂ : Fin k₂ → ℝ := fun j => β_ols (Fin.natAdd k₁ j)
    let β_2sls₁ : Fin k₁ → ℝ := fun i => β_2sls (Fin.castAdd k₂ i)
    let β_2sls₂ : Fin k₂ → ℝ := fun j => β_2sls (Fin.natAdd k₁ j)
    let V_Δ2 : Matrix (Fin k₂) (Fin k₂) ℝ :=
      (X₂ᵀ * (P_Z - P₁) * X₂)⁻¹ - (X₂ᵀ * M₁ * X₂)⁻¹
    let V_Δ_full : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ :=
      (Xᵀ * P_Z * X)⁻¹ - (Xᵀ * X)⁻¹
    let L : Matrix (Fin (k₁ + k₂)) (Fin k₂) ℝ :=
      (stackCols (-((X₁ᵀ * X₁)⁻¹ * (X₁ᵀ * X₂))ᵀ) (1 : Matrix (Fin k₂) (Fin k₂) ℝ))ᵀ
    let α_hat : Fin k₂ → ℝ :=
      fun j => (((Dᵀ * D)⁻¹ *ᵥ (Dᵀ *ᵥ Y)) (Fin.natAdd (k₁ + k₂) j))
    let D_αα : Matrix (Fin k₂) (Fin k₂) ℝ :=
      ((Dᵀ * D)⁻¹).submatrix (Fin.natAdd (k₁ + k₂)) (Fin.natAdd (k₁ + k₂))
    let T : ℝ := ((β_ols₂ - β_2sls₂) ⬝ᵥ (V_Δ2⁻¹ *ᵥ (β_ols₂ - β_2sls₂))) / σ_hat_sq
    let T_full : ℝ :=
      ((β_ols - β_2sls) ⬝ᵥ (AppA.moorePenroseInverse V_Δ_full *ᵥ (β_ols - β_2sls))) / σ_hat_sq
    let W0 : ℝ := (α_hat ⬝ᵥ (D_αα⁻¹ *ᵥ α_hat)) / σ_hat_sq
    ((Xᵀ * X).PosDef ∧
      (X₂ᵀ * (P_Z - P₁) * X₂).PosDef ∧
      (X₂ᵀ * M₁ * X₂).PosDef ∧
      V_Δ2.PosDef ∧
      D_αα.PosDef) ∧
    β_ols₁ - β_2sls₁ = (X₁ᵀ * X₁)⁻¹ *ᵥ ((X₁ᵀ * X₂) *ᵥ (β_2sls₂ - β_ols₂)) ∧
    V_Δ_full = L * V_Δ2 * Lᵀ ∧
    (T = W0 ∧ T_full = T ∧ T_full = W0) := by
  intro X Z P_Z P₁ M₁ U_hat₂ D β_ols β_2sls β_ols₁ β_ols₂ β_2sls₁ β_2sls₂
    V_Δ2 V_Δ_full L α_hat D_αα T T_full W0
  obtain ⟨hP_Z_sym, hP_Z_idem, _, hM_Z_sym, hM_Z_idem, _, _⟩ := projMat_symm_idem hZZ
  obtain ⟨hX₁_pd, hZ₂t_pd, _, hPZ_decomp, _⟩ := instrument_proj_decomp X₁ Z₂ hZZ
  obtain ⟨hP₁_sym, hP₁_idem, hP₁X₁, hM₁_sym, hM₁_idem, hM₁X₁, _⟩ := projMat_symm_idem hX₁_pd
  obtain ⟨hP₂_sym, hP₂_idem, _, _, _, _, _⟩ := projMat_symm_idem hZ₂t_pd
  have hP₂_eq : P_Z - P₁ = projMat (M₁ * Z₂) := by
    dsimp [P_Z, P₁, M₁]; rw [hPZ_decomp, add_sub_cancel_left]
  have hPZX₁ : P_Z * X₁ = X₁ := by
    dsimp [P_Z]
    rw [hPZ_decomp, Matrix.add_mul, hP₁X₁]
    have h0 : projMat (annihMat X₁ * Z₂) * X₁ = 0 := by
      unfold projMat
      calc annihMat X₁ * Z₂ * ((annihMat X₁ * Z₂)ᵀ * (annihMat X₁ * Z₂))⁻¹ * (annihMat X₁ * Z₂)ᵀ * X₁
          = annihMat X₁ * Z₂ * ((annihMat X₁ * Z₂)ᵀ * (annihMat X₁ * Z₂))⁻¹ *
              (Z₂ᵀ * (annihMat X₁ * X₁)) := by
                rw [Matrix.transpose_mul, hM₁_sym]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hM₁X₁, Matrix.mul_zero, Matrix.mul_zero]
    rw [h0, add_zero]
  have hX₁_PZX₂ : X₁ᵀ * (P_Z * X₂) = X₁ᵀ * X₂ := by
    calc X₁ᵀ * (P_Z * X₂) = (P_Z * X₁)ᵀ * X₂ := by
          rw [Matrix.transpose_mul, hP_Z_sym, Matrix.mul_assoc]
      _ = X₁ᵀ * X₂ := by rw [hPZX₁]
  have hW_split : P_Z * X = stackCols X₁ (P_Z * X₂) := by
    dsimp [X]; rw [mul_stackCols, hPZX₁]
  have hPM₁ : P_Z * M₁ = P_Z - P₁ := by
    have hP₁M₁ : P₁ * M₁ = 0 := by
      dsimp [M₁, annihMat]; rw [Matrix.mul_sub, Matrix.mul_one, hP₁_idem, sub_self]
    have hP₂_sym' : (projMat (M₁ * Z₂))ᵀ = projMat (M₁ * Z₂) := hP₂_sym
    have hM₁_sym' : M₁ᵀ = M₁ := hM₁_sym
    have hM₁_idem' : M₁ * M₁ = M₁ := hM₁_idem
    have hP₂M₁ : projMat (M₁ * Z₂) * M₁ = projMat (M₁ * Z₂) := by
      calc projMat (M₁ * Z₂) * M₁
          = (M₁ * projMat (M₁ * Z₂))ᵀ := by rw [Matrix.transpose_mul, hP₂_sym', hM₁_sym']
        _ = (projMat (M₁ * Z₂))ᵀ := by
              congr 1; unfold projMat
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc M₁ M₁ Z₂, hM₁_idem']
        _ = projMat (M₁ * Z₂) := hP₂_sym'
    have hPZ_eq' : P_Z = P₁ + projMat (M₁ * Z₂) := hPZ_decomp
    rw [hPZ_eq', Matrix.add_mul, hP₁M₁, zero_add, hP₂M₁]
    abel
  have hPM₁P : P_Z * M₁ * P_Z = P_Z - P₁ := by
    rw [hPM₁, hP₂_eq]
    have hM₁_sym' : M₁ᵀ = M₁ := hM₁_sym
    have hM₁X₁' : M₁ * X₁ = 0 := hM₁X₁
    have hP₂P₁ : projMat (M₁ * Z₂) * P₁ = 0 := by
      unfold P₁ projMat
      calc M₁ * Z₂ * ((M₁ * Z₂)ᵀ * (M₁ * Z₂))⁻¹ * (M₁ * Z₂)ᵀ * (X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ)
          = M₁ * Z₂ * ((M₁ * Z₂)ᵀ * (M₁ * Z₂))⁻¹ * (Z₂ᵀ * (M₁ * X₁)) * ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ) := by
              rw [Matrix.transpose_mul, hM₁_sym']; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hM₁X₁', Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hPZ_eq' : P_Z = P₁ + projMat (M₁ * Z₂) := hPZ_decomp
    rw [hPZ_eq', Matrix.mul_add, hP₂P₁, zero_add, hP₂_idem]
  set A_p := X₂ᵀ * (P_Z - P₁) * X₂
  set B_u := X₂ᵀ * annihMat Z * X₂
  have hAp_gram : (P_Z * X₂)ᵀ * M₁ * (P_Z * X₂) = A_p := by
    dsimp [A_p]
    rw [Matrix.transpose_mul, hP_Z_sym]
    calc X₂ᵀ * P_Z * M₁ * (P_Z * X₂) = X₂ᵀ * (P_Z * M₁ * P_Z) * X₂ := by simp only [Matrix.mul_assoc]
      _ = X₂ᵀ * (P_Z - P₁) * X₂ := by rw [hPM₁P]
  have hAp_pd : A_p.PosDef := by
    rw [← hAp_gram]
    have hW_pd : ((P_Z * X)ᵀ * (P_Z * X)).PosDef := posDef_gram_of_rank_eq hrank_PZX
    rw [hW_split] at hW_pd
    have hinj_S : Function.Injective (stackCols X₁ (P_Z * X₂)).mulVec :=
      (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp (by rwa [← hW_split])
    have hinj_M₁ : Function.Injective (M₁ * (P_Z * X₂)).mulVec := by
      intro u v huv
      have hsub : (M₁ * (P_Z * X₂)) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      set g₁ : Fin k₁ → ℝ := -((X₁ᵀ * X₁)⁻¹ *ᵥ ((X₁ᵀ * (P_Z * X₂)) *ᵥ (u - v)))
      have hrel : X₁ *ᵥ g₁ + (P_Z * X₂) *ᵥ (u - v) = 0 := by
        have h1 : X₁ *ᵥ g₁ = -(P₁ *ᵥ ((P_Z * X₂) *ᵥ (u - v))) := by
          dsimp [g₁, P₁, projMat]
          rw [Matrix.mulVec_neg]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have h2 : (M₁ * (P_Z * X₂)) *ᵥ (u - v) =
            (P_Z * X₂) *ᵥ (u - v) - P₁ *ᵥ ((P_Z * X₂) *ᵥ (u - v)) := by
          dsimp [M₁, annihMat]; rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
        rw [h1, neg_add_eq_sub, ← h2, hsub]
      let w : Fin (k₁ + k₂) → ℝ := Sum.elim g₁ (u - v) ∘ finSumFinEquiv.symm
      have hSw : stackCols X₁ (P_Z * X₂) *ᵥ w = 0 := by
        dsimp [w]; rw [stackCols_mulVec_sumElim, hrel]
      have hw0 : w = 0 := hinj_S (hSw.trans (Matrix.mulVec_zero _).symm)
      ext j
      have hj := congrFun hw0 (finSumFinEquiv (Sum.inr j))
      have hj' : u j - v j = 0 := by simpa [w] using hj
      exact sub_eq_zero.mp hj'
    have hgram_eq : (M₁ * (P_Z * X₂))ᵀ * (M₁ * (P_Z * X₂)) = (P_Z * X₂)ᵀ * M₁ * (P_Z * X₂) := by
      rw [Matrix.transpose_mul, hM₁_sym]
      calc (P_Z * X₂)ᵀ * M₁ * (M₁ * (P_Z * X₂))
          = (P_Z * X₂)ᵀ * (M₁ * M₁) * (P_Z * X₂) := by simp only [Matrix.mul_assoc]
        _ = (P_Z * X₂)ᵀ * M₁ * (P_Z * X₂) := by rw [hM₁_idem]
    rw [← hgram_eq]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj_M₁
  have hApBu_eq : A_p + B_u = X₂ᵀ * M₁ * X₂ := by
    dsimp [A_p, B_u, annihMat, M₁]
    rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2; abel
  have hXM₁X_pd : (X₂ᵀ * M₁ * X₂).PosDef := by
    rw [← hApBu_eq]; exact hAp_pd.add hX₂MZ
  let e_k := (finSumFinEquiv : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂))
  obtain ⟨hXX_pd, hXX_inv_sum, hβ_ols₂_eq, hβ_ols₁_eq⟩ :=
    schur_gram_inv_and_ols_sum X₁ X₂ Y hX₁_pd hXM₁X_pd
  obtain ⟨_, hWW_inv_sum, hβ_w₂_eq, hβ_w₁_eq⟩ :=
    schur_gram_inv_and_ols_sum X₁ (P_Z * X₂) Y hX₁_pd (by rwa [hAp_gram])
  have hWW_XPX : (P_Z * X)ᵀ * (P_Z * X) = Xᵀ * P_Z * X := by
    rw [Matrix.transpose_mul, hP_Z_sym]
    calc Xᵀ * P_Z * (P_Z * X) = Xᵀ * (P_Z * P_Z) * X := by simp only [Matrix.mul_assoc]
      _ = Xᵀ * P_Z * X := by rw [hP_Z_idem]
  have h2sls_from_W : ((P_Z * X)ᵀ * (P_Z * X))⁻¹ *ᵥ ((P_Z * X)ᵀ *ᵥ Y) = β_2sls := by
    have hP_Z_sym' : P_Zᵀ = P_Z := hP_Z_sym
    rw [hWW_XPX]
    dsimp only [β_2sls, twoSLSMat]
    rw [Matrix.transpose_mul, hP_Z_sym']
    unfold P_Z projMat
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hPZX₂_M₁ : (P_Z * X₂)ᵀ * M₁ = X₂ᵀ * (P_Z - P₁) := by
    rw [Matrix.transpose_mul, hP_Z_sym, Matrix.mul_assoc, hPM₁]
  have hβ_2sls₂_eq : β_2sls₂ = A_p⁻¹ *ᵥ ((X₂ᵀ * (P_Z - P₁)) *ᵥ Y) := by
    dsimp only [β_2sls₂]
    rw [← h2sls_from_W, hW_split, hβ_w₂_eq, hAp_gram, hPZX₂_M₁]
  have hβ_2sls₁_eq : β_2sls₁ = (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (Y - X₂ *ᵥ β_2sls₂)) := by
    dsimp only [β_2sls₁]
    have h1 : (fun i : Fin k₁ => (((P_Z * X)ᵀ * (P_Z * X))⁻¹ *ᵥ ((P_Z * X)ᵀ *ᵥ Y)) (Fin.castAdd k₂ i)) =
        (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (Y - (P_Z * X₂) *ᵥ β_2sls₂)) := by
      rw [hW_split, hβ_w₁_eq]
      congr 3
      rw [hAp_gram, hPZX₂_M₁, ← hβ_2sls₂_eq]
    rw [h2sls_from_W] at h1
    rw [h1]
    congr 1
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX₁_PZX₂]
  have hβ₁_diff : β_ols₁ - β_2sls₁ = (X₁ᵀ * X₁)⁻¹ *ᵥ ((X₁ᵀ * X₂) *ᵥ (β_2sls₂ - β_ols₂)) := by
    have ho₂ : β_ols₂ = (X₂ᵀ * M₁ * X₂)⁻¹ *ᵥ ((X₂ᵀ * M₁) *ᵥ Y) := hβ_ols₂_eq
    have ho₁ : β_ols₁ = (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (Y - X₂ *ᵥ β_ols₂)) := by
      rw [ho₂]; exact hβ_ols₁_eq
    have hsubY : (Y - X₂ *ᵥ β_ols₂) - (Y - X₂ *ᵥ β_2sls₂) = X₂ *ᵥ (β_2sls₂ - β_ols₂) := by
      rw [Matrix.mulVec_sub]; abel
    rw [ho₁, hβ_2sls₁_eq, ← Matrix.mulVec_sub (X₁ᵀ * X₁)⁻¹, ← Matrix.mulVec_sub X₁ᵀ,
      hsubY, Matrix.mulVec_mulVec (β_2sls₂ - β_ols₂) X₁ᵀ X₂]
  -- Full-contrast variance factorization V_Δ_full = L * V_Δ2 * Lᵀ via Sum-indexed blocks!
  set Q_mat := (X₁ᵀ * X₁)⁻¹ * (X₁ᵀ * X₂)
  have hL_sum : L.submatrix e_k id = Matrix.of fun r j =>
      match r with
      | Sum.inl i => -Q_mat i j
      | Sum.inr m => if m = j then (1 : ℝ) else 0 := by
    ext r j
    cases r with
    | inl i =>
      change (stackCols (-Q_matᵀ) (1 : Matrix (Fin k₂) (Fin k₂) ℝ))ᵀ (Fin.castAdd k₂ i) j = -Q_mat i j
      simp [Matrix.transpose_apply, stackCols_castAdd]
    | inr m =>
      change (stackCols (-Q_matᵀ) (1 : Matrix (Fin k₂) (Fin k₂) ℝ))ᵀ (Fin.natAdd k₁ m) j =
        if m = j then 1 else 0
      simp only [Matrix.transpose_apply, stackCols_natAdd, Matrix.one_apply]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
  have hV_full_eq : V_Δ_full = L * V_Δ2 * Lᵀ := by
    ext q₁ q₂
    obtain ⟨r, rfl⟩ := e_k.surjective q₁
    obtain ⟨c, rfl⟩ := e_k.surjective q₂
    change V_Δ_full.submatrix e_k e_k r c = (L * V_Δ2 * Lᵀ).submatrix e_k e_k r c
    have hXPX_inv : (Xᵀ * P_Z * X)⁻¹ = ((stackCols X₁ (P_Z * X₂))ᵀ * stackCols X₁ (P_Z * X₂))⁻¹ := by
      rw [← hWW_XPX, hW_split]
    have hlhs : V_Δ_full.submatrix e_k e_k =
        ((Xᵀ * P_Z * X)⁻¹).submatrix e_k e_k - ((Xᵀ * X)⁻¹).submatrix e_k e_k := rfl
    set R_u : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ := Matrix.fromBlocks 1 (-Q_mat) 0 1
    have hfb_sub :
        Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ (0 : Matrix (Fin k₁) (Fin k₂) ℝ)
          (0 : Matrix (Fin k₂) (Fin k₁) ℝ) A_p⁻¹ -
        Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ 0 0 (X₂ᵀ * M₁ * X₂)⁻¹ =
        Matrix.fromBlocks 0 0 0 V_Δ2 := by
      ext s₁ s₂; cases s₁ <;> cases s₂ <;> simp [V_Δ2, A_p]
    have hlhs_eq : V_Δ_full.submatrix e_k e_k =
        Matrix.fromBlocks (Q_mat * V_Δ2 * Q_matᵀ) (-Q_mat * V_Δ2) (-V_Δ2 * Q_matᵀ) V_Δ2 := by
      rw [hlhs, hXPX_inv, hWW_inv_sum, hAp_gram, hX₁_PZX₂]
      dsimp only [X]
      rw [hXX_inv_sum]
      change R_u * Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ 0 0 A_p⁻¹ * R_uᵀ -
          R_u * Matrix.fromBlocks (X₁ᵀ * X₁)⁻¹ 0 0 (X₂ᵀ * M₁ * X₂)⁻¹ * R_uᵀ = _
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hfb_sub]
      dsimp [R_u]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    rw [hlhs_eq]
    have hrhs_rc : (L * V_Δ2 * Lᵀ).submatrix e_k e_k r c =
        ((L.submatrix e_k id) * V_Δ2 * (L.submatrix e_k id)ᵀ) r c := by
      simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [hrhs_rc, hL_sum]
    cases r with
    | inl i₁ =>
      cases c with
      | inl i₂ =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      | inr m₂ =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.neg_apply, Matrix.of_apply]
        have hrhs_m₂ : (∑ b : Fin k₂, (∑ a : Fin k₂, -Q_mat i₁ a * V_Δ2 a b) *
            (if m₂ = b then (1 : ℝ) else 0)) = ∑ a : Fin k₂, -Q_mat i₁ a * V_Δ2 a m₂ := by
          simp [mul_ite]
        rw [hrhs_m₂]
    | inr m₁ =>
      cases c with
      | inl i₂ =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.neg_apply, Matrix.of_apply]
        have hrhs_m₁ : (∑ b : Fin k₂, (∑ a : Fin k₂, (if m₁ = a then (1 : ℝ) else 0) * V_Δ2 a b) *
            (-Q_mat i₂ b)) = ∑ b : Fin k₂, V_Δ2 m₁ b * (-Q_mat i₂ b) := by
          simp
        rw [hrhs_m₁]
        exact Finset.sum_congr rfl fun b _ => by ring
      | inr m₂ =>
        simp [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply, eq_comm]
  -- Bottom-right block of (Xᵀ * P_Z * X)⁻¹ equals A_p⁻¹
  have hXPX_22 : ((Xᵀ * P_Z * X)⁻¹).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁) = A_p⁻¹ := by
    have hXPX_inv : (Xᵀ * P_Z * X)⁻¹ = ((stackCols X₁ (P_Z * X₂))ᵀ * stackCols X₁ (P_Z * X₂))⁻¹ := by
      rw [← hWW_XPX, hW_split]
    ext a b
    change ((Xᵀ * P_Z * X)⁻¹).submatrix e_k e_k (Sum.inr a) (Sum.inr b) = A_p⁻¹ a b
    rw [hXPX_inv, hWW_inv_sum, hAp_gram]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  -- Control function block D_αα = A_p⁻¹ + B_u⁻¹ from control_function_gram_inv_and_ols
  obtain ⟨_, _, hα_hat_eq, hD_αα_raw⟩ :=
    control_function_gram_inv_and_ols X₁ X₂ Z₂ Y hZZ hrank_PZX hX₂MZ
  have hU_Bu : U_hat₂ᵀ * U_hat₂ = B_u := by
    dsimp [U_hat₂, B_u]
    rw [Matrix.transpose_mul, hM_Z_sym]
    calc X₂ᵀ * annihMat Z * (annihMat Z * X₂)
        = X₂ᵀ * (annihMat Z * annihMat Z) * X₂ := by simp only [Matrix.mul_assoc]
      _ = X₂ᵀ * annihMat Z * X₂ := by rw [hM_Z_idem]
  have hD_αα_eq : D_αα = A_p⁻¹ + B_u⁻¹ := by
    dsimp only [D_αα]
    rw [hD_αα_raw, hXPX_22, hU_Bu]
  have hD_αα_pd : D_αα.PosDef := by
    rw [hD_αα_eq]; exact hAp_pd.inv.add hX₂MZ.inv
  -- Prove K * D_αα * Kᵀ = V_Δ2 and β_ols₂ - β_2sls₂ = K *ᵥ α_hat
  have hAp_det : IsUnit A_p.det := (Matrix.isUnit_iff_isUnit_det _).mp hAp_pd.isUnit
  have hBu_det : IsUnit B_u.det := (Matrix.isUnit_iff_isUnit_det _).mp hX₂MZ.isUnit
  have hM_det : IsUnit (A_p + B_u).det := by
    rw [hApBu_eq]; exact (Matrix.isUnit_iff_isUnit_det _).mp hXM₁X_pd.isUnit
  set K : Matrix (Fin k₂) (Fin k₂) ℝ := (A_p + B_u)⁻¹ * B_u
  have hK_det : IsUnit K.det := by
    dsimp [K]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact hM_det.ringInverse.mul hBu_det
  have hK_unit : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).mpr hK_det
  have hKt_det : IsUnit Kᵀ.det := by rw [Matrix.det_transpose]; exact hK_det
  have hKt_inj : Function.Injective Kᵀ.mulVec := by
    rw [← Ch07.matrix_rank_eq_iff_injective_mulVec, Matrix.rank_transpose]
    simpa using Matrix.rank_of_isUnit K hK_unit
  have hMinv_symm : (((A_p + B_u)⁻¹)ᵀ) = (A_p + B_u)⁻¹ := by
    rw [hApBu_eq, ← conjTranspose_eq_transpose_of_trivial]; exact hXM₁X_pd.inv.isHermitian
  have hApinv_symm : ((A_p⁻¹)ᵀ) = A_p⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hAp_pd.inv.isHermitian
  have hBu_symm : B_uᵀ = B_u := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hX₂MZ.isHermitian
  have hVΔ2_fac : V_Δ2 = A_p⁻¹ * B_u * (A_p + B_u)⁻¹ := by
    dsimp [V_Δ2]; rw [← hApBu_eq]
    have hmul : A_p * (A_p⁻¹ - (A_p + B_u)⁻¹) * (A_p + B_u) = B_u := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hAp_det, Matrix.one_mul,
        Matrix.mul_assoc A_p (A_p + B_u)⁻¹ (A_p + B_u),
        Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_one]
      abel
    calc A_p⁻¹ - (A_p + B_u)⁻¹
        = (A_p⁻¹ * A_p) * (A_p⁻¹ - (A_p + B_u)⁻¹) * ((A_p + B_u) * (A_p + B_u)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hAp_det, Matrix.mul_nonsing_inv _ hM_det,
              Matrix.one_mul, Matrix.mul_one]
      _ = A_p⁻¹ * (A_p * (A_p⁻¹ - (A_p + B_u)⁻¹) * (A_p + B_u)) * (A_p + B_u)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = A_p⁻¹ * B_u * (A_p + B_u)⁻¹ := by rw [hmul]
  have hDαα_fac : D_αα = B_u⁻¹ * (A_p + B_u) * A_p⁻¹ := by
    rw [hD_αα_eq]
    have hmul : B_u * (A_p⁻¹ + B_u⁻¹) * A_p = A_p + B_u := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc B_u A_p⁻¹ A_p,
        Matrix.nonsing_inv_mul _ hAp_det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hBu_det,
        Matrix.one_mul]
      abel
    calc A_p⁻¹ + B_u⁻¹
        = (B_u⁻¹ * B_u) * (A_p⁻¹ + B_u⁻¹) * (A_p * A_p⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hBu_det, Matrix.mul_nonsing_inv _ hAp_det,
              Matrix.one_mul, Matrix.mul_one]
      _ = B_u⁻¹ * (B_u * (A_p⁻¹ + B_u⁻¹) * A_p) * A_p⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B_u⁻¹ * (A_p + B_u) * A_p⁻¹ := by rw [hmul]
  have hKD_eq : K * D_αα * Kᵀ = V_Δ2 := by
    rw [hDαα_fac, hVΔ2_fac]
    dsimp [K]
    rw [Matrix.transpose_mul, hBu_symm, hMinv_symm]
    have hV_symm : V_Δ2ᵀ = V_Δ2 := by
      dsimp [V_Δ2]
      rw [Matrix.transpose_sub, hApinv_symm]
      have hs : (((X₂ᵀ * M₁ * X₂)⁻¹)ᵀ) = (X₂ᵀ * M₁ * X₂)⁻¹ := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hXM₁X_pd.inv.isHermitian
      rw [hs]
    have hV_tr : (A_p⁻¹ * B_u * (A_p + B_u)⁻¹)ᵀ = A_p⁻¹ * B_u * (A_p + B_u)⁻¹ := by
      rwa [← hVΔ2_fac]
    calc (A_p + B_u)⁻¹ * B_u * (B_u⁻¹ * (A_p + B_u) * A_p⁻¹) * (B_u * (A_p + B_u)⁻¹)
        = (A_p + B_u)⁻¹ * (B_u * B_u⁻¹) * (A_p + B_u) * A_p⁻¹ * B_u * (A_p + B_u)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = ((A_p + B_u)⁻¹ * (A_p + B_u)) * A_p⁻¹ * B_u * (A_p + B_u)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hBu_det, Matrix.mul_one, Matrix.mul_assoc]
      _ = A_p⁻¹ * B_u * (A_p + B_u)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mul]
  have hVΔ2_pd : V_Δ2.PosDef := by
    rw [← hKD_eq]
    have hp := hD_αα_pd.conjTranspose_mul_mul_same hKt_inj
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hp
  have hdiff₂_eq : β_ols₂ - β_2sls₂ = K *ᵥ α_hat := by
    have hM₁_split : X₂ᵀ * M₁ = X₂ᵀ * (P_Z - P₁) + X₂ᵀ * annihMat Z := by
      dsimp [M₁, P_Z, P₁, annihMat]; rw [← Matrix.mul_add]; congr 1; abel
    have hols₂_val : β_ols₂ = (A_p + B_u)⁻¹ *ᵥ ((X₂ᵀ * M₁) *ᵥ Y) := by
      dsimp only [β_ols₂, β_ols]; rw [hβ_ols₂_eq, ← hApBu_eq]
    have hAp_2sls : A_p *ᵥ β_2sls₂ = (X₂ᵀ * (P_Z - P₁)) *ᵥ Y := by
      rw [hβ_2sls₂_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAp_det, Matrix.one_mulVec]
    have hUtY : U_hat₂ᵀ *ᵥ Y = (X₂ᵀ * annihMat Z) *ᵥ Y := by
      dsimp [U_hat₂]; rw [Matrix.transpose_mul, hM_Z_sym]
    set γ_hat := B_u⁻¹ *ᵥ ((X₂ᵀ * annihMat Z) *ᵥ Y)
    have hBu_γ : B_u *ᵥ γ_hat = (X₂ᵀ * annihMat Z) *ᵥ Y := by
      dsimp [γ_hat]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu_det, Matrix.one_mulVec]
    have hα_val : α_hat = γ_hat - β_2sls₂ := by
      dsimp only [α_hat]; rw [hα_hat_eq, hU_Bu, hUtY]
    have hols_sum : β_ols₂ = (A_p + B_u)⁻¹ *ᵥ (A_p *ᵥ β_2sls₂ + B_u *ᵥ γ_hat) := by
      rw [hols₂_val, hM₁_split, Matrix.add_mulVec, hAp_2sls, hBu_γ]
    have h2sls_id : β_2sls₂ = (A_p + B_u)⁻¹ *ᵥ ((A_p + B_u) *ᵥ β_2sls₂) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
    calc β_ols₂ - β_2sls₂
        = (A_p + B_u)⁻¹ *ᵥ (A_p *ᵥ β_2sls₂ + B_u *ᵥ γ_hat) -
            (A_p + B_u)⁻¹ *ᵥ ((A_p + B_u) *ᵥ β_2sls₂) := by
              rw [hols_sum]; exact congrArg _ h2sls_id
      _ = (A_p + B_u)⁻¹ *ᵥ ((A_p *ᵥ β_2sls₂ + B_u *ᵥ γ_hat) - (A_p + B_u) *ᵥ β_2sls₂) :=
            (Matrix.mulVec_sub _ _ _).symm
      _ = (A_p + B_u)⁻¹ *ᵥ (B_u *ᵥ (γ_hat - β_2sls₂)) := by
            congr 1; rw [Matrix.add_mulVec, Matrix.mulVec_sub]; abel
      _ = K *ᵥ (γ_hat - β_2sls₂) := Matrix.mulVec_mulVec _ _ _
      _ = K *ᵥ α_hat := by rw [hα_val]
  have hT_num_eq : (β_ols₂ - β_2sls₂) ⬝ᵥ (V_Δ2⁻¹ *ᵥ (β_ols₂ - β_2sls₂)) =
      α_hat ⬝ᵥ (D_αα⁻¹ *ᵥ α_hat) := by
    have hVinv : V_Δ2⁻¹ = (Kᵀ)⁻¹ * D_αα⁻¹ * K⁻¹ := by
      rw [← hKD_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [hdiff₂_eq, hVinv]
    have h1 : ((Kᵀ)⁻¹ * D_αα⁻¹ * K⁻¹) *ᵥ (K *ᵥ α_hat) = (Kᵀ)⁻¹ *ᵥ (D_αα⁻¹ *ᵥ α_hat) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ hK_det, Matrix.mul_one]
    rw [h1, dotProduct_mulVec_adj, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mulVec]
  have hT_eq_W0 : T = W0 := by dsimp [T, W0]; rw [hT_num_eq]
  -- Full-contrast Moore-Penrose identity T_full = T
  have hL_mulVec : ∀ w : Fin k₂ → ℝ, (L *ᵥ w) ∘ e_k = Sum.elim (-Q_mat *ᵥ w) w := by
    intro w
    have h1 : (L *ᵥ w) ∘ e_k = (L.submatrix e_k id) *ᵥ w := by
      ext r; simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [h1, hL_sum]
    ext r; cases r <;> simp [Matrix.mulVec, dotProduct]
  have hLL_pd : (Lᵀ * L).PosDef := by
    have hinj_L : Function.Injective L.mulVec := by
      intro u v huv
      have hsum := congrArg (· ∘ e_k) huv
      rw [hL_mulVec u, hL_mulVec v] at hsum
      ext j
      exact congrFun hsum (Sum.inr j)
    have h1 : (1 : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj_L
  have hLL_det : IsUnit (Lᵀ * L).det := (Matrix.isUnit_iff_isUnit_det _).mp hLL_pd.isUnit
  have hLLinv_symm : (((Lᵀ * L)⁻¹)ᵀ) = (Lᵀ * L)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hLL_pd.inv.isHermitian
  have hVΔ2_det : IsUnit V_Δ2.det := (Matrix.isUnit_iff_isUnit_det _).mp hVΔ2_pd.isUnit
  set G_mp : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ :=
    L * (Lᵀ * L)⁻¹ * V_Δ2⁻¹ * (Lᵀ * L)⁻¹ * Lᵀ
  have hMP : AppA.IsMoorePenroseInverse V_Δ_full G_mp := by
    rw [hV_full_eq]
    have hAG : (L * V_Δ2 * Lᵀ) * G_mp = L * (Lᵀ * L)⁻¹ * Lᵀ := by
      dsimp [G_mp]
      calc (L * V_Δ2 * Lᵀ) * (L * (Lᵀ * L)⁻¹ * V_Δ2⁻¹ * (Lᵀ * L)⁻¹ * Lᵀ)
          = L * V_Δ2 * ((Lᵀ * L) * (Lᵀ * L)⁻¹) * V_Δ2⁻¹ * (Lᵀ * L)⁻¹ * Lᵀ := by
              simp only [Matrix.mul_assoc]
        _ = L * (V_Δ2 * V_Δ2⁻¹) * (Lᵀ * L)⁻¹ * Lᵀ := by
              rw [Matrix.mul_nonsing_inv _ hLL_det, Matrix.mul_one, Matrix.mul_assoc L V_Δ2 V_Δ2⁻¹]
        _ = L * (Lᵀ * L)⁻¹ * Lᵀ := by rw [Matrix.mul_nonsing_inv _ hVΔ2_det, Matrix.mul_one]
    have hGA : G_mp * (L * V_Δ2 * Lᵀ) = L * (Lᵀ * L)⁻¹ * Lᵀ := by
      dsimp [G_mp]
      calc (L * (Lᵀ * L)⁻¹ * V_Δ2⁻¹ * (Lᵀ * L)⁻¹ * Lᵀ) * (L * V_Δ2 * Lᵀ)
          = L * (Lᵀ * L)⁻¹ * V_Δ2⁻¹ * ((Lᵀ * L)⁻¹ * (Lᵀ * L)) * V_Δ2 * Lᵀ := by
              simp only [Matrix.mul_assoc]
        _ = L * (Lᵀ * L)⁻¹ * (V_Δ2⁻¹ * V_Δ2) * Lᵀ := by
              rw [Matrix.nonsing_inv_mul _ hLL_det, Matrix.mul_one, Matrix.mul_assoc _ V_Δ2⁻¹ V_Δ2]
        _ = L * (Lᵀ * L)⁻¹ * Lᵀ := by rw [Matrix.nonsing_inv_mul _ hVΔ2_det, Matrix.mul_one]
    have hPL_symm : (L * (Lᵀ * L)⁻¹ * Lᵀ)ᵀ = L * (Lᵀ * L)⁻¹ * Lᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hLLinv_symm, Matrix.mul_assoc]
    refine ⟨?_, ?_, hAG ▸ hPL_symm, hGA ▸ hPL_symm⟩
    · calc (L * V_Δ2 * Lᵀ) * G_mp * (L * V_Δ2 * Lᵀ)
          = (L * (Lᵀ * L)⁻¹ * Lᵀ) * (L * V_Δ2 * Lᵀ) := by rw [hAG]
        _ = L * ((Lᵀ * L)⁻¹ * (Lᵀ * L)) * V_Δ2 * Lᵀ := by simp only [Matrix.mul_assoc]
        _ = L * V_Δ2 * Lᵀ := by rw [Matrix.nonsing_inv_mul _ hLL_det, Matrix.mul_one]
    · calc G_mp * (L * V_Δ2 * Lᵀ) * G_mp
          = (L * (Lᵀ * L)⁻¹ * Lᵀ) * (L * (Lᵀ * L)⁻¹ * V_Δ2⁻¹ * (Lᵀ * L)⁻¹ * Lᵀ) := by rw [hGA]
        _ = L * ((Lᵀ * L)⁻¹ * (Lᵀ * L)) * (Lᵀ * L)⁻¹ * V_Δ2⁻¹ * (Lᵀ * L)⁻¹ * Lᵀ := by
              simp only [Matrix.mul_assoc]
        _ = G_mp := by rw [Matrix.nonsing_inv_mul _ hLL_det, Matrix.mul_one]
  have hMP_eq : AppA.moorePenroseInverse V_Δ_full = G_mp :=
    (AppA.isMoorePenroseInverse_iff_eq.mp hMP).symm
  have hfull_contrast_vec : β_ols - β_2sls = L *ᵥ (β_ols₂ - β_2sls₂) := by
    ext q
    obtain ⟨s, rfl⟩ := e_k.surjective q
    have hrhs := congrFun (hL_mulVec (β_ols₂ - β_2sls₂)) s
    dsimp only [Function.comp_apply] at hrhs
    rw [hrhs]
    cases s with
    | inl i =>
      change (β_ols₁ - β_2sls₁) i = ((-Q_mat) *ᵥ (β_ols₂ - β_2sls₂)) i
      have hneg : β_2sls₂ - β_ols₂ = -(β_ols₂ - β_2sls₂) := by abel
      have hvec : (β_ols₁ - β_2sls₁) = (-Q_mat) *ᵥ (β_ols₂ - β_2sls₂) := by
        rw [hβ₁_diff, hneg, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.neg_mulVec,
          Matrix.mulVec_mulVec]
      exact congrFun hvec i
    | inr j => rfl
  have hTfull_num :
      (β_ols - β_2sls) ⬝ᵥ (AppA.moorePenroseInverse V_Δ_full *ᵥ (β_ols - β_2sls)) =
        (β_ols₂ - β_2sls₂) ⬝ᵥ (V_Δ2⁻¹ *ᵥ (β_ols₂ - β_2sls₂)) := by
    rw [hMP_eq, hfull_contrast_vec]
    set d := β_ols₂ - β_2sls₂
    have hG_Ld : G_mp *ᵥ (L *ᵥ d) = (L * (Lᵀ * L)⁻¹) *ᵥ (V_Δ2⁻¹ *ᵥ d) := by
      dsimp [G_mp]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h1 : (Lᵀ * L)⁻¹ * (Lᵀ * L) = 1 := Matrix.nonsing_inv_mul _ hLL_det
      congr 1
      calc L * ((Lᵀ * L)⁻¹ * (V_Δ2⁻¹ * ((Lᵀ * L)⁻¹ * (Lᵀ * L))))
          = L * ((Lᵀ * L)⁻¹ * (V_Δ2⁻¹ * 1)) := by rw [h1]
        _ = L * ((Lᵀ * L)⁻¹ * V_Δ2⁻¹) := by rw [Matrix.mul_one]
    rw [hG_Ld, dotProduct_mulVec_adj, Matrix.transpose_mul, hLLinv_symm, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLL_det, Matrix.one_mulVec]
  have hTfull_eq_T : T_full = T := by dsimp [T_full, T]; rw [hTfull_num]
  exact ⟨⟨hXX_pd, hAp_pd, hXM₁X_pd, hVΔ2_pd, hD_αα_pd⟩,
    hβ₁_diff, hV_full_eq, ⟨hT_eq_W0, hTfull_eq_T, hTfull_eq_T.trans hT_eq_W0⟩⟩

/-- ECON Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic).
Hausman covariance identity behind (12.64): with `A = (X' P_Z X)⁻¹ X' P_Z` and `B = (X' X)⁻¹ X'`,
the contrast `β̃_{2sls} - β̂_{ols}` equals `(A - B) Y`, and
`(A - B)(A - B)' = (X' P_Z X)⁻¹ - (X' X)⁻¹`, whose `β₂` block is
`V_Δ2 = (X₂' (P_Z - P₁) X₂)⁻¹ - (X₂' M₁ X₂)⁻¹`. Hence, when `Var(Y | X, Z) = σ² I_n`,
`Var(β̃_{2sls} - β̂_{ols} | X, Z) = σ² ((X' P_Z X)⁻¹ - (X' X)⁻¹)` and
`Var(β̃₂ - β̂₂ | X, Z) = σ² V_Δ2`. -/
theorem result_12_29_durbin_wu_hausman_endogeneity_hausman_cov
    {n k₁ k₂ ℓ₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin k₂) ℝ)
    (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (Y : Fin n → ℝ)
    (hZZ : ((stackCols X₁ Z₂)ᵀ * stackCols X₁ Z₂).PosDef)
    (hrank_PZX : (projMat (stackCols X₁ Z₂) * stackCols X₁ X₂).rank = k₁ + k₂)
    (hX₂MZ : (X₂ᵀ * annihMat (stackCols X₁ Z₂) * X₂).PosDef) :
    let X := stackCols X₁ X₂
    let Z := stackCols X₁ Z₂
    let A : Matrix (Fin (k₁ + k₂)) (Fin n) ℝ :=
      (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ * (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ)
    let B : Matrix (Fin (k₁ + k₂)) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
    let V_Δ2 : Matrix (Fin k₂) (Fin k₂) ℝ :=
      (X₂ᵀ * (projMat Z - projMat X₁) * X₂)⁻¹ - (X₂ᵀ * annihMat X₁ * X₂)⁻¹
    twoSLSMat X Z Y - (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) = (A - B) *ᵥ Y ∧
      (A - B) * (A - B)ᵀ = (Xᵀ * projMat Z * X)⁻¹ - (Xᵀ * X)⁻¹ ∧
      ((A - B) * (A - B)ᵀ).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁) = V_Δ2 := by
  obtain ⟨⟨hXX, -, -, -, -⟩, -, hVfull, -⟩ :=
    result_12_29_durbin_wu_hausman_endogeneity X₁ X₂ Z₂ Y 1 hZZ hrank_PZX hX₂MZ
  dsimp only
  generalize hXdef : stackCols X₁ X₂ = X at hXX hVfull hrank_PZX ⊢
  generalize hZdef : stackCols X₁ Z₂ = Z at hZZ hVfull hrank_PZX ⊢
  -- projector facts
  have hZZu : IsUnit (Zᵀ * Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hZZ.isUnit
  have hZZinv_symm : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨P, hP_def⟩ : ∃ P, P = projMat Z := ⟨_, rfl⟩
  have hPsym : Pᵀ = P := by
    rw [hP_def]; unfold projMat
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hZZinv_symm,
      Matrix.mul_assoc]
  have hPidem : P * P = P := by
    rw [hP_def]; unfold projMat
    calc Z * (Zᵀ * Z)⁻¹ * Zᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ)
        = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * Z)) * (Zᵀ * Z)⁻¹ * Zᵀ := by simp only [Matrix.mul_assoc]
      _ = Z * (Zᵀ * Z)⁻¹ * Zᵀ := by rw [Matrix.nonsing_inv_mul _ hZZu, Matrix.mul_one]
  have hPP : ∀ {m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ), P * (P * M) = P * M := by
    intro m M; rw [← Matrix.mul_assoc, hPidem]
  rw [← hP_def] at hrank_PZX hVfull ⊢
  have hHform : Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ = Xᵀ * P := by
    rw [hP_def]; unfold projMat; simp only [Matrix.mul_assoc]
  obtain ⟨G, hG_def⟩ : ∃ G, G = Xᵀ * P * X := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K, K = Xᵀ * X := ⟨_, rfl⟩
  have hGform : Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X = G := by rw [hHform, hG_def]
  have hPX_pd : ((P * X)ᵀ * (P * X)).PosDef := by
    have hinj := (Ch07.matrix_rank_eq_iff_injective_mulVec (P * X)).mp hrank_PZX
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj
  have hGeq : (P * X)ᵀ * (P * X) = G := by
    rw [Matrix.transpose_mul, hPsym, hG_def]; simp only [Matrix.mul_assoc, hPP]
  have hGu : IsUnit G.det := by
    rw [← hGeq]; exact (Matrix.isUnit_iff_isUnit_det _).mp hPX_pd.isUnit
  have hKu : IsUnit K.det := by
    rw [hK_def]; exact (Matrix.isUnit_iff_isUnit_det _).mp hXX.isUnit
  have hGsym : Gᵀ = G := by
    rw [hG_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPsym,
      Matrix.mul_assoc]
  have hKsym : Kᵀ = K := by
    rw [hK_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGsym]
  have hKinv_symm : (K⁻¹)ᵀ = K⁻¹ := by rw [Matrix.transpose_nonsing_inv, hKsym]
  have keyG : ∀ {m : ℕ} (M : Matrix (Fin (k₁ + k₂)) (Fin m) ℝ),
      Xᵀ * (P * (X * M)) = G * M := by
    intro m M; rw [hG_def]; simp only [Matrix.mul_assoc]
  have keyK : ∀ {m : ℕ} (M : Matrix (Fin (k₁ + k₂)) (Fin m) ℝ),
      Xᵀ * (X * M) = K * M := by
    intro m M; rw [hK_def, Matrix.mul_assoc]
  -- the estimator maps
  have hA : (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ * (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) = G⁻¹ * (Xᵀ * P) := by
    rw [hGform, hHform]
  have hAt : (G⁻¹ * (Xᵀ * P))ᵀ = P * X * G⁻¹ := by
    rw [Matrix.transpose_mul, hGinv_symm, Matrix.transpose_mul, hPsym, Matrix.transpose_transpose]
  have hBt : ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ = X * K⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← hK_def, hKinv_symm]
  have hAA : G⁻¹ * (Xᵀ * P) * (P * X * G⁻¹) = G⁻¹ := by
    simp only [Matrix.mul_assoc, hPP, keyG]
    rw [Matrix.mul_nonsing_inv _ hGu, Matrix.mul_one]
  have hAB : G⁻¹ * (Xᵀ * P) * (X * K⁻¹) = K⁻¹ := by
    simp only [Matrix.mul_assoc, keyG]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]
  have hBA : K⁻¹ * Xᵀ * (P * X * G⁻¹) = K⁻¹ := by
    simp only [Matrix.mul_assoc, keyG]
    rw [Matrix.mul_nonsing_inv _ hGu, Matrix.mul_one]
  have hBB : K⁻¹ * Xᵀ * (X * K⁻¹) = K⁻¹ := by
    simp only [Matrix.mul_assoc, keyK]
    rw [Matrix.mul_nonsing_inv _ hKu, Matrix.mul_one]
  have h2 : ((Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ * (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) - (Xᵀ * X)⁻¹ * Xᵀ) *
      ((Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ * (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) - (Xᵀ * X)⁻¹ * Xᵀ)ᵀ =
      (Xᵀ * P * X)⁻¹ - (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_sub, hA, hAt, hBt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← hK_def, hAA, hAB, hBA, hBB, ← hG_def, sub_self, sub_zero]
  refine ⟨?_, h2, ?_⟩
  · simp only [twoSLSMat, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  · rw [h2, hVfull]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, stackCols,
      Matrix.of_apply, Fin.val_natAdd]
    have hne : ∀ t : Fin k₂, ¬ (k₁ + (t : ℕ) < k₁) := fun t => by omega
    simp only [hne, dite_false]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp

/-! ### Theorems 12.10 & 12.15 (Exact Finite-Sample t and F Tests) -/

private lemma measurable_matrix_entry {α I J : Type*} [MeasurableSpace α]
    {f : α → Matrix I J ℝ} (hf : Measurable f) (i : I) (j : J) :
    Measurable (fun a => f a i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)

private lemma measurable_matrix_transpose {α I J : Type*} [MeasurableSpace α]
    {f : α → Matrix I J ℝ} (hf : Measurable f) :
    Measurable (fun a => (f a)ᵀ) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_matrix_entry hf j i

private lemma measurable_matrix_mul {α I J K : Type*} [MeasurableSpace α] [Fintype J]
    {f : α → Matrix I J ℝ} {g : α → Matrix J K ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a * g a) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k =>
    Finset.measurable_sum Finset.univ fun j _ =>
      (measurable_matrix_entry hf i j).mul (measurable_matrix_entry hg j k)

private lemma measurable_matrix_sub {α I J : Type*} [MeasurableSpace α]
    {f g : α → Matrix I J ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a - g a) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    (measurable_matrix_entry hf i j).sub (measurable_matrix_entry hg i j)

private lemma measurable_stackCols {α : Type*} [MeasurableSpace α] {n m₁ m₂ : ℕ}
    {f : α → Matrix (Fin n) (Fin m₁) ℝ} {g : α → Matrix (Fin n) (Fin m₂) ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => stackCols (f a) (g a)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  dsimp only [stackCols, Matrix.of_apply]
  split_ifs with hj
  · exact measurable_matrix_entry hf i ⟨j.1, hj⟩
  · exact measurable_matrix_entry hg i ⟨j.1 - m₁, by omega⟩

private lemma measurable_nonsing_inv_fin {p : ℕ} :
    Measurable (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹) := by
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hfn : (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹ r c) =
      fun B => (B.det)⁻¹ * B.adjugate r c := by
    ext B; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hfn]
  have hdet : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B.det) := by fun_prop
  have hadj : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B.adjugate r c) :=
    (continuous_apply c).comp ((continuous_apply r).comp continuous_id.matrix_adjugate)
  exact hdet.measurable.inv.mul hadj.measurable

private lemma measurableSet_full_rank_fin {n k : ℕ} :
    MeasurableSet {M : Matrix (Fin n) (Fin k) ℝ | M.rank = k} := by
  have heq : {M : Matrix (Fin n) (Fin k) ℝ | M.rank = k} = {M | (Mᵀ * M).det ≠ 0} := by
    ext M
    change M.rank = k ↔ (Mᵀ * M).det ≠ 0
    refine ⟨fun hrk => (posDef_gram_of_rank_eq hrk).det_pos.ne', fun hne => ?_⟩
    have hunit : IsUnit (Mᵀ * M) :=
      (Matrix.isUnit_iff_isUnit_det (Mᵀ * M)).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrg : (Mᵀ * M).rank = k := by simpa using Matrix.rank_of_isUnit (Mᵀ * M) hunit
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rank_conjTranspose_mul_self] at hrg
  rw [heq]
  exact ((by fun_prop : Continuous fun M : Matrix (Fin n) (Fin k) ℝ =>
    (Mᵀ * M).det).isOpen_preimage {x : ℝ | x ≠ 0} isOpen_ne).measurableSet

/-- ECON Theorem 12.10.
Exact finite-sample null distributions for generated-regressor two-step OLS inference when
`v | (X, Z) ~ N(0, σ² I_n)` (`v ⟂ (X, Z)`, `v ~ N(0, σ² I_n)`, `0 < σ`), `W_hat = [W₁, Z Â₂]` is
`(X, Z)`-measurable with `rank(W_hat) = k₁ + q` `P`-a.s. (`0 < q`, `k₁ + q < n`), and `H₀ : β₂ = 0`:
1. Each generated-regressor `t`-statistic `t_m = β̂_{k₁ + m} / √(s² [(Ŵ' Ŵ)⁻¹]_{k₁+m, k₁+m})` has
   exact `studentT (n - (k₁ + q))` distribution (`s² = SSR / (n - (k₁ + q))`).
2. The homoskedastic `F` statistic `F = W⁰ / q = (β̂₂' ([(Ŵ' Ŵ)⁻¹]_{22})⁻¹ β̂₂ / q) / s²` has exact
   `fisherF q (n - (k₁ + q))` distribution. -/
theorem theorem_12_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n mX ℓ k₁ q : ℕ} (hq : 0 < q) (hkn : k₁ + q < n)
    {σ : ℝ} (hσ : 0 < σ)
    {X : Ω → Matrix (Fin n) (Fin mX) ℝ} (hX_meas : Measurable X)
    {Z : Ω → Matrix (Fin n) (Fin ℓ) ℝ} (hZ_meas : Measurable Z)
    {W₁_fn : Matrix (Fin n) (Fin mX) ℝ × Matrix (Fin n) (Fin ℓ) ℝ → Matrix (Fin n) (Fin k₁) ℝ}
    (hW₁_meas : Measurable W₁_fn)
    {A₂_fn : Matrix (Fin n) (Fin mX) ℝ × Matrix (Fin n) (Fin ℓ) ℝ → Matrix (Fin ℓ) (Fin q) ℝ}
    (hA₂_meas : Measurable A₂_fn)
    (hW_rank : ∀ᵐ ω ∂P,
      (stackCols (W₁_fn (X ω, Z ω)) (Z ω * A₂_fn (X ω, Z ω))).rank = k₁ + q)
    {v : Ω → EuclideanSpace ℝ (Fin n)} (hv_meas : Measurable v)
    (hv_ind : IndepFun v (fun ω => (X ω, Z ω)) P)
    (hv_law : HasLaw v (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (β₁ : Fin k₁ → ℝ) {W₂ : Ω → Matrix (Fin n) (Fin q) ℝ}
    {β₂ : Fin q → ℝ} (hH₀ : β₂ = 0)
    {Y : Ω → Fin n → ℝ}
    (hY : ∀ ω, Y ω = W₁_fn (X ω, Z ω) *ᵥ β₁ + W₂ ω *ᵥ β₂ + (v ω).ofLp) :
    let W_hat : Ω → Matrix (Fin n) (Fin (k₁ + q)) ℝ :=
      fun ω => stackCols (W₁_fn (X ω, Z ω)) (Z ω * A₂_fn (X ω, Z ω))
    let β_hat : Ω → Fin (k₁ + q) → ℝ :=
      fun ω => ((W_hat ω)ᵀ * W_hat ω)⁻¹ *ᵥ ((W_hat ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ := fun ω =>
      (((n - (k₁ + q) : ℕ) : ℝ))⁻¹ *
        ∑ i : Fin n, (Y ω i - (W_hat ω *ᵥ β_hat ω) i) ^ 2
    let β_hat₂ : Ω → Fin q → ℝ := fun ω m => β_hat ω (Fin.natAdd k₁ m)
    let D₂₂ : Ω → Matrix (Fin q) (Fin q) ℝ := fun ω =>
      (((W_hat ω)ᵀ * W_hat ω)⁻¹).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
    let W0 : Ω → ℝ := fun ω => (β_hat₂ ω ⬝ᵥ ((D₂₂ ω)⁻¹ *ᵥ β_hat₂ ω)) / sSq ω
    let F_stat : Ω → ℝ := fun ω => W0 ω / (q : ℝ)
    (∀ m : Fin q,
      let j := Fin.natAdd k₁ m
      HasLaw (fun ω => β_hat ω j / Real.sqrt (sSq ω * ((W_hat ω)ᵀ * W_hat ω)⁻¹ j j))
        (studentT ((n - (k₁ + q) : ℕ) : ℝ)) P) ∧
      HasLaw F_stat (fisherF (q : ℝ) ((n - (k₁ + q) : ℕ) : ℝ)) P := by
  intro W_hat β_hat sSq β_hat₂ D₂₂ W0 F_stat
  have : IsProbabilityMeasure (P.map v) := by rw [hv_law.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hv_law.aemeasurable
  let β_full : Fin (k₁ + q) → ℝ := Sum.elim β₁ 0 ∘ finSumFinEquiv.symm
  have hY_full : ∀ ω, Y ω = W_hat ω *ᵥ β_full + (v ω).ofLp := by
    intro ω
    rw [hY ω, hH₀, Matrix.mulVec_zero, add_zero]
    congr 1
    dsimp [W_hat, β_full]
    rw [stackCols_mulVec_sumElim (W₁_fn (X ω, Z ω)) (Z ω * A₂_fn (X ω, Z ω)) β₁ 0,
      Matrix.mulVec_zero, add_zero]
  have hWhat_fn_meas : Measurable (fun p : Matrix (Fin n) (Fin mX) ℝ × Matrix (Fin n) (Fin ℓ) ℝ =>
      stackCols (W₁_fn p) (p.2 * A₂_fn p)) :=
    measurable_stackCols hW₁_meas (measurable_matrix_mul measurable_snd hA₂_meas)
  have hWhat_meas : Measurable W_hat := hWhat_fn_meas.comp (hX_meas.prodMk hZ_meas)
  have hv_ind_W : IndepFun v W_hat P := hv_ind.comp measurable_id hWhat_fn_meas
  -- Part 1: exact studentT law via Ch05.theorem_5_8
  have ht_part : ∀ m : Fin q,
      let j := Fin.natAdd k₁ m
      HasLaw (fun ω => β_hat ω j / Real.sqrt (sSq ω * ((W_hat ω)ᵀ * W_hat ω)⁻¹ j j))
        (studentT ((n - (k₁ + q) : ℕ) : ℝ)) P := by
    intro m
    let j := Fin.natAdd k₁ m
    have hβj0 : β_full j = 0 := by
      change (Sum.elim β₁ (0 : Fin q → ℝ)) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr m))) = 0
      rw [finSumFinEquiv.symm_apply_apply]; rfl
    have h58 := Ch05.theorem_5_8 hkn β_full hσ j hWhat_meas hW_rank hv_meas hv_ind_W hv_law hY_full
    simpa [W_hat, β_hat, sSq, hβj0, sub_zero] using h58
  -- Part 2: exact fisherF law
  refine ⟨ht_part, ?_⟩
  let ν : ℕ := n - (k₁ + q)
  have hν_pos : 0 < ν := Nat.sub_pos_of_lt hkn
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hν_real : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
  have : IsProbabilityMeasure (fisherF (q : ℝ) (ν : ℝ)) :=
    isProbabilityMeasure_fisherF hq_real hν_real
  set μ_v := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
  let b₂_of : Matrix (Fin n) (Fin (k₁ + q)) ℝ × EuclideanSpace ℝ (Fin n) → Fin q → ℝ :=
    fun p m => (((p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2.ofLp)) (Fin.natAdd k₁ m))
  let D₂₂_of : Matrix (Fin n) (Fin (k₁ + q)) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun M => ((Mᵀ * M)⁻¹).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
  let sSq_of : Matrix (Fin n) (Fin (k₁ + q)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => (ν : ℝ)⁻¹ * ∑ i : Fin n, (((1 - p.1 * (p.1ᵀ * p.1)⁻¹ * p.1ᵀ) *ᵥ p.2.ofLp) i) ^ 2
  let fFn : Matrix (Fin n) (Fin (k₁ + q)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => ((b₂_of p ⬝ᵥ ((D₂₂_of p.1)⁻¹ *ᵥ b₂_of p)) / sSq_of p) / (q : ℝ)
  have hinv_gram_meas : Measurable (fun M : Matrix (Fin n) (Fin (k₁ + q)) ℝ => (Mᵀ * M)⁻¹) :=
    measurable_nonsing_inv_fin.comp
      (measurable_matrix_mul (measurable_matrix_transpose measurable_id) measurable_id)
  have hD₂₂_inv_meas : Measurable (fun M : Matrix (Fin n) (Fin (k₁ + q)) ℝ => (D₂₂_of M)⁻¹) := by
    have hsub : Measurable (fun M : Matrix (Fin n) (Fin (k₁ + q)) ℝ => D₂₂_of M) :=
      measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b =>
        measurable_matrix_entry hinv_gram_meas (Fin.natAdd k₁ a) (Fin.natAdd k₁ b)
    exact measurable_nonsing_inv_fin.comp hsub
  have hb₂_meas : ∀ m : Fin q, Measurable (fun p => b₂_of p m) := by
    intro m
    dsimp only [b₂_of, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun c _ => ?_
    exact (measurable_matrix_entry (hinv_gram_meas.comp measurable_fst) (Fin.natAdd k₁ m) c).mul
      (Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_matrix_entry measurable_fst i c).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp measurable_snd))
  have hsSq_meas : Measurable sSq_of := by
    have hannih_p : Measurable (fun p : Matrix (Fin n) (Fin (k₁ + q)) ℝ × EuclideanSpace ℝ (Fin n) =>
        (1 : Matrix (Fin n) (Fin n) ℝ) - p.1 * (p.1ᵀ * p.1)⁻¹ * p.1ᵀ) :=
      measurable_matrix_sub measurable_const
        (measurable_matrix_mul
          (measurable_matrix_mul measurable_fst (hinv_gram_meas.comp measurable_fst))
          (measurable_matrix_transpose measurable_fst))
    dsimp only [sSq_of, Matrix.mulVec, dotProduct]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
    refine Measurable.pow_const ?_ 2
    exact Finset.measurable_sum Finset.univ fun j _ =>
      (measurable_matrix_entry hannih_p i j).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp measurable_snd)
  have hfFn_meas : Measurable fFn := by
    have hnum : Measurable (fun p => b₂_of p ⬝ᵥ ((D₂₂_of p.1)⁻¹ *ᵥ b₂_of p)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum Finset.univ fun a _ =>
        (hb₂_meas a).mul (Finset.measurable_sum Finset.univ fun b _ =>
          (((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
            (hD₂₂_inv_meas.comp measurable_fst)))).mul (hb₂_meas b))
    exact (hnum.div hsSq_meas).div_const (q : ℝ)
  have hcond_F : ∀ M ∈ {M : Matrix (Fin n) (Fin (k₁ + q)) ℝ | M.rank = k₁ + q},
      HasLaw (fun u => fFn (M, u)) (fisherF (q : ℝ) (ν : ℝ)) μ_v := by
    intro M hMrank
    have hpd_M : (Mᵀ * M).PosDef := posDef_gram_of_rank_eq hMrank
    have hdet_M : IsUnit (Mᵀ * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd_M.isUnit
    have hid_v : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_v μ_v :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    obtain ⟨hQ_denom_law, hind_sSq_β⟩ := Ch05.theorem_5_7 hkn 0 hσ
      (X := fun _ : EuclideanSpace ℝ (Fin n) => M) measurable_const (ae_of_all _ fun _ => hMrank)
      measurable_id (indepFun_const_right _ M) hid_v (Y := fun u => M *ᵥ 0 + u.ofLp) (fun _ => rfl)
    let R₂ : Matrix (Fin q) (Fin (k₁ + q)) ℝ :=
      Matrix.of fun m c => if c = Fin.natAdd k₁ m then 1 else 0
    let A₂ : Matrix (Fin q) (Fin n) ℝ := R₂ * (Mᵀ * M)⁻¹ * Mᵀ
    have hD₂₂_pd : (D₂₂_of M).PosDef := by
      have hinj_R₂ : Function.Injective R₂ᵀ.mulVec := by
        intro u v huv
        ext m
        have hm := congrFun huv (Fin.natAdd k₁ m)
        simp only [R₂, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply] at hm
        have hsum_eq : ∀ w : Fin q → ℝ,
            (∑ i : Fin q, (if Fin.natAdd k₁ m = Fin.natAdd k₁ i then (1 : ℝ) else 0) * w i) = w m := by
          intro w
          have ht : ∀ i : Fin q, (if Fin.natAdd k₁ m = Fin.natAdd k₁ i then (1 : ℝ) else 0) * w i =
              if i = m then w m else 0 := fun i => by
            by_cases him : i = m
            · subst him; simp
            · have hne : Fin.natAdd k₁ m ≠ Fin.natAdd k₁ i := fun h =>
                him (Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val h.symm))
              simp [him, hne]
          simp_rw [ht]; simp
        rwa [hsum_eq u, hsum_eq v] at hm
      have hp := hpd_M.inv.conjTranspose_mul_mul_same hinj_R₂
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hp
      have hR_eq : R₂ * (Mᵀ * M)⁻¹ * R₂ᵀ = D₂₂_of M := by
        ext a b
        simp [R₂, D₂₂_of, Matrix.mul_apply, Matrix.transpose_apply]
      rwa [hR_eq] at hp
    have hcov_A₂ : A₂ * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * A₂ᵀ = σ ^ 2 • D₂₂_of M := by
      have hinv_T : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hpd_M.inv.isHermitian
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      congr 1
      dsimp [A₂]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_T]
      have hmid : R₂ * (Mᵀ * M)⁻¹ * Mᵀ * (M * ((Mᵀ * M)⁻¹ * R₂ᵀ)) =
          R₂ * ((Mᵀ * M)⁻¹ * (Mᵀ * M)) * (Mᵀ * M)⁻¹ * R₂ᵀ := by simp only [Matrix.mul_assoc]
      rw [hmid, Matrix.nonsing_inv_mul _ hdet_M, Matrix.mul_one]
      ext a b
      simp [R₂, D₂₂_of, Matrix.mul_apply, Matrix.transpose_apply]
    have hb₂_law : HasLaw (fun u : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (b₂_of (M, u)))
        (multivariateGaussian 0 (σ ^ 2 • D₂₂_of M)) μ_v := by
      have hm := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 A₂
        (Matrix.PosSemidef.one.smul (sq_nonneg σ)) hid_v
      rw [map_zero, zero_add, hcov_A₂] at hm
      refine hm.congr (ae_of_all _ fun u => ?_)
      ext m
      simp only [zero_add, id_eq, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      dsimp [A₂, R₂, b₂_of]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
    have hσD_pd : (σ ^ 2 • D₂₂_of M).PosDef := hD₂₂_pd.smul (sq_pos_of_pos hσ)
    have hQm_law_raw := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq hσD_pd hb₂_law
    let Qm : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (b₂_of (M, u) ⬝ᵥ ((D₂₂_of M)⁻¹ *ᵥ b₂_of (M, u))) / σ ^ 2
    let Qr : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (ν : ℝ) * sSq_of (M, u) / σ ^ 2
    have hQm_law : HasLaw Qm (Hansen_PSE.Common.chiSquared q) μ_v := by
      refine hQm_law_raw.congr (ae_of_all _ fun u => ?_)
      dsimp only
      rw [Matrix.inner_toEuclideanCLM, Ch07.matrix_smul_inv (sq_pos_of_pos hσ).ne']
      simp [Qm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
    have hQr_law : HasLaw Qr (Hansen_PSE.Common.chiSquared ν) μ_v := by
      refine hQ_denom_law.congr (ae_of_all _ fun u => ?_)
      dsimp only [Qr, sSq_of, ν]
      congr 2; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : u.ofLp - M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ u.ofLp)) =
          (1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ u.ofLp := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hi : ((M *ᵥ 0 + u.ofLp) i -
          (M *ᵥ (WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ 0 + u.ofLp)))).ofLp) i) =
          ((1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ u.ofLp) i := by
        simp only [Matrix.mulVec_zero, zero_add]
        exact congrFun h1 i
      rw [hi]
    have hind_Qm_Qr : IndepFun Qm Qr μ_v := by
      let g_m : EuclideanSpace ℝ (Fin (k₁ + q)) → ℝ := fun b =>
        let b₂ : Fin q → ℝ := fun m => b (Fin.natAdd k₁ m)
        (b₂ ⬝ᵥ ((D₂₂_of M)⁻¹ *ᵥ b₂)) / σ ^ 2
      have hg_m : Measurable g_m := by
        refine (Finset.measurable_sum Finset.univ fun a _ => ?_).div_const (σ ^ 2)
        exact ((PiLp.continuous_apply 2 _ (Fin.natAdd k₁ a)).measurable).mul
          (Finset.measurable_sum Finset.univ fun c _ =>
            measurable_const.mul ((PiLp.continuous_apply 2 _ (Fin.natAdd k₁ c)).measurable))
      have hQm_eq : Qm = g_m ∘ fun u : EuclideanSpace ℝ (Fin n) =>
          WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ 0 + u.ofLp))) := by
        ext u; simp [Qm, g_m, b₂_of]
      have hQr_eq : Qr = (fun s : ℝ => (ν : ℝ) * s / σ ^ 2) ∘ fun u : EuclideanSpace ℝ (Fin n) =>
          (((n - (k₁ + q) : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((M *ᵥ 0 + u.ofLp) i -
            (M *ᵥ (WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ 0 + u.ofLp)))).ofLp) i) ^ 2) := by
        ext u
        dsimp only [Qr, sSq_of, Function.comp_apply, ν]
        congr 2; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec_zero, zero_add]
        have h1 : u.ofLp - M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ u.ofLp)) =
            (1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ u.ofLp := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact congrArg (· ^ 2) (congrFun h1 i).symm
      rw [hQm_eq, hQr_eq]
      exact hind_sSq_β.symm.comp hg_m ((measurable_id.const_mul (ν : ℝ)).div_const (σ ^ 2))
    have hF_ratio := Hansen_PSE.Ch05.theorem_5_21_nat hq hν_pos hind_Qm_Qr hQm_law hQr_law
    refine hF_ratio.congr (ae_of_all _ fun u => ?_)
    dsimp [Qm, Qr, fFn]
    have hσ2_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have hν_ne : (ν : ℝ) ≠ 0 := hν_real.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hq_real.ne'
    have h1 : ((ν : ℝ) * sSq_of (M, u) / σ ^ 2) / (ν : ℝ) = sSq_of (M, u) / σ ^ 2 := by
      field_simp [hν_ne]
    rw [h1]
    set A_val := b₂_of (M, u) ⬝ᵥ ((D₂₂_of M)⁻¹ *ᵥ b₂_of (M, u))
    set S_val := sSq_of (M, u)
    by_cases hS0 : S_val = 0
    · simp [hS0]
    · field_simp [hσ2_ne, hq_ne, hS0]
  have hprod : P.map (fun ω => (W_hat ω, v ω)) = (P.map W_hat).prod μ_v := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hWhat_meas.aemeasurable hv_meas.aemeasurable).mp
      hv_ind_W.symm, hv_law.map_eq]
  have : IsProbabilityMeasure (P.map W_hat) :=
    isProbabilityMeasure_map_of_aemeasurable hWhat_meas.aemeasurable
  have hae_M : ∀ᵐ M ∂(P.map W_hat), M.rank = k₁ + q := by
    have hc : {M : Matrix (Fin n) (Fin (k₁ + q)) ℝ | M.rank ≠ k₁ + q} =
        {M : Matrix (Fin n) (Fin (k₁ + q)) ℝ | M.rank = k₁ + q}ᶜ := rfl
    rw [ae_iff, hc, Measure.map_apply hWhat_meas measurableSet_full_rank_fin.compl]
    exact mem_ae_iff.mp hW_rank
  have hfFn_W_law : HasLaw (fun ω => fFn (W_hat ω, v ω)) (fisherF (q : ℝ) (ν : ℝ)) P := by
    have hm : Measurable (fun ω => fFn (W_hat ω, v ω)) :=
      hfFn_meas.comp (hWhat_meas.prodMk hv_meas)
    refine ⟨hm.aemeasurable, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply hm hB]
    change P ((fun ω => (W_hat ω, v ω)) ⁻¹' (fFn ⁻¹' B)) = _
    rw [← Measure.map_apply (hWhat_meas.prodMk hv_meas) (hfFn_meas hB), hprod,
      Measure.prod_apply (hfFn_meas hB)]
    have hslice : (fun M => μ_v (Prod.mk M ⁻¹' (fFn ⁻¹' B))) =ᵐ[P.map W_hat]
        fun _ => fisherF (q : ℝ) (ν : ℝ) B := by
      filter_upwards [hae_M] with M hM
      have hMm : Measurable (fun u => fFn (M, u)) :=
        hfFn_meas.comp (measurable_const.prodMk measurable_id)
      change μ_v ((fun u => fFn (M, u)) ⁻¹' B) = _
      rw [← Measure.map_apply hMm hB, (hcond_F M hM).map_eq]
    rw [lintegral_congr_ae hslice, lintegral_const, measure_univ, mul_one]
  refine hfFn_W_law.congr ?_
  filter_upwards [hW_rank] with ω hrk
  have hdet_W : IsUnit ((W_hat ω)ᵀ * W_hat ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_gram_of_rank_eq hrk).isUnit
  have hβ_add : β_hat ω = β_full + ((W_hat ω)ᵀ * W_hat ω)⁻¹ *ᵥ ((W_hat ω)ᵀ *ᵥ (v ω).ofLp) := by
    dsimp only [β_hat]
    rw [hY_full ω, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc _ _ (W_hat ω),
      Matrix.nonsing_inv_mul _ hdet_W, Matrix.one_mulVec]
  have hb₂_eq : β_hat₂ ω = b₂_of (W_hat ω, v ω) := by
    ext m
    dsimp only [β_hat₂, b₂_of]
    rw [hβ_add, Pi.add_apply]
    have h0 : β_full (Fin.natAdd k₁ m) = 0 := by
      change (Sum.elim β₁ (0 : Fin q → ℝ)) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr m))) = 0
      rw [finSumFinEquiv.symm_apply_apply]; rfl
    rw [h0, zero_add]
  have hres_eq : Y ω - W_hat ω *ᵥ β_hat ω =
      (1 - W_hat ω * ((W_hat ω)ᵀ * W_hat ω)⁻¹ * (W_hat ω)ᵀ) *ᵥ (v ω).ofLp := by
    rw [hβ_add, hY_full ω, Matrix.mulVec_add, add_sub_add_left_eq_sub, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hsSq_eq : sSq ω = sSq_of (W_hat ω, v ω) := by
    dsimp only [sSq, sSq_of, ν]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (congrFun hres_eq i)
  change F_stat ω = fFn (W_hat ω, v ω)
  dsimp only [F_stat, W0, D₂₂, fFn, D₂₂_of]
  rw [hb₂_eq, hsSq_eq]

/-- ECON Theorem 12.15.
Exact finite-sample null `fisherF k₂ (n - k₁ - 2 * k₂)` distribution and exact size `α` of the
control-function homoskedastic `F` test of `H₀ : α = 0` (`E[X₂ e] = 0`) when
`e | (X, Z) ~ N(0, σ² I_n)` (`0 < σ`, `0 < k₂`, `k₁ + 2 * k₂ < n`), `Z = [X₁, Z₂]`,
`Û₂ = annihMat Z * X₂`, and `[X₁, X₂, Û₂]` has full column rank `k₁ + 2 * k₂` `P`-a.s. -/
theorem theorem_12_15 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k₁ k₂ ℓ₂ : ℕ} (hk₂ : 0 < k₂) (hkn : k₁ + 2 * k₂ < n)
    {σ : ℝ} (hσ : 0 < σ)
    {X₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ} (hX₁_meas : Measurable X₁)
    {X₂ : Ω → Matrix (Fin n) (Fin k₂) ℝ} (hX₂_meas : Measurable X₂)
    {Z₂ : Ω → Matrix (Fin n) (Fin ℓ₂) ℝ} (hZ₂_meas : Measurable Z₂)
    (hD_rank : ∀ᵐ ω ∂P,
      (stackCols (stackCols (X₁ ω) (X₂ ω))
        (annihMat (stackCols (X₁ ω) (Z₂ ω)) * X₂ ω)).rank = (k₁ + k₂) + k₂)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e (fun ω => (X₁ ω, X₂ ω, Z₂ ω)) P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (β₁ : Fin k₁ → ℝ) (β₂ : Fin k₂ → ℝ)
    {Y : Ω → Fin n → ℝ}
    (hY : ∀ ω, Y ω = X₁ ω *ᵥ β₁ + X₂ ω *ᵥ β₂ + (e ω).ofLp) :
    let D : Ω → Matrix (Fin n) (Fin ((k₁ + k₂) + k₂)) ℝ := fun ω =>
      stackCols (stackCols (X₁ ω) (X₂ ω)) (annihMat (stackCols (X₁ ω) (Z₂ ω)) * X₂ ω)
    let θ_hat : Ω → Fin ((k₁ + k₂) + k₂) → ℝ :=
      fun ω => ((D ω)ᵀ * D ω)⁻¹ *ᵥ ((D ω)ᵀ *ᵥ Y ω)
    let sSq : Ω → ℝ := fun ω =>
      (((n - k₁ - 2 * k₂ : ℕ) : ℝ))⁻¹ *
        ∑ i : Fin n, (Y ω i - (D ω *ᵥ θ_hat ω) i) ^ 2
    let α_hat : Ω → Fin k₂ → ℝ := fun ω j => θ_hat ω (Fin.natAdd (k₁ + k₂) j)
    let D_αα : Ω → Matrix (Fin k₂) (Fin k₂) ℝ := fun ω =>
      (((D ω)ᵀ * D ω)⁻¹).submatrix (Fin.natAdd (k₁ + k₂)) (Fin.natAdd (k₁ + k₂))
    let F_stat : Ω → ℝ := fun ω =>
      ((α_hat ω ⬝ᵥ ((D_αα ω)⁻¹ *ᵥ α_hat ω)) / sSq ω) / (k₂ : ℝ)
    HasLaw F_stat (fisherF (k₂ : ℝ) ((n - k₁ - 2 * k₂ : ℕ) : ℝ)) P ∧
      (∀ {c α : ℝ},
        ProbabilityTheory.cdf (fisherF (k₂ : ℝ) ((n - k₁ - 2 * k₂ : ℕ) : ℝ)) c = 1 - α →
        P.real {ω | c < F_stat ω} = α) := by
  intro D θ_hat sSq α_hat D_αα F_stat
  have : IsProbabilityMeasure (P.map e) := by rw [he_law.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map he_law.aemeasurable
  have hkn' : (k₁ + k₂) + k₂ < n := by omega
  have hsub_eq : n - ((k₁ + k₂) + k₂) = n - k₁ - 2 * k₂ := by omega
  -- Pack (X₁, X₂, Z₂) into X_amb : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ and Z_amb = 1
  let pack_fn : Matrix (Fin n) (Fin k₁) ℝ × (Matrix (Fin n) (Fin k₂) ℝ × Matrix (Fin n) (Fin ℓ₂) ℝ) →
      Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ :=
    fun t => stackCols (stackCols t.1 t.2.1) t.2.2
  have hpack_meas : Measurable pack_fn :=
    measurable_stackCols
      (measurable_stackCols measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd)
  let X_amb : Ω → Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ :=
    fun ω => pack_fn (X₁ ω, (X₂ ω, Z₂ ω))
  let Z_amb : Ω → Matrix (Fin n) (Fin n) ℝ := fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)
  have hXamb_meas : Measurable X_amb :=
    hpack_meas.comp (hX₁_meas.prodMk (hX₂_meas.prodMk hZ₂_meas))
  let getX₁ : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ → Matrix (Fin n) (Fin k₁) ℝ :=
    fun M => M.submatrix id (fun a => Fin.castAdd ℓ₂ (Fin.castAdd k₂ a))
  let getX₂ : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ → Matrix (Fin n) (Fin k₂) ℝ :=
    fun M => M.submatrix id (fun a => Fin.castAdd ℓ₂ (Fin.natAdd k₁ a))
  let getZ₂ : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ → Matrix (Fin n) (Fin ℓ₂) ℝ :=
    fun M => M.submatrix id (fun a => Fin.natAdd (k₁ + k₂) a)
  have hgetX₁_meas : Measurable getX₁ :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
      measurable_matrix_entry measurable_id i (Fin.castAdd ℓ₂ (Fin.castAdd k₂ a))
  have hgetX₂_meas : Measurable getX₂ :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
      measurable_matrix_entry measurable_id i (Fin.castAdd ℓ₂ (Fin.natAdd k₁ a))
  have hgetZ₂_meas : Measurable getZ₂ :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
      measurable_matrix_entry measurable_id i (Fin.natAdd (k₁ + k₂) a)
  let W₁_fn : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ × Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin (k₁ + k₂)) ℝ :=
    fun p => stackCols (getX₁ p.1) (getX₂ p.1)
  let A₂_fn : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ × Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin k₂) ℝ :=
    fun p => annihMat (stackCols (getX₁ p.1) (getZ₂ p.1)) * getX₂ p.1
  have hW₁_meas : Measurable W₁_fn :=
    measurable_stackCols (hgetX₁_meas.comp measurable_fst) (hgetX₂_meas.comp measurable_fst)
  have hZstack_meas : Measurable (fun p : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      stackCols (getX₁ p.1) (getZ₂ p.1)) :=
    measurable_stackCols (hgetX₁_meas.comp measurable_fst) (hgetZ₂_meas.comp measurable_fst)
  have hA₂_meas : Measurable A₂_fn := by
    have hinv_Z : Measurable (fun p : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ × Matrix (Fin n) (Fin n) ℝ =>
        ((stackCols (getX₁ p.1) (getZ₂ p.1))ᵀ * stackCols (getX₁ p.1) (getZ₂ p.1))⁻¹) :=
      measurable_nonsing_inv_fin.comp
        (measurable_matrix_mul (measurable_matrix_transpose hZstack_meas) hZstack_meas)
    have hannih_Z : Measurable (fun p : Matrix (Fin n) (Fin ((k₁ + k₂) + ℓ₂)) ℝ × Matrix (Fin n) (Fin n) ℝ =>
        annihMat (stackCols (getX₁ p.1) (getZ₂ p.1))) :=
      measurable_matrix_sub measurable_const
        (measurable_matrix_mul (measurable_matrix_mul hZstack_meas hinv_Z)
          (measurable_matrix_transpose hZstack_meas))
    exact measurable_matrix_mul hannih_Z (hgetX₂_meas.comp measurable_fst)
  have hget_id : ∀ ω, getX₁ (X_amb ω) = X₁ ω ∧ getX₂ (X_amb ω) = X₂ ω ∧ getZ₂ (X_amb ω) = Z₂ ω := by
    intro ω
    refine ⟨?_, ?_, ?_⟩
    · ext i a
      change stackCols (stackCols (X₁ ω) (X₂ ω)) (Z₂ ω) i (Fin.castAdd ℓ₂ (Fin.castAdd k₂ a)) = X₁ ω i a
      rw [stackCols_castAdd, stackCols_castAdd]
    · ext i a
      change stackCols (stackCols (X₁ ω) (X₂ ω)) (Z₂ ω) i (Fin.castAdd ℓ₂ (Fin.natAdd k₁ a)) = X₂ ω i a
      rw [stackCols_castAdd, stackCols_natAdd]
    · ext i a
      change stackCols (stackCols (X₁ ω) (X₂ ω)) (Z₂ ω) i (Fin.natAdd (k₁ + k₂) a) = Z₂ ω i a
      rw [stackCols_natAdd]
  have hD_eq : ∀ ω, stackCols (W₁_fn (X_amb ω, Z_amb ω)) (Z_amb ω * A₂_fn (X_amb ω, Z_amb ω)) = D ω := by
    intro ω
    obtain ⟨h1, h2, h3⟩ := hget_id ω
    dsimp only [W₁_fn, A₂_fn, Z_amb, D]
    rw [Matrix.one_mul, h1, h2, h3]
  have he_ind_amb : IndepFun e (fun ω => (X_amb ω, Z_amb ω)) P :=
    he_ind.comp measurable_id (hpack_meas.prodMk measurable_const)
  let β₁₂ : Fin (k₁ + k₂) → ℝ := Sum.elim β₁ β₂ ∘ finSumFinEquiv.symm
  have hY_amb : ∀ ω, Y ω = W₁_fn (X_amb ω, Z_amb ω) *ᵥ β₁₂ +
      (fun _ => (0 : Matrix (Fin n) (Fin k₂) ℝ)) ω *ᵥ (0 : Fin k₂ → ℝ) + (e ω).ofLp := by
    intro ω
    obtain ⟨h1, h2, _⟩ := hget_id ω
    dsimp only [W₁_fn, β₁₂]
    rw [h1, h2, stackCols_mulVec_sumElim (X₁ ω) (X₂ ω) β₁ β₂, Matrix.mulVec_zero, add_zero, hY ω]
  have hrank_amb : ∀ᵐ ω ∂P,
      (stackCols (W₁_fn (X_amb ω, Z_amb ω)) (Z_amb ω * A₂_fn (X_amb ω, Z_amb ω))).rank =
        (k₁ + k₂) + k₂ := by
    filter_upwards [hD_rank] with ω hrk
    rwa [hD_eq ω]
  have h10 := (theorem_12_10 hk₂ hkn' hσ (X := X_amb) hXamb_meas (Z := Z_amb) measurable_const
    hW₁_meas hA₂_meas hrank_amb he_meas he_ind_amb he_law β₁₂ rfl hY_amb).2
  rw [hsub_eq] at h10
  have hF_law : HasLaw F_stat (fisherF (k₂ : ℝ) ((n - k₁ - 2 * k₂ : ℕ) : ℝ)) P := by
    refine h10.congr (ae_of_all _ fun ω => ?_)
    dsimp only [F_stat, α_hat, D_αα, sSq, θ_hat]
    simp only [hD_eq ω]
  refine ⟨hF_law, fun {c α} hcdf => ?_⟩
  set ν_F := fisherF (k₂ : ℝ) ((n - k₁ - 2 * k₂ : ℕ) : ℝ)
  have hprob_F : IsProbabilityMeasure ν_F :=
    isProbabilityMeasure_fisherF (Nat.cast_pos.mpr hk₂)
      (Nat.cast_pos.mpr (by omega : 0 < n - k₁ - 2 * k₂))
  have hpre : {ω | c < F_stat ω} = F_stat ⁻¹' Ioi c := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hF_law.aemeasurable measurableSet_Ioi,
    hF_law.map_eq, ← measureReal_def]
  have hsplit : ν_F.real (Iic c) + ν_F.real (Ioi c) = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union (disjoint_iff_inter_eq_empty.mpr (by ext u; simp))
        measurableSet_Ioi,
      Iic_union_Ioi, measure_univ, ENNReal.toReal_one]
  rw [← ProbabilityTheory.cdf_eq_real ν_F c, hcdf] at hsplit
  linarith


/-! ### Self-Contained Helpers for Overidentification & Identification Failure -/

private lemma euclideanSpace_sum_apply_c {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  simp

private lemma isLittleOpF_one_iff_tendstoInMeasure_zero_c {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {f : ℕ → Ω → E} :
    IsLittleOpF (fun _ : ℕ => P) f atTop 1 ↔
      TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h ε hε
    have h2 := h (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.one_apply, abs_one, mul_one, sub_zero] at hω ⊢
    linarith
  · intro h ε hε
    have h1 := h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.one_apply, abs_one, mul_one, sub_zero] at hω ⊢
    exact hω.le

private lemma tendstoInMeasure_const_c {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (c : E) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  convert measure_empty (μ := P)
  ext
  simp [hε.not_ge]

private lemma popCrossMat_transpose_c {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m p : ℕ}
    (U₀ : Ω → EuclideanSpace ℝ (Fin m)) (V₀ : Ω → EuclideanSpace ℝ (Fin p)) :
    (popCrossMat P U₀ V₀)ᵀ = popCrossMat P V₀ U₀ := by
  ext a b
  simp only [popCrossMat, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)

private lemma sampleCrossMat_transpose_c {Ω : Type*} {m p : ℕ}
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (V : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (n : ℕ) (ω : Ω) :
    (sampleCrossMat U V n ω)ᵀ = sampleCrossMat V U n ω := by
  ext a b
  simp [sampleCrossMat, Matrix.sum_apply, mul_comm]

private lemma smul_inv_smul_mul_c {a b c d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) (C : Matrix (Fin c) (Fin d) ℝ) :
    (r • A) * (r⁻¹ • B) * (r • C) = r • (A * B * C) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp

private lemma inv_smul_mul_smul_c {b c d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (B : Matrix (Fin b) (Fin c) ℝ) (C : Matrix (Fin c) (Fin d) ℝ) :
    (r⁻¹ • B) * (r • C) = B * C := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]

private lemma continuous_matMul_c {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  fun_prop

private lemma tendstoInMeasure_matMul_const_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {B : ℕ → Ω → Matrix (Fin b) (Fin c) ℝ}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin b) (Fin c) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hB : TendstoInMeasure P B atTop (fun _ => B₀)) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop (fun _ => A₀ * B₀) := by
  have hm := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2)
    continuous_matMul_c.continuousAt (tendstoInMeasure_prodMk_const hA hB)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma tendstoInMeasure_matTranspose_const_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {A₀ : Matrix (Fin a) (Fin b) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀)) :
    TendstoInMeasure P (fun n ω => (A n ω)ᵀ) atTop (fun _ => A₀ᵀ) := by
  rw [Ch07.tendstoInMeasure_matrix_iff_entry]
  intro i j
  exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hA) j i

private lemma aemeasurable_matrix_inv_entry_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {M : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ r s : Fin m, AEMeasurable (fun ω => M ω r s) P) (r s : Fin m) :
    AEMeasurable (fun ω => (M ω)⁻¹ r s) P := by
  let vecToMat : EuclideanSpace ℝ (Fin m × Fin m) → Matrix (Fin m) (Fin m) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b =>
      PiLp.continuous_apply 2 (fun _ : Fin m × Fin m => ℝ) (a, b)
  have hinv_meas : Measurable (fun v : EuclideanSpace ℝ (Fin m × Fin m) => (vecToMat v)⁻¹ r s) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin m × Fin m) => (vecToMat v)⁻¹ r s) =
        fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate r s := by
      ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hvm_cont.matrix_det.measurable.inv.mul
      (((continuous_apply s).comp ((continuous_apply r).comp hvm_cont.matrix_adjugate)).measurable)
  let M_vec : Ω → EuclideanSpace ℝ (Fin m × Fin m) :=
    fun ω => WithLp.toLp 2 fun p => M ω p.1 p.2
  have hM_vec_aem : AEMeasurable M_vec P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hM p.1 p.2)
  have hcomp_eq : (fun ω => (M ω)⁻¹ r s) = (fun v => (vecToMat v)⁻¹ r s) ∘ M_vec := by
    ext ω; rfl
  rw [hcomp_eq]
  exact hinv_meas.comp_aemeasurable hM_vec_aem

private lemma aemeasurable_sampleCrossMat_entry_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {U : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {V : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P)
    (n : ℕ) (a : Fin m) (b : Fin p) :
    AEMeasurable (fun ω => sampleCrossMat U V n ω a b) P := by
  simp only [sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).measurable.comp_aemeasurable (hU i)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) b).measurable.comp_aemeasurable (hV i))).const_mul _

private lemma tendsto_probReal_Iic_of_tendstoInDistribution_c
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → ℝ} {W₀ : Ω' → ℝ}
    (hW : TendstoInDistribution W atTop W₀ (fun _ => P) P')
    {c : ℝ} (hnull : (P'.map W₀) {c} = 0) :
    Tendsto (fun n => P.real {ω | W n ω ≤ c}) atTop (𝓝 ((P'.map W₀).real (Iic c))) := by
  have h1 : ∀ n, IsProbabilityMeasure (P.map (W n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW.forall_aemeasurable n)
  have h0 : IsProbabilityMeasure (P'.map W₀) :=
    isProbabilityMeasure_map_of_aemeasurable hW.aemeasurable_limit
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P.map (W n), h1 n⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨P'.map W₀, h0⟩
  have hfrontier : (μ₀ : Measure ℝ) (frontier (Iic c)) = 0 := by
    rw [frontier_Iic]; exact hnull
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hfrontier
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (μ₀ : Measure ℝ) (Iic c))).comp ht
  refine hreal.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply, Measure.real]
  congr 1
  exact Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) measurableSet_Iic

private lemma clt_linear_slutsky_c {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m ℓ : ℕ}
    {Ω_sc : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hΩ_psd : Ω_sc.PosSemidef)
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hS_clt : TendstoInDistribution S atTop (id : EuclideanSpace ℝ (Fin ℓ) → _)
      (fun _ => P) (multivariateGaussian 0 Ω_sc))
    {G_hat : ℕ → Ω → Matrix (Fin m) (Fin ℓ) ℝ} {G₀ : Matrix (Fin m) (Fin ℓ) ℝ}
    (hG_inm : TendstoInMeasure P G_hat atTop (fun _ => G₀))
    (hG_aem : ∀ n a b, AEMeasurable (fun ω => G_hat n ω a b) P)
    {T_n : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hT_aem : ∀ n, AEMeasurable (T_n n) P)
    (hR_inm : TendstoInMeasure P
      (fun n ω => T_n n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S n ω).ofLp))
      atTop (fun _ => 0))
    {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : G₀ * Ω_sc * G₀ᵀ = V)
    {Ξ : Ω' → EuclideanSpace ℝ (Fin m)}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 V) P') :
    TendstoInDistribution T_n atTop Ξ (fun _ => P) P' := by
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 Ω_sc
  let matToVec : Matrix (Fin m) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin m × Fin ℓ) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (G_hat n ω)) atTop
      (fun _ => matToVec G₀) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hG_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (G_hat n ω)) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hG_aem n p.1 p.2)
  let action : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m × Fin ℓ) →
      EuclideanSpace ℝ (Fin m) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin m × Fin ℓ => ℝ) (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) b).comp continuous_fst)
  have hprod_clt := hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hact_cont hB_inm hB_aem
  let R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => T_n n ω - action (S n ω, matToVec (G_hat n ω))
  have hR_eq : R_rem = fun n ω => T_n n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S n ω).ofLp) := by
    ext n ω a; simp [R_rem, action, matToVec, Matrix.mulVec, dotProduct]
  have hR_inm' : TendstoInMeasure P R_rem atTop (fun _ => 0) := by rwa [hR_eq]
  have hR_aem : ∀ n, AEMeasurable (R_rem n) P :=
    fun n => (hT_aem n).sub (hprod_clt.forall_aemeasurable n)
  have hsum_clt := hprod_clt.add_of_tendstoInMeasure_const hR_inm' hR_aem
  have hlhs : (fun n => (fun ω => action (S n ω, matToVec (G_hat n ω))) + R_rem n) = T_n := by
    ext n ω a; simp [R_rem]
  rw [hlhs] at hsum_clt
  let L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ProbabilityTheory.matrixToEuclideanCLMRect G₀
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin ℓ) => action (id z, matToVec G₀) + 0) = L := by
    ext z a
    rw [add_zero]
    simp only [action, matToVec, L, id_eq]
    rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    simp [Matrix.mulVec, dotProduct]
  rw [hlim_fn] at hsum_clt
  have hmap_law : P_sc.map L = P'.map Ξ := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L 0 hΩ_psd, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hV, hΞ.map_eq]
  have : IsProbabilityMeasure (P_sc.map L) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Ξ) :=
    isProbabilityMeasure_map_of_aemeasurable hΞ.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hΞ.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) =
      ⟨P'.map Ξ, inferInstance⟩ := Subtype.ext hmap_law
  rw [← hpt]
  exact hsum_clt.tendsto

private lemma wald_chiSq_slutsky_clt_c {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {q : ℕ} (hq : 0 < q)
    {V₀ : Matrix (Fin q) (Fin q) ℝ} (hV₀ : V₀.PosDef)
    {Z_n : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (hZ_clt : TendstoInDistribution Z_n atTop (id : EuclideanSpace ℝ (Fin q) → _)
      (fun _ => P) (multivariateGaussian 0 V₀))
    {V_hat : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ}
    (hV_inm : TendstoInMeasure P V_hat atTop (fun _ => V₀))
    (hV_aem : ∀ n r s, AEMeasurable (fun ω => V_hat n ω r s) P)
    {W_n : ℕ → Ω → ℝ} (hW_aem : ∀ n, AEMeasurable (W_n n) P)
    (hW_rem : TendstoInMeasure P
      (fun n ω => W_n n ω - (Z_n n ω).ofLp ⬝ᵥ ((V_hat n ω)⁻¹ *ᵥ (Z_n n ω).ofLp))
      atTop (fun _ => 0))
    {Q_lim : Ω' → ℝ}
    (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution W_n atTop Q_lim (fun _ => P) P' := by
  let P_mv : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 V₀
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin q) → _) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hVinv_inm : TendstoInMeasure P (fun n ω => (V_hat n ω)⁻¹) atTop (fun _ => V₀⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hV₀) hV_inm
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (V_hat n ω)⁻¹) atTop
      (fun _ => matToVec V₀⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hVinv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (V_hat n ω)⁻¹) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_matrix_inv_entry_c (hV_aem n) p.1 p.2)
  let qform : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q × Fin q) → ℝ :=
    fun p => p.1.ofLp ⬝ᵥ ((vecToMat p.2) *ᵥ p.1.ofLp)
  have hqf_cont : Continuous qform := by
    simp only [qform, vecToMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) i).comp continuous_fst).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin q × Fin q => ℝ) (i, j)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) j).comp continuous_fst))
  have hqf_clt := hZ_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hqf_cont hB_inm hB_aem
  let R_w : ℕ → Ω → ℝ := fun n ω => W_n n ω - qform (Z_n n ω, matToVec (V_hat n ω)⁻¹)
  have hRw_eq : R_w = fun n ω => W_n n ω - (Z_n n ω).ofLp ⬝ᵥ ((V_hat n ω)⁻¹ *ᵥ (Z_n n ω).ofLp) := by
    ext n ω; simp [R_w, qform, matToVec, vecToMat, Matrix.mulVec, dotProduct]
  have hRw_inm : TendstoInMeasure P R_w atTop (fun _ => 0) := by rwa [hRw_eq]
  have hRw_aem : ∀ n, AEMeasurable (R_w n) P :=
    fun n => (hW_aem n).sub (hqf_clt.forall_aemeasurable n)
  have hsum_clt := hqf_clt.add_of_tendstoInMeasure_const hRw_inm hRw_aem
  have hlhs : (fun n => (fun ω => qform (Z_n n ω, matToVec (V_hat n ω)⁻¹)) + R_w n) = W_n := by
    ext n ω; simp [R_w]
  rw [hlhs] at hsum_clt
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (id z, matToVec V₀⁻¹) + 0) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM, add_zero]
    dsimp only [qform, matToVec, vecToMat, id_eq]; rfl
  rw [hlim_fn] at hsum_clt
  have hchi_law := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq hV₀ hZ_law
  dsimp only [id] at hchi_law
  have hmap_eq : P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫) =
      P'.map Q_lim := by
    have hdef : Hansen_PSE.Common.chiSquared q = StatLean.MultipleTesting.chiSquared q := rfl
    rw [hchi_law.map_eq, hdef, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ :=
    Subtype.ext hmap_eq
  rw [← hpt]
  exact hsum_clt.tendsto

private lemma chiSq_tail_tendsto_of_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : ℕ} (hν : 0 < ν) {W_n : ℕ → Ω → ℝ}
    (hW_clt : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared ν) P' →
      TendstoInDistribution W_n atTop Q_lim (fun _ => P) P')
    {c α : ℝ} (hα : α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared ν) c) :
    Tendsto (fun n => P.real {ω | c < W_n n ω}) atTop (𝓝 α) := by
  have : NeZero ν := ⟨hν.ne'⟩
  set χ : Measure ℝ := StatLean.MultipleTesting.chiSquared ν
  have hQ_law : HasLaw (id : ℝ → ℝ) χ χ := ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := hW_clt hQ_law
  have hnull_c : (χ.map (id : ℝ → ℝ)) {c} = 0 := by
    rw [Measure.map_id]
    change (ProbabilityTheory.gammaMeasure ((ν : ℝ) / 2) (1 / 2)) {c} = 0
    rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_eq_zero.mpr (measure_singleton c)]
    simp
  have ht_le := tendsto_probReal_Iic_of_tendstoInDistribution_c hclt hnull_c
  rw [Measure.map_id, ← ProbabilityTheory.cdf_eq_real χ c] at ht_le
  have ht_gt : Tendsto (fun n => 1 - P.real {ω | W_n n ω ≤ c})
      atTop (𝓝 (1 - ProbabilityTheory.cdf χ c)) :=
    tendsto_const_nhds.sub ht_le
  rw [← hα] at ht_gt
  refine ht_gt.congr fun n => ?_
  have hnm : NullMeasurableSet {ω | W_n n ω ≤ c} P :=
    (hclt.forall_aemeasurable n).nullMeasurable measurableSet_Iic
  have hcompl : {ω | c < W_n n ω} = {ω | W_n n ω ≤ c}ᶜ := by ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnm]

/- Central chi-square law for any symmetric idempotent quadratic form `z ↦ ∑ i, ((Q *ᵥ z) i)^2`
of trace `ν > 0` applied to `z ~ N(0, I_n)`. -/
private lemma hasLaw_norm_sq_symm_idempotent_central_c
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n ν : ℕ} (hν : 0 < ν) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Qᵀ = Q) (hQ_idem : Q * Q = Q) (hQ_tr : Q.trace = (ν : ℝ))
    {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hz : HasLaw z (multivariateGaussian 0 1) P) :
    HasLaw (fun ω => ∑ i : Fin n, ((Q *ᵥ (z ω).ofLp) i) ^ 2)
      (StatLean.MultipleTesting.chiSquared ν) P := by
  classical
  have hQ_herm : Q.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hidem_elem : IsIdempotentElem Q := hQ_idem
  have hspec : spectrum ℝ Q ⊆ ({0, 1} : Set ℝ) := IsIdempotentElem.spectrum_subset ℝ hidem_elem
  set ev := hQ_herm.eigenvalues
  have hev01 : ∀ i : Fin n, ev i = 0 ∨ ev i = 1 := fun i => by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hspec (hQ_herm.eigenvalues_mem_spectrum_real i)
  set S₁ := Finset.univ.filter (fun i : Fin n => ev i = 1)
  set S₀ := Finset.univ.filter (fun i : Fin n => ev i = 0)
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h0; linarith
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hev01 i).symm
  have hcard1 : Fintype.card {i : Fin n // ev i = 1} = ν := by
    have htr := hQ_herm.trace_eq_sum_eigenvalues
    change Q.trace = ∑ i : Fin n, ev i at htr
    rw [hQ_tr, ← hunion, Finset.sum_union hdisj] at htr
    have hsum1 : ∑ i ∈ S₁, ev i = (S₁.card : ℝ) := by
      calc ∑ i ∈ S₁, ev i = ∑ _i ∈ S₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (S₁.card : ℝ) := by simp
    have hsum0 : ∑ i ∈ S₀, ev i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    rw [hsum1, hsum0, add_zero] at htr
    exact (Fintype.card_subtype _).trans (Nat.cast_injective htr.symm)
  let e_sub : Fin ν ≃ {i : Fin n // ev i = 1} := (Fintype.equivFinOfCardEq hcard1).symm
  set U : Matrix (Fin n) (Fin n) ℝ := (hQ_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : star U * U = 1 := hQ_herm.eigenvectorUnitary.prop.1
  have hUt_eq : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  let B : Matrix (Fin ν) (Fin n) ℝ := Matrix.of fun r c => Uᵀ (e_sub r).1 c
  have hBBt : B * Bᵀ = 1 := by
    ext r₁ r₂
    have h1 : (B * Bᵀ) r₁ r₂ = (Uᵀ * U) (e_sub r₁).1 (e_sub r₂).1 := by
      simp [B, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, ← hUt_eq, hUtU, Matrix.one_apply, Matrix.one_apply]
    by_cases h : r₁ = r₂
    · subst h; simp
    · have hne : (e_sub r₁).1 ≠ (e_sub r₂).1 := fun hc => h (e_sub.injective (Subtype.ext hc))
      simp [hne, h]
  have hnorm_eq : ∀ v : Fin n → ℝ,
      (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 := by
    intro v
    have hspec_eq : Q = U * Matrix.diagonal ev * Uᵀ := by
      have hs := hQ_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, ev, hUt_eq] using hs
    have hQv : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = v ⬝ᵥ (Q *ᵥ v) := by
      have hsq_dot : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
        simp [dotProduct, sq]
      rw [hsq_dot]
      calc (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)
          = ((Q *ᵥ v) ᵥ* Qᵀ) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, hQ_symm]
        _ = (Q *ᵥ (Q *ᵥ v)) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
        _ = (Q *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hQ_idem]
        _ = v ⬝ᵥ (Q *ᵥ v) := dotProduct_comm _ _
    rw [hQv, hspec_eq]
    have hdiag : v ⬝ᵥ ((U * Matrix.diagonal ev * Uᵀ) *ᵥ v) =
        ∑ i : Fin n, ev i * ((Uᵀ *ᵥ v) i) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hswap : v ⬝ᵥ (U *ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v))) =
          (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec]
        congr 1
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hswap]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag, ← hunion, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ S₀, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, zero_mul]
    have h1 : ∑ i ∈ S₁, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = ∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    rw [h0, add_zero, h1, EuclideanSpace.real_norm_sq_eq]
    have hsub_sum : (∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2) =
        ∑ s : {i : Fin n // ev i = 1}, ((Uᵀ *ᵥ v) s.1) ^ 2 :=
      Finset.sum_subtype S₁ (fun i => by simp [S₁]) (fun i => ((Uᵀ *ᵥ v) i) ^ 2)
    rw [hsub_sum, ← Equiv.sum_comp e_sub (fun s => ((Uᵀ *ᵥ v) s.1) ^ 2)]
    refine Finset.sum_congr rfl fun r _ => by simp [B, mulVec, dotProduct]
  have hBz : HasLaw (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect B (z ω))
      (multivariateGaussian 0 1) P := by
    have h := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 B Matrix.PosSemidef.one hz
    simpa [map_zero, zero_add, Matrix.mul_one, hBBt] using h
  have hchi := Hansen_PSE.Ch05.theorem_5_18_multivariate hν hBz
  have hdef : Hansen_PSE.Common.chiSquared ν = StatLean.MultipleTesting.chiSquared ν := rfl
  rw [hdef] at hchi
  exact hchi.congr (ae_of_all _ fun ω => by
    dsimp only
    rw [hnorm_eq (z ω).ofLp]; rfl)

/- Open-neighborhood stability of `Matrix.PosDef` among symmetric matrices. -/
private lemma exists_pos_forall_posDef_of_symm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Matrix (Fin m) (Fin m) ℝ, Aᵀ = A → ‖A - B‖ < δ → A.PosDef := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, zero_lt_one, fun A hAsym _ => ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial],
      fun v hv => False.elim (hv (Subsingleton.elim v 0))⟩
  · let S_sph : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
    have hcomp : IsCompact S_sph := isCompact_sphere 0 1
    have hne : S_sph.Nonempty := by
      let u0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm_pos⟩ 1
      refine ⟨u0, ?_⟩
      simp [S_sph, u0]
    let qB : EuclideanSpace ℝ (Fin m) → ℝ := fun u => u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)
    have hqB_cont : Continuous qB := by
      simp only [qB, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).mul
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j))
    obtain ⟨u_min, hu_mem, hu_min⟩ := hcomp.exists_isMinOn hne hqB_cont.continuousOn
    have hu_norm : ‖u_min‖ = 1 := by simpa [S_sph] using hu_mem
    have hu_ne : u_min.ofLp ≠ 0 := by
      intro h0
      have : u_min = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    have hc0_pos : 0 < qB u_min := by
      simpa [qB, star_trivial] using hB.dotProduct_mulVec_pos hu_ne
    refine ⟨qB u_min / 2, half_pos hc0_pos, fun A hAsym hdist => ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial], fun v hv => ?_⟩
    simp only [star_trivial]
    let v_lp : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
    have hv_pos : 0 < ‖v_lp‖ := norm_pos_iff.mpr fun h0 => hv (congrArg WithLp.ofLp h0)
    let u : EuclideanSpace ℝ (Fin m) := (‖v_lp‖)⁻¹ • v_lp
    have hu_sph : u ∈ S_sph := by
      simp [S_sph, u, norm_smul, hv_pos.ne']
    have hqB_ge : qB u_min * ‖v_lp‖ ^ 2 ≤ v ⬝ᵥ (B *ᵥ v) := by
      have hle : qB u_min ≤ qB u := hu_min hu_sph
      have hscale : qB u = (‖v_lp‖)⁻¹ ^ 2 * (v ⬝ᵥ (B *ᵥ v)) := by
        dsimp [qB, u, v_lp]
        change ((‖v_lp‖)⁻¹ • v) ⬝ᵥ (B *ᵥ ((‖v_lp‖)⁻¹ • v)) = _
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v_lp‖)
      rw [hscale] at hmul
      have h1 : (‖v_lp‖)⁻¹ ^ 2 * (v ⬝ᵥ (B *ᵥ v)) * ‖v_lp‖ ^ 2 = v ⬝ᵥ (B *ᵥ v) := by
        field_simp [hv_pos.ne']
      linarith
    -- Bound |(A - B) quadratic form| by ‖A - B‖ * ‖v_lp‖^2 via Cauchy-Schwarz!
    let Δ := A - B
    have hdiff_bound : |v ⬝ᵥ (Δ *ᵥ v)| ≤ ‖Δ‖ * ‖v_lp‖ ^ 2 := by
      have h1 : v ⬝ᵥ (Δ *ᵥ v) = ⟪v_lp, WithLp.toLp 2 (Δ *ᵥ v)⟫ := by
        simp [v_lp, PiLp.inner_apply, dotProduct, mul_comm]
      rw [h1]
      calc |⟪v_lp, WithLp.toLp 2 (Δ *ᵥ v)⟫|
          ≤ ‖v_lp‖ * ‖WithLp.toLp 2 (Δ *ᵥ v)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v_lp‖ * (‖Δ‖ * ‖v_lp‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (Δ *ᵥ v))),
              ← Real.sqrt_sq (mul_nonneg (norm_nonneg Δ) (norm_nonneg v_lp))]
            refine Real.sqrt_le_sqrt ?_
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Matrix.frobenius_norm_def]
            have hrpow : (∑ i : Fin m, ∑ j : Fin m, ‖Δ i j‖ ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) * 2) =
                ∑ i : Fin m, ∑ j : Fin m, (Δ i j) ^ 2 := by
              have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖Δ i j‖ ^ (2 : ℝ) :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
              have hm1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
              rw [hm1, Real.rpow_one]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
            rw [← Real.rpow_two ((∑ i : Fin m, ∑ j : Fin m, ‖Δ i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)),
              ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity),
              hrpow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ => ?_
            let row_i : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j => Δ i j)
            have hcs := abs_real_inner_le_norm row_i v_lp
            have hsq_cs : |⟪row_i, v_lp⟫| ^ 2 ≤ (‖row_i‖ * ‖v_lp‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcs 2
            rw [sq_abs, mul_pow, EuclideanSpace.real_norm_sq_eq,
              EuclideanSpace.real_norm_sq_eq] at hsq_cs
            have hinn : ⟪row_i, v_lp⟫ = (Δ *ᵥ v) i := by
              simp [row_i, v_lp, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
            simpa [hinn, row_i, v_lp] using hsq_cs
        _ = ‖Δ‖ * ‖v_lp‖ ^ 2 := by ring
    have hv_decomp : v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v) + v ⬝ᵥ (Δ *ᵥ v) := by
      dsimp [Δ]; rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hlt_half : ‖Δ‖ * ‖v_lp‖ ^ 2 < (qB u_min / 2) * ‖v_lp‖ ^ 2 :=
      mul_lt_mul_of_pos_right hdist (sq_pos_of_pos hv_pos)
    have hlow := neg_le_of_abs_le hdiff_bound
    have hpos_half : 0 < (qB u_min / 2) * ‖v_lp‖ ^ 2 :=
      mul_pos (half_pos hc0_pos) (sq_pos_of_pos hv_pos)
    linarith

/-! ### Algebraic Helpers for Partitioned Projections (`N = C*`) -/

private lemma stackCols_castAdd_c {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ)
    (i : Fin n) (a : Fin m₁) :
    stackCols A B i (Fin.castAdd m₂ a) = A i a := by
  simp [stackCols, a.isLt]

private lemma stackCols_natAdd_c {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ)
    (i : Fin n) (b : Fin m₂) :
    stackCols A B i (Fin.natAdd m₁ b) = B i b := by
  have hb : ¬ ((Fin.natAdd m₁ b).1 < m₁) := by simp
  simp only [stackCols, Matrix.of_apply, hb, ↓reduceDIte]
  exact congrArg (B i) (Fin.ext (by simp))

private lemma mul_stackCols_c {p n m₁ m₂ : ℕ}
    (M : Matrix (Fin p) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ) :
    M * stackCols A B = stackCols (M * A) (M * B) := by
  ext i j
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective j
  cases c with
  | inl a =>
    change (M * stackCols A B) i (Fin.castAdd m₂ a) =
      stackCols (M * A) (M * B) i (Fin.castAdd m₂ a)
    simp [Matrix.mul_apply, stackCols_castAdd_c]
  | inr b =>
    change (M * stackCols A B) i (Fin.natAdd m₁ b) =
      stackCols (M * A) (M * B) i (Fin.natAdd m₁ b)
    simp [Matrix.mul_apply, stackCols_natAdd_c]

private lemma gram_stackCols_submatrix_c {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ) :
    ((stackCols A B)ᵀ * stackCols A B).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (Aᵀ * A) (Aᵀ * B) (Bᵀ * A) (Bᵀ * B) := by
  ext r c
  cases r with
  | inl a₁ =>
    cases c with
    | inl a₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.castAdd m₂ a₁) (Fin.castAdd m₂ a₂) =
        (Aᵀ * A) a₁ a₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_castAdd_c]
    | inr b₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.castAdd m₂ a₁) (Fin.natAdd m₁ b₂) =
        (Aᵀ * B) a₁ b₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_castAdd_c, stackCols_natAdd_c]
  | inr b₁ =>
    cases c with
    | inl a₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.natAdd m₁ b₁) (Fin.castAdd m₂ a₂) =
        (Bᵀ * A) b₁ a₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_castAdd_c, stackCols_natAdd_c]
    | inr b₂ =>
      change ((stackCols A B)ᵀ * stackCols A B) (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₂) =
        (Bᵀ * B) b₁ b₂
      simp [Matrix.mul_apply, Matrix.transpose_apply, stackCols_natAdd_c]

private lemma inv_mul_eq_of_mul_eq_one_c {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (h1 : A * B = 1) (h2 : B * A = 1) :
    IsUnit A ∧ IsUnit A.det ∧ A⁻¹ = B := by
  have hu : IsUnit A := ⟨⟨A, B, h1, h2⟩, rfl⟩
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hinv : A⁻¹ = B := by
    calc A⁻¹ = A⁻¹ * (A * B) := by rw [h1, Matrix.mul_one]
      _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  exact ⟨hu, hd, hinv⟩

private lemma submatrix_inv_equiv_c {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : J ≃ I) {A : Matrix I I ℝ} (hA : IsUnit A.det) :
    (A⁻¹).submatrix e e = (A.submatrix e e)⁻¹ := by
  refine ((inv_mul_eq_of_mul_eq_one_c ?_ ?_).2.2).symm
  · ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.sum_comp (fun j => A (e r) j * A⁻¹ j (e c))]
    change (A * A⁻¹) (e r) (e c) = _
    rw [Matrix.mul_nonsing_inv _ hA, Matrix.one_apply]
    by_cases hrc : r = c <;> simp [hrc]
  · ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.sum_comp (fun j => A⁻¹ (e r) j * A j (e c))]
    change (A⁻¹ * A) (e r) (e c) = _
    rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_apply]
    by_cases hrc : r = c <;> simp [hrc]

private lemma projMat_symm_idem_c {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hAA : (Aᵀ * A).PosDef) :
    (projMat A)ᵀ = projMat A ∧
      projMat A * projMat A = projMat A ∧
      projMat A * A = A ∧
      (annihMat A)ᵀ = annihMat A ∧
      annihMat A * annihMat A = annihMat A ∧
      annihMat A * A = 0 := by
  have hd : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAA.isUnit
  have hinv_sym : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hAA.inv.isHermitian
  have hPsym : (projMat A)ᵀ = projMat A := by
    dsimp [projMat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_sym,
      Matrix.mul_assoc]
  have hPA : projMat A * A = A := by
    dsimp [projMat]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  have hPidem : projMat A * projMat A = projMat A := by
    calc projMat A * projMat A = (projMat A * A) * ((Aᵀ * A)⁻¹ * Aᵀ) := by
          dsimp [projMat]; simp only [Matrix.mul_assoc]
      _ = projMat A := by rw [hPA]; dsimp [projMat]; simp only [Matrix.mul_assoc]
  have hMsym : (annihMat A)ᵀ = annihMat A := by
    dsimp [annihMat]; rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym]
  have hMidem : annihMat A * annihMat A = annihMat A := by
    dsimp [annihMat]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self, sub_zero]
  have hMA : annihMat A * A = 0 := by
    dsimp [annihMat]; rw [Matrix.sub_mul, Matrix.one_mul, hPA, sub_self]
  exact ⟨hPsym, hPidem, hPA, hMsym, hMidem, hMA⟩

private lemma instrument_proj_decomp_c {n m₁ m₂ : ℕ}
    (Za : Matrix (Fin n) (Fin m₁) ℝ) (Zb : Matrix (Fin n) (Fin m₂) ℝ)
    (hZ : ((stackCols Za Zb)ᵀ * stackCols Za Zb).PosDef) :
    let Z := stackCols Za Zb
    let Ma := annihMat Za
    let R := Ma * Zb
    (Zaᵀ * Za).PosDef ∧
      (Rᵀ * R).PosDef ∧
      Zaᵀ * R = 0 ∧
      projMat Z = projMat Za + projMat R ∧
      projMat Za * projMat R = 0 ∧
      projMat R * projMat Za = 0 := by
  intro Z Ma R
  obtain ⟨hZa_pd, hR_pd, _, hPZ_eq, _⟩ := instrument_proj_decomp Za Zb hZ
  obtain ⟨hPasym, _, _, hMasym, _, hMaZa⟩ := projMat_symm_idem_c hZa_pd
  obtain ⟨hPRsym, _, _, _, _, _⟩ := projMat_symm_idem_c hR_pd
  have hZaR_zero : Zaᵀ * R = 0 := by
    calc Zaᵀ * (Ma * Zb) = (Maᵀ * Za)ᵀ * Zb := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Ma * Za)ᵀ * Zb := by rw [hMasym]
      _ = 0 := by rw [hMaZa, Matrix.transpose_zero, Matrix.zero_mul]
  have hPa_PR : projMat Za * projMat R = 0 := by
    dsimp [projMat]
    calc Za * (Zaᵀ * Za)⁻¹ * Zaᵀ * (R * (Rᵀ * R)⁻¹ * Rᵀ)
        = Za * (Zaᵀ * Za)⁻¹ * (Zaᵀ * R) * (Rᵀ * R)⁻¹ * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZaR_zero]; simp
  have hPR_Pa : projMat R * projMat Za = 0 := by
    rw [← hPRsym, ← hPasym, ← Matrix.transpose_mul, hPa_PR, Matrix.transpose_zero]
  exact ⟨hZa_pd, hR_pd, hZaR_zero, hPZ_eq, hPa_PR, hPR_Pa⟩

/-! ### Public Definitions for Sargan, Newey, and C Overidentification Tests (Sections 12.31-12.32) -/

/-- ECON Definition (12.31 Sargan and Basmann overidentification test statistics).
Deterministic sample-matrix Sargan overidentification statistic
`S = (ê' Z (Z' Z)⁻¹ Z' ê) / (n⁻¹ ê' ê)` (12.67), where `ê = Y₁ - X β̂_{2sls}`. -/
def sarganMat {n k ℓ : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y₁ : Fin n → ℝ) : ℝ :=
  let e_hat : Fin n → ℝ := Y₁ - X *ᵥ twoSLSMat X Z Y₁
  (e_hat ⬝ᵥ (projMat Z *ᵥ e_hat)) / ((n : ℝ)⁻¹ * (e_hat ⬝ᵥ e_hat))

/-- ECON Definition (12.31 Sargan and Basmann overidentification test statistics).
Sample-process Sargan overidentification test statistic (12.67):
`S_n = n (Q̂_{Z ê}' Q̂_{ZZ}⁻¹ Q̂_{Z ê}) / σ̂²` using 2SLS residuals `ê_i = Y_{1,i} - ⟪X_i, β̂_{2sls}⟫`. -/
def sarganStatistic {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) : ℝ :=
  let qZe : Fin ℓ → ℝ :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω
  ((n : ℝ) * (qZe ⬝ᵥ ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ qZe))) / sigmaHatSq2SLS Y₁ X Z n ω

/-- ECON Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics).
Deterministic sample-matrix Newey subset overidentification score statistic
`N = ê' R (R' R - R' X̂ (X̂' X̂)⁻¹ X̂' R)⁻¹ R' ê / σ̂²`, where `Z = [Za, Zb]`, `R = M_a Zb`,
`X̂ = P_Z X`, `ê = Y₁ - X β̂_{2sls}`, and `σ̂² = n⁻¹ ê' ê`. -/
def neweyMat {n k ℓ_a ℓ_b : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Za : Matrix (Fin n) (Fin ℓ_a) ℝ) (Zb : Matrix (Fin n) (Fin ℓ_b) ℝ)
    (Y₁ : Fin n → ℝ) : ℝ :=
  let Z := stackCols Za Zb
  let e_hat : Fin n → ℝ := Y₁ - X *ᵥ twoSLSMat X Z Y₁
  let sig2_hat : ℝ := (n : ℝ)⁻¹ * (e_hat ⬝ᵥ e_hat)
  let R : Matrix (Fin n) (Fin ℓ_b) ℝ := annihMat Za * Zb
  let X_hat : Matrix (Fin n) (Fin k) ℝ := projMat Z * X
  let Re : Fin ℓ_b → ℝ := Rᵀ *ᵥ e_hat
  (Re ⬝ᵥ ((Rᵀ * R - Rᵀ * X_hat * (X_hatᵀ * X_hat)⁻¹ * X_hatᵀ * R)⁻¹ *ᵥ Re)) / sig2_hat

/-- ECON Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics).
Deterministic common-denominator difference-in-Sargan statistic
`C* = (ê' P_Z ê - ẽ' P_a ẽ) / σ̂²`, where `ê` uses `Z = [Za, Zb]` and `ẽ` uses `Za`. -/
def cStarMat {n k ℓ_a ℓ_b : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Za : Matrix (Fin n) (Fin ℓ_a) ℝ) (Zb : Matrix (Fin n) (Fin ℓ_b) ℝ)
    (Y₁ : Fin n → ℝ) : ℝ :=
  let Z := stackCols Za Zb
  let e_hat : Fin n → ℝ := Y₁ - X *ᵥ twoSLSMat X Z Y₁
  let e_tilde : Fin n → ℝ := Y₁ - X *ᵥ twoSLSMat X Za Y₁
  let sig2_hat : ℝ := (n : ℝ)⁻¹ * (e_hat ⬝ᵥ e_hat)
  (e_hat ⬝ᵥ (projMat Z *ᵥ e_hat) - e_tilde ⬝ᵥ (projMat Za *ᵥ e_tilde)) / sig2_hat

/-- ECON Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics).
Sample-process Newey subset overidentification statistic `N_n`. -/
def neweyStatistic {Ω : Type*} {k ℓ_a ℓ_b : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Za : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a))
    (Zb : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)) (n : ℕ) (ω : Ω) : ℝ :=
  neweyMat (Matrix.of fun (i : Fin n) a => X i.1 ω a)
    (Matrix.of fun (i : Fin n) a => Za i.1 ω a)
    (Matrix.of fun (i : Fin n) b => Zb i.1 ω b)
    (fun i : Fin n => Y₁ i.1 ω)

/-- ECON Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics).
Sample-process common-denominator difference-in-Sargan statistic `C*_n`. -/
def cStarStatistic {Ω : Type*} {k ℓ_a ℓ_b : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Za : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a))
    (Zb : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)) (n : ℕ) (ω : Ω) : ℝ :=
  cStarMat (Matrix.of fun (i : Fin n) a => X i.1 ω a)
    (Matrix.of fun (i : Fin n) a => Za i.1 ω a)
    (Matrix.of fun (i : Fin n) b => Zb i.1 ω b)
    (fun i : Fin n => Y₁ i.1 ω)

/-- ECON Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics).
Sample-process Eichenbaum-Hansen-Singleton difference-in-Sargan statistic `C_n = S_n - S_{a,n}`. -/
def cStatistic {Ω : Type*} {k ℓ_a ℓ_b : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Za : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a))
    (Zb : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)) (n : ℕ) (ω : Ω) : ℝ :=
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) := fun i ω' =>
    WithLp.toLp 2 fun q => if h : q.1 < ℓ_a then Za i ω' ⟨q.1, h⟩ else Zb i ω' ⟨q.1 - ℓ_a, by omega⟩
  sarganStatistic Y₁ X Z n ω - sarganStatistic Y₁ X Za n ω

/-! ### Theorem 12.16 (Sargan Overidentification Test) -/

/- Core Sargan `χ²_{ℓ - k}` convergence from `scoreCov2SLS = σ2 • Q_{ZZ}` (`0 < σ2`, `k < ℓ`). -/
private lemma sargan_chiSq_of_scoreCov_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ} (hkℓ : k < ℓ)
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {σ2 : ℝ} (hσ2 : 0 < σ2)
    (hscore_eq : scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β = σ2 • popCrossMat P (Z 0) (Z 0))
    (hpop_var : popStructErrorVar P (Y₁ 0) (X 0) β = σ2)
    {Q_lim : Ω' → ℝ}
    (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared (ℓ - k)) P') :
    TendstoInDistribution (sarganStatistic Y₁ X Z) atTop Q_lim (fun _ => P) P' := by
  have h1 := h.toAssumption12_1
  obtain ⟨hM_pd, hQZZ_inm, hQXZ_inm, hQZX_inm, _, _, hbread_inv_inm, _, _⟩ := theorem_12_1 h1
  have hσhat_inm : TendstoInMeasure P (sigmaHatSq2SLS Y₁ X Z) atTop (fun _ => σ2) := by
    rw [← hpop_var]; exact (theorem_12_3 h).1
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set M := QXZ * QZZ⁻¹ * QZX
  have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_QZZ.isUnit
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  -- Symmetric square root QZZ = Qsqrt * Qsqrt via CFC.sqrt
  let Qsqrt : Matrix (Fin ℓ) (Fin ℓ) ℝ := CFC.sqrt QZZ
  let QinvSqrt : Matrix (Fin ℓ) (Fin ℓ) ℝ := Qsqrt⁻¹
  have hQsqrt_psd : Qsqrt.PosSemidef := (CFC.sqrt_nonneg QZZ).posSemidef
  have hQsqrt_symm : Qsqrtᵀ = Qsqrt := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQsqrt_psd.isHermitian
  have hQsqrt_sq : Qsqrt * Qsqrt = QZZ := by
    change CFC.sqrt QZZ * CFC.sqrt QZZ = QZZ
    rw [← sq, CFC.sq_sqrt QZZ h.posDef_QZZ.posSemidef.nonneg]
  have hQsqrt_unit : IsUnit Qsqrt := by
    have hd := hQZZ_det
    rw [← hQsqrt_sq, Matrix.det_mul] at hd
    exact (Matrix.isUnit_iff_isUnit_det Qsqrt).mpr (isUnit_of_mul_isUnit_left hd)
  have hQsqrt_det : IsUnit Qsqrt.det := (Matrix.isUnit_iff_isUnit_det Qsqrt).mp hQsqrt_unit
  have hmul_inv_Q : Qsqrt * QinvSqrt = 1 := Matrix.mul_nonsing_inv Qsqrt hQsqrt_det
  have hinv_mul_Q : QinvSqrt * Qsqrt = 1 := Matrix.nonsing_inv_mul Qsqrt hQsqrt_det
  have hQinvSqrt_symm : QinvSqrtᵀ = QinvSqrt := by
    dsimp only [QinvSqrt]; rw [Matrix.transpose_nonsing_inv, hQsqrt_symm]
  have hQZZ_inv_eq : QZZ⁻¹ = QinvSqrt * QinvSqrt := by
    refine Matrix.inv_eq_right_inv ?_
    calc QZZ * (QinvSqrt * QinvSqrt)
        = Qsqrt * (Qsqrt * QinvSqrt) * QinvSqrt := by
            rw [← hQsqrt_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_inv_Q, Matrix.mul_one, hmul_inv_Q]
  -- Standardized first-stage matrix Q_std = QinvSqrt * QZX ∈ ℝ^{ℓ × k}
  let Q_std : Matrix (Fin ℓ) (Fin k) ℝ := QinvSqrt * QZX
  have hQstd_gram : Q_stdᵀ * Q_std = M := by
    dsimp only [Q_std, M]
    rw [Matrix.transpose_mul, hQinvSqrt_symm, popCrossMat_transpose_c]
    calc (QXZ * QinvSqrt) * (QinvSqrt * QZX)
        = QXZ * (QinvSqrt * QinvSqrt) * QZX := by simp only [Matrix.mul_assoc]
      _ = QXZ * QZZ⁻¹ * QZX := by rw [← hQZZ_inv_eq]
  -- Idempotent symmetric projection M_Q = 1 - Q_std * M⁻¹ * Q_stdᵀ of trace ℓ - k > 0
  let P_Q : Matrix (Fin ℓ) (Fin ℓ) ℝ := Q_std * M⁻¹ * Q_stdᵀ
  let M_Q : Matrix (Fin ℓ) (Fin ℓ) ℝ := 1 - P_Q
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hM_pd.inv.isHermitian
  have hPQ_symm : P_Qᵀ = P_Q := by
    dsimp only [P_Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hMinv_symm]
    simp only [Q_std, Matrix.mul_assoc]
  have hPQ_idem : P_Q * P_Q = P_Q := by
    dsimp [P_Q]
    calc (Q_std * M⁻¹ * Q_stdᵀ) * (Q_std * M⁻¹ * Q_stdᵀ)
        = Q_std * M⁻¹ * (Q_stdᵀ * Q_std) * M⁻¹ * Q_stdᵀ := by simp only [Matrix.mul_assoc]
      _ = Q_std * (M⁻¹ * M) * M⁻¹ * Q_stdᵀ := by
            rw [hQstd_gram]; simp only [Matrix.mul_assoc]
      _ = Q_std * M⁻¹ * Q_stdᵀ := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_one]
  have hMQ_symm : M_Qᵀ = M_Q := by
    dsimp [M_Q]; rw [Matrix.transpose_sub, Matrix.transpose_one, hPQ_symm]
  have hMQ_idem : M_Q * M_Q = M_Q := by
    dsimp [M_Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPQ_idem,
      sub_self, sub_zero]
  have hPQ_tr : P_Q.trace = (k : ℝ) := by
    dsimp [P_Q]
    rw [Matrix.trace_mul_comm (Q_std * M⁻¹) Q_stdᵀ, ← Matrix.mul_assoc, hQstd_gram,
      Matrix.mul_nonsing_inv _ hM_det, Matrix.trace_one, Fintype.card_fin]
  have hMQ_tr : M_Q.trace = ((ℓ - k : ℕ) : ℝ) := by
    dsimp [M_Q]
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hPQ_tr, Nat.cast_sub hkℓ.le]
  -- Score CLT normalized to N(0, I_ℓ): S_std = (√σ2)⁻¹ • QinvSqrt *ᵥ S_Ze →d N(0, I_ℓ)
  let P_std : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 1
  have hZ_std_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → _) P_std P_std :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let S_Ze : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) :=
    multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β)
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → _) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hSZe_clt : TendstoInDistribution S_Ze atTop id (fun _ => P) P_sc :=
    (theorem_12_2.{_, _, 0} h).2.2.1 hW_law
  -- Sample residualized score T_res n ω := √n Q̂_{Z ê}
  let T_res : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun n ω =>
    WithLp.toLp 2 (Real.sqrt (n : ℝ) •
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω))
  let G_res_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun n ω =>
    1 - sampleCrossMat Z X n ω *
      (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ *
      sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹
  let G_res₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ := 1 - QZX * M⁻¹ * QXZ * QZZ⁻¹
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
  have hGres_inm : TendstoInMeasure P G_res_hat atTop (fun _ => G_res₀) := by
    have hprod := tendstoInMeasure_matMul_const_c
      (tendstoInMeasure_matMul_const_c
        (tendstoInMeasure_matMul_const_c hQZX_inm hbread_inv_inm) hQXZ_inm) hQZZ_inv_inm
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun x : ℝ => (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) a b - x)
      (continuous_const.sub continuous_id).continuousAt
      ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hprod) a b)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- Scale by B_norm_hat := (σ̂²)⁻¹/² ? Simpler: let Z_std_n n ω := (√σ2)⁻¹ • QinvSqrt *ᵥ T_res n ω!
  -- Wait: T_res →d N(0, G_res₀ * (σ2 • QZZ) * G_res₀ᵀ), and let's push directly to S_n via
  -- S_n = T_res' * (σ̂² • Q̂_{ZZ})⁻¹ * T_res? NO: G_res₀ * (σ2 • QZZ) * G_res₀ᵀ is SINGULAR (rank ℓ - k)!
  -- Instead, push S_Ze to P_std via C_std := (Real.sqrt σ2)⁻¹ • QinvSqrt:
  -- C_std * (σ2 • QZZ) * C_stdᵀ = 1!
  let C_std : Matrix (Fin ℓ) (Fin ℓ) ℝ := (Real.sqrt σ2)⁻¹ • QinvSqrt
  have hσ_sqrt_pos : 0 < Real.sqrt σ2 := Real.sqrt_pos.mpr hσ2
  have hCstd_cov : C_std * scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β * C_stdᵀ = 1 := by
    rw [hscore_eq]
    dsimp only [C_std]
    rw [Matrix.transpose_smul, hQinvSqrt_symm]
    have hsc : (Real.sqrt σ2)⁻¹ * σ2 * (Real.sqrt σ2)⁻¹ = 1 := by
      field_simp [hσ_sqrt_pos.ne']
      exact (Real.sq_sqrt hσ2.le).symm
    have hQ1 : QinvSqrt * QZZ * QinvSqrt = 1 := by
      rw [← hQsqrt_sq]
      calc QinvSqrt * (Qsqrt * Qsqrt) * QinvSqrt
          = (QinvSqrt * Qsqrt) * (Qsqrt * QinvSqrt) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinv_mul_Q, Matrix.one_mul, hmul_inv_Q]
    calc ((Real.sqrt σ2)⁻¹ • QinvSqrt) * (σ2 • QZZ) * ((Real.sqrt σ2)⁻¹ • QinvSqrt)
        = ((Real.sqrt σ2)⁻¹ * σ2 * (Real.sqrt σ2)⁻¹) • (QinvSqrt * QZZ * QinvSqrt) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1
          ring
      _ = 1 := by rw [hsc, hQ1, one_smul]
  -- Measurability helpers
  have hY_aem : ∀ i, AEMeasurable (Y₁ i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hZZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hZ_aem hZ_aem n r s
  have hXZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat X Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hX_aem hZ_aem n r s
  have hZX_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z X n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hZ_aem hX_aem n r s
  have hZZinv_aem : ∀ n r s, AEMeasurable (fun ω => (sampleCrossMat Z Z n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_c (hZZ_aem n) r s
  have hbread_aem : ∀ n r s, AEMeasurable (fun ω =>
      (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) r s) P :=
    fun n r s => by
      simp only [Matrix.mul_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (hXZ_aem n r d).mul (hZZinv_aem n d c)).mul (hZX_aem n c s)
  have hbreadinv_aem : ∀ n r s, AEMeasurable (fun ω =>
      (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_c (hbread_aem n) r s
  have hGres_aem : ∀ n a b, AEMeasurable (fun ω => G_res_hat n ω a b) P := fun n a b => by
    simp only [G_res_hat, Matrix.sub_apply, Matrix.mul_apply]
    exact aemeasurable_const.sub (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
          (hZX_aem n a r).mul (hbreadinv_aem n r d)).mul (hXZ_aem n d c)).mul
        (hZZinv_aem n c b))
  have h2sls_aem : ∀ n b, AEMeasurable (fun ω => twoSLSEstimator Y₁ X Z n ω b) P := fun n b => by
    have hZY_a : AEMeasurable (Ch07.sampleCross Z Y₁ n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
    simp only [twoSLSEstimator, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (hbreadinv_aem n b d).mul (hXZ_aem n d c)).mul (hZZinv_aem n c a)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable hZY_a)
  have hres_aem : ∀ n i, AEMeasurable (twoSLSResidual Y₁ X Z n i) P := fun n i => by
    unfold twoSLSResidual
    refine (hY_aem i).sub ?_
    have heq : (fun ω => ⟪X i ω, twoSLSEstimator Y₁ X Z n ω⟫) =
        fun ω => ∑ b : Fin k, twoSLSEstimator Y₁ X Z n ω b * X i ω b := by
      ext ω; simp [PiLp.inner_apply]
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (h2sls_aem n b).mul ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) b).measurable.comp_aemeasurable (hX_aem i))
  have hTres_aem : ∀ n, AEMeasurable (T_res n) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable (hZ_aem i)).mul
          (hres_aem n i)).const_mul _).const_mul _)
  have hS_aem : ∀ n, AEMeasurable (sarganStatistic Y₁ X Z n) P := fun n => by
    unfold sarganStatistic
    dsimp only
    have hqZe : ∀ a, AEMeasurable (fun ω =>
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a' : Fin ℓ => Z i ω a' * twoSLSResidual Y₁ X Z n i ω) a) P :=
      fun a => by
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable (hZ_aem i)).mul
            (hres_aem n i)).const_mul _
    have hnum : AEMeasurable (fun ω =>
        (n : ℝ) * (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω) ⬝ᵥ
          ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω)))) P := by
      simp only [dotProduct, Matrix.mulVec]
      exact (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hqZe a).mul (Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
          (hZZinv_aem n a b).mul (hqZe b))).const_mul _
    have hden : AEMeasurable (sigmaHatSq2SLS Y₁ X Z n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => (hres_aem n i).pow_const 2).const_mul _
    exact hnum.div hden
  -- Define U_n := C_std *ᵥ T_res →d M_Q *ᵥ Z_std!
  let U_n : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => WithLp.toLp 2 (C_std *ᵥ (T_res n ω).ofLp)
  have hUn_aem : ∀ n, AEMeasurable (U_n n) P := fun n =>
    (ProbabilityTheory.matrixToEuclideanCLMRect C_std).continuous.measurable.comp_aemeasurable
      (hTres_aem n)
  let H_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun n ω => C_std * G_res_hat n ω
  let H₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ := C_std * G_res₀
  have hHhat_inm : TendstoInMeasure P H_hat atTop (fun _ => H₀) :=
    tendstoInMeasure_matMul_const_c (tendstoInMeasure_const_c C_std) hGres_inm
  have hHhat_aem : ∀ n a b, AEMeasurable (fun ω => H_hat n ω a b) P := fun n a b => by
    simp only [H_hat, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (hGres_aem n c b).const_mul (C_std a c)
  -- Show T_res n ω = G_res_hat n ω *ᵥ S_Ze n ω on {n ≥ 1, det M̂ ≠ 0}!
  have hbread_inm : TendstoInMeasure P
      (fun n ω => sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)
      atTop (fun _ => M) :=
    tendstoInMeasure_matMul_const_c (tendstoInMeasure_matMul_const_c hQXZ_inm hQZZ_inv_inm) hQZX_inm
  have hdet_M_inm : TendstoInMeasure P
      (fun n ω => (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω).det)
      atTop (fun _ => M.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hbread_inm
  have hUn_rem : TendstoInMeasure P
      (fun n ω => U_n n ω - WithLp.toLp 2 (H_hat n ω *ᵥ (S_Ze n ω).ofLp))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb := (tendstoInMeasure_iff_norm.mp hdet_M_inm) (M.det / 2) (half_pos hM_pd.det_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun ω hω => ?_
    by_contra hlt
    have hm_close : |(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω).det - M.det| < M.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hlt
    have hm_u : IsUnit (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω).det :=
      Ne.isUnit (by linarith [(abs_lt.mp hm_close).1, hM_pd.det_pos] :
        0 < (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
          sampleCrossMat Z X n ω).det).ne'
    have hn_pos : 0 < n := hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
      field_simp [hn0, hp.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    -- Algebraic identity q̂_{Z ê} = G_res_hat *ᵥ q̂_{Z e}
    let qZe_true : Fin ℓ → ℝ :=
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * structError Y₁ X β i ω
    have hZY_decomp : (Ch07.sampleCross Z Y₁ n ω).ofLp =
        sampleCrossMat Z X n ω *ᵥ β.ofLp + qZe_true := by
      ext a
      have hsc : (∑ i ∈ Finset.range n, Y₁ i ω • Z i ω).ofLp a =
          ∑ i ∈ Finset.range n, Y₁ i ω * Z i ω a := by
        rw [euclideanSpace_sum_apply_c]; rfl
      simp only [Ch07.sampleCross, qZe_true, structError, sampleCrossMat, Pi.add_apply,
        Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, PiLp.smul_apply, hsc, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      have hrw1 : (∑ b : Fin k, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * X i ω b) * β b) =
          ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (Z i ω a * ∑ b : Fin k, β b * X i ω b) := by
        simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hrw1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hβ_diff : (twoSLSEstimator Y₁ X Z n ω - β).ofLp =
        ((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ *
          sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ qZe_true := by
      change (((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ *
          sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ
            (Ch07.sampleCross Z Y₁ n ω).ofLp) - β.ofLp = _
      have h1_id : ((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ *
          sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) * sampleCrossMat Z X n ω = 1 := by
        calc _ = (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ *
              (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) := by
                simp only [Matrix.mul_assoc]
          _ = 1 := Matrix.nonsing_inv_mul _ hm_u
      rw [hZY_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec, h1_id, Matrix.one_mulVec,
        add_sub_cancel_left]
    have hqZehat_eq : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω) =
        G_res_hat n ω *ᵥ qZe_true := by
      have hsub : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω) =
          qZe_true - sampleCrossMat Z X n ω *ᵥ (twoSLSEstimator Y₁ X Z n ω - β).ofLp := by
        ext a
        simp only [qZe_true, twoSLSResidual, structError, sampleCrossMat, Pi.sub_apply,
          Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, PiLp.sub_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        have hrw2 : (∑ b : Fin k, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * X i ω b) *
            (twoSLSEstimator Y₁ X Z n ω b - β b)) =
            ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (Z i ω a *
              ((∑ b : Fin k, twoSLSEstimator Y₁ X Z n ω b * X i ω b) -
                ∑ b : Fin k, β b * X i ω b)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrw2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hβ_diff]
      dsimp only [G_res_hat]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      congr 1
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hTres_eq : (T_res n ω).ofLp = G_res_hat n ω *ᵥ (S_Ze n ω).ofLp := by
      change Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω) = _
      rw [hqZehat_eq, ← Matrix.mulVec_smul]
      congr 1
      ext a
      have hsc : (∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω).ofLp a =
          ∑ i ∈ Finset.range n, structError Y₁ X β i ω * Z i ω a := by
        rw [euclideanSpace_sum_apply_c]; rfl
      simp only [qZe_true, S_Ze, Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, hsc,
        smul_eq_mul, ← mul_assoc, hsq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h0 : U_n n ω - WithLp.toLp 2 (H_hat n ω *ᵥ (S_Ze n ω).ofLp) = 0 := by
      ext a
      change (C_std *ᵥ (T_res n ω).ofLp) a - ((C_std * G_res_hat n ω) *ᵥ (S_Ze n ω).ofLp) a = 0
      rw [hTres_eq, Matrix.mulVec_mulVec, sub_self]
    simp [h0, hε.not_ge] at hω
  -- Compute H₀ * scoreCov * H₀ᵀ = M_Q!
  have hH₀_eq : H₀ = M_Q * C_std := by
    dsimp only [H₀, G_res₀, M_Q, P_Q, Q_std, C_std]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul]
    congr 1; congr 1
    rw [Matrix.transpose_mul, hQinvSqrt_symm, popCrossMat_transpose_c, hQZZ_inv_eq]
    simp only [Matrix.mul_assoc, QXZ]
  have hH₀_cov : H₀ * scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β * H₀ᵀ = M_Q := by
    rw [hH₀_eq, Matrix.transpose_mul, hMQ_symm]
    calc (M_Q * C_std) * scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β * (C_stdᵀ * M_Q)
        = M_Q * (C_std * scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β * C_stdᵀ) * M_Q := by
            simp only [Matrix.mul_assoc]
      _ = M_Q := by rw [hCstd_cov, Matrix.mul_one, hMQ_idem]
  have hMQ_psd : M_Q.PosSemidef := by
    rw [← hH₀_cov]
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      h.posDef_Ω.posSemidef.conjTranspose_mul_mul_same H₀ᵀ
  -- CLT for U_n →d N(0, M_Q), realized as L_MQ := matrixToEuclideanCLMRect M_Q on N(0, I_ℓ)!
  let L_MQ : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
    ProbabilityTheory.matrixToEuclideanCLMRect M_Q
  have hLMQ_law : HasLaw L_MQ (multivariateGaussian 0 M_Q) P_std := by
    refine ⟨L_MQ.continuous.measurable.aemeasurable, ?_⟩
    dsimp [P_std]
    rw [multivariateGaussian_map_clm L_MQ 0 Matrix.PosSemidef.one, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, Matrix.mul_one, hMQ_symm, hMQ_idem]
  have hUn_clt := clt_linear_slutsky_c h.posDef_Ω.posSemidef hSZe_clt hHhat_inm hHhat_aem
    hUn_aem hUn_rem hH₀_cov hLMQ_law
  -- Express sarganStatistic as U_n ⬝ᵥ (B_sargan_hat *ᵥ U_n) where B_sargan_hat →p I_ℓ!
  let B_sargan : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun n ω =>
    (σ2 / sigmaHatSq2SLS Y₁ X Z n ω) • (Qsqrt * (sampleCrossMat Z Z n ω)⁻¹ * Qsqrt)
  have hBsargan_inm : TendstoInMeasure P B_sargan atTop (fun _ => 1) := by
    have hrat : TendstoInMeasure P (fun n ω => σ2 / sigmaHatSq2SLS Y₁ X Z n ω) atTop (fun _ => 1) := by
      have hm := tendstoInMeasure_comp_continuousAt_const (h := fun s : ℝ => σ2 / s)
        (continuousAt_const.div continuousAt_id hσ2.ne') hσhat_inm
      rw [div_self hσ2.ne'] at hm
      exact hm
    have hmat : TendstoInMeasure P (fun n ω => Qsqrt * (sampleCrossMat Z Z n ω)⁻¹ * Qsqrt)
        atTop (fun _ => 1) := by
      have hm := tendstoInMeasure_matMul_const_c
        (tendstoInMeasure_matMul_const_c (tendstoInMeasure_const_c Qsqrt) hQZZ_inv_inm)
        (tendstoInMeasure_const_c Qsqrt)
      have h1_eq : Qsqrt * QZZ⁻¹ * Qsqrt = 1 := by
        rw [hQZZ_inv_eq]
        calc Qsqrt * (QinvSqrt * QinvSqrt) * Qsqrt
            = (Qsqrt * QinvSqrt) * (QinvSqrt * Qsqrt) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hmul_inv_Q, hinv_mul_Q, Matrix.mul_one]
      rwa [h1_eq] at hm
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 * p.2)
      (continuous_fst.mul continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hrat ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hmat) a b))
    rw [one_mul] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  let matToVec : Matrix (Fin ℓ) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin ℓ × Fin ℓ) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin ℓ × Fin ℓ) → Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hBvec_inm : TendstoInMeasure P (fun n ω => matToVec (B_sargan n ω)) atTop
      (fun _ => matToVec 1) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hBsargan_inm) p.1 p.2
  have hBvec_aem : ∀ n, AEMeasurable (fun ω => matToVec (B_sargan n ω)) P := fun n => by
    have hden : AEMeasurable (sigmaHatSq2SLS Y₁ X Z n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => (hres_aem n i).pow_const 2).const_mul _
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun p => ?_)
    simp only [B_sargan, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact (aemeasurable_const.div hden).mul
      (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (hZZinv_aem n d c).const_mul (Qsqrt p.1 d)).mul_const (Qsqrt c p.2))
  let qform : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin ℓ × Fin ℓ) → ℝ :=
    fun p => p.1.ofLp ⬝ᵥ ((vecToMat p.2) *ᵥ p.1.ofLp)
  have hqf_cont : Continuous qform := by
    simp only [qform, vecToMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) i).comp continuous_fst).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin ℓ × Fin ℓ => ℝ) (i, j)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) j).comp continuous_fst))
  have hqf_clt := hUn_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hqf_cont hBvec_inm hBvec_aem
  -- Pointwise identity sarganStatistic n ω = qform (U_n n ω, matToVec (B_sargan n ω)) for ALL n ≥ 1 (and n = 0)!
  have hS_eq_qf : ∀ n ω, sarganStatistic Y₁ X Z n ω = qform (U_n n ω, matToVec (B_sargan n ω)) := by
    intro n ω
    let qZe : Fin ℓ → ℝ :=
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Z i ω a * twoSLSResidual Y₁ X Z n i ω
    have hU_val : (U_n n ω).ofLp = (Real.sqrt (n : ℝ) * (Real.sqrt σ2)⁻¹) • (QinvSqrt *ᵥ qZe) := by
      change C_std *ᵥ (Real.sqrt (n : ℝ) • qZe) = _
      dsimp only [C_std]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_comm]
    have hBs : vecToMat (matToVec (B_sargan n ω)) = B_sargan n ω := by ext a b; rfl
    dsimp only [qform]
    rw [hBs, hU_val]
    dsimp only [B_sargan]
    rw [Matrix.smul_mulVec (σ2 / sigmaHatSq2SLS Y₁ X Z n ω),
      Matrix.mulVec_smul _ (Real.sqrt (n : ℝ) * (Real.sqrt σ2)⁻¹),
      smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hmat_id : (QinvSqrt *ᵥ qZe) ⬝ᵥ ((Qsqrt * (sampleCrossMat Z Z n ω)⁻¹ * Qsqrt) *ᵥ (QinvSqrt *ᵥ qZe)) =
        qZe ⬝ᵥ ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ qZe) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hmul_inv_Q, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hQsqrt_symm, Matrix.mulVec_mulVec, hmul_inv_Q, Matrix.one_mulVec]
    rw [hmat_id]
    unfold sarganStatistic
    dsimp only
    change ((n : ℝ) * (qZe ⬝ᵥ ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ qZe))) / sigmaHatSq2SLS Y₁ X Z n ω = _
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hsq_s : (Real.sqrt σ2)⁻¹ * ((Real.sqrt σ2)⁻¹ * σ2) = 1 := by
      field_simp [hσ_sqrt_pos.ne']
      exact (Real.sq_sqrt hσ2.le).symm
    calc ((n : ℝ) * (qZe ⬝ᵥ ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ qZe))) / sigmaHatSq2SLS Y₁ X Z n ω
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((Real.sqrt σ2)⁻¹ * ((Real.sqrt σ2)⁻¹ * σ2)) *
            (sigmaHatSq2SLS Y₁ X Z n ω)⁻¹ *
            (qZe ⬝ᵥ ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ qZe)) := by
              rw [hsq_n, hsq_s, mul_one, div_eq_mul_inv]; ring
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hS_clt0 := hqf_clt.congr (fun n => Eventually.of_forall fun ω => (hS_eq_qf n ω).symm)
    (Eventually.of_forall fun _ => rfl)
  -- Identify limit law qform (L_MQ z, matToVec 1) = ∑ i, ((M_Q *ᵥ z) i)^2 ~ chiSquared (ℓ - k)!
  have hlim_eq : (fun z : EuclideanSpace ℝ (Fin ℓ) => qform (L_MQ z, matToVec 1)) =
      fun z => ∑ i : Fin ℓ, ((M_Q *ᵥ z.ofLp) i) ^ 2 := by
    ext z
    have h1 : vecToMat (matToVec 1) = (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := by ext a b; rfl
    dsimp only [qform]
    rw [h1, Matrix.one_mulVec]
    simp only [L_MQ, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, dotProduct, sq]
  rw [hlim_eq] at hS_clt0
  have hν_pos : 0 < ℓ - k := Nat.sub_pos_of_lt hkℓ
  have hchi := hasLaw_norm_sq_symm_idempotent_central_c hν_pos hMQ_symm hMQ_idem hMQ_tr hZ_std_law
  dsimp only [id] at hchi
  have hmap_eq : P_std.map (fun z : EuclideanSpace ℝ (Fin ℓ) => ∑ i : Fin ℓ, ((M_Q *ᵥ z.ofLp) i) ^ 2) =
      P'.map Q_lim := by
    rw [hchi.map_eq, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_std.map (fun z : EuclideanSpace ℝ (Fin ℓ) => ∑ i : Fin ℓ, ((M_Q *ᵥ z.ofLp) i) ^ 2)) :=
    isProbabilityMeasure_map_of_aemeasurable hS_clt0.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hS_clt0.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_std.map (fun z : EuclideanSpace ℝ (Fin ℓ) => ∑ i : Fin ℓ, ((M_Q *ᵥ z.ofLp) i) ^ 2),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ :=
    Subtype.ext hmap_eq
  rw [← hpt]
  exact hS_clt0.tendsto

private lemma sarganStatistic_eq_sarganMat {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sarganStatistic Y₁ X Z n ω =
      sarganMat (Matrix.of fun (i : Fin n) a => X i.1 ω a)
        (Matrix.of fun (i : Fin n) b => Z i.1 ω b)
        (fun i : Fin n => Y₁ i.1 ω) := by
  have hn_pos : 0 < n := hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set X_n : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X i.1 ω a
  set Z_n : Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i b => Z i.1 ω b
  set Y_n : Fin n → ℝ := fun i => Y₁ i.1 ω
  have hZnZn : Z_nᵀ * Z_n = (n : ℝ) • sampleCrossMat Z Z n ω := by
    ext a b
    simp only [Z_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    exact Fin.sum_univ_eq_sum_range (fun m => Z m ω a * Z m ω b) n
  have hZnZn_inv : (Z_nᵀ * Z_n)⁻¹ = (n : ℝ)⁻¹ • (sampleCrossMat Z Z n ω)⁻¹ := by
    rw [hZnZn, Ch07.matrix_smul_inv hn0]
  have hXnZn : X_nᵀ * Z_n = (n : ℝ) • sampleCrossMat X Z n ω := by
    ext a b
    simp only [X_n, Z_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    exact Fin.sum_univ_eq_sum_range (fun m => X m ω a * Z m ω b) n
  have hZnXn : Z_nᵀ * X_n = (n : ℝ) • sampleCrossMat Z X n ω := by
    ext a b
    simp only [X_n, Z_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    exact Fin.sum_univ_eq_sum_range (fun m => Z m ω a * X m ω b) n
  have hZnY : Z_nᵀ *ᵥ Y_n = (n : ℝ) • (Ch07.sampleCross Z Y₁ n ω).ofLp := by
    ext a
    have hsc : (∑ m ∈ Finset.range n, Y₁ m ω • Z m ω).ofLp a =
        ∑ m ∈ Finset.range n, Y₁ m ω * Z m ω a := by
      rw [euclideanSpace_sum_apply_c]; rfl
    simp only [Z_n, Y_n, Ch07.sampleCross, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    exact (Fin.sum_univ_eq_sum_range (fun m => Z m ω a * Y₁ m ω) n).trans
      (Finset.sum_congr rfl fun m _ => mul_comm _ _)
  have hβ_eq : twoSLSMat X_n Z_n Y_n = (twoSLSEstimator Y₁ X Z n ω).ofLp := by
    unfold twoSLSMat twoSLSEstimator
    dsimp only
    have h1 : X_nᵀ * Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ * X_n =
        (n : ℝ) • (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) := by
      calc X_nᵀ * Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ * X_n
          = (X_nᵀ * Z_n) * (Z_nᵀ * Z_n)⁻¹ * (Z_nᵀ * X_n) := by simp only [Matrix.mul_assoc]
        _ = ((n : ℝ) • sampleCrossMat X Z n ω) * ((n : ℝ)⁻¹ • (sampleCrossMat Z Z n ω)⁻¹) *
              ((n : ℝ) • sampleCrossMat Z X n ω) := by rw [hXnZn, hZnZn_inv, hZnXn]
        _ = _ := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              congr 1
              field_simp
    have h2 : (X_nᵀ * Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) *ᵥ Y_n =
        (n : ℝ) • ((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ
          (Ch07.sampleCross Z Y₁ n ω).ofLp) := by
      rw [← Matrix.mulVec_mulVec, hZnY, hXnZn, hZnZn_inv,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul,
        Matrix.mulVec_smul]
    rw [h1, h2, Ch07.matrix_smul_inv hn0, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, inv_mul_cancel₀ hn0, one_smul, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  let e_hat : Fin n → ℝ := Y_n - X_n *ᵥ twoSLSMat X_n Z_n Y_n
  have he_eq : ∀ i : Fin n, e_hat i = twoSLSResidual Y₁ X Z n i.1 ω := by
    intro i
    dsimp only [e_hat, Y_n, X_n, twoSLSResidual]
    rw [hβ_eq]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  let qZe : Fin ℓ → ℝ :=
    (n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, fun a => Z m ω a * twoSLSResidual Y₁ X Z n m ω
  have hZehat : Z_nᵀ *ᵥ e_hat = (n : ℝ) • qZe := by
    ext a
    simp only [Z_n, qZe, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
      he_eq]
    exact Fin.sum_univ_eq_sum_range (fun m => Z m ω a * twoSLSResidual Y₁ X Z n m ω) n
  have hnum_eq : e_hat ⬝ᵥ (projMat Z_n *ᵥ e_hat) =
      (n : ℝ) * (qZe ⬝ᵥ ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ qZe)) := by
    dsimp only [projMat]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hZehat, hZnZn_inv,
      Matrix.smul_mulVec (n : ℝ)⁻¹, Matrix.mulVec_smul _ (n : ℝ),
      smul_smul (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ hn0, one_smul,
      smul_dotProduct (n : ℝ), smul_eq_mul]
  have hden_eq : (n : ℝ)⁻¹ * (e_hat ⬝ᵥ e_hat) = sigmaHatSq2SLS Y₁ X Z n ω := by
    simp only [sigmaHatSq2SLS, dotProduct, he_eq, ← sq]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun m => (twoSLSResidual Y₁ X Z n m ω) ^ 2) n
  unfold sarganMat sarganStatistic
  dsimp only
  rw [← hnum_eq, ← hden_eq]

/-- ECON Theorem 12.16.
Sargan Overidentification Test: under `Assumption12_2 P Y₁ X Z β`, overidentification `k < ℓ`,
`Measurable (Z 0)`, and conditional homoskedasticity `P[e_0² | σ(Z 0)] =ᵐ[P] σ2`:
1. `0 < σ2`, and for every `n ≥ 1`, `sarganStatistic Y₁ X Z n ω` equals the deterministic
   sample-matrix Sargan statistic `sarganMat`.
2. `sarganStatistic Y₁ X Z →d χ²_{ℓ - k}`.
3. For `c, α : ℝ` satisfying `α = 1 - cdf (chiSquared (ℓ - k)) c`,
   `P.real {ω | c < sarganStatistic Y₁ X Z n ω} → α` (asymptotic size `α`). -/
theorem theorem_12_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} (hkℓ : k < ℓ)
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {σ2 : ℝ} (hZ0_meas : Measurable (Z 0))
    (hhomo : P[fun ω => (structError Y₁ X β 0 ω) ^ 2 |
      MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] (fun _ => σ2)) :
    (0 < σ2 ∧ ∀ (n : ℕ), 1 ≤ n → ∀ ω : Ω,
      sarganStatistic Y₁ X Z n ω =
        sarganMat (Matrix.of fun (i : Fin n) a => X i.1 ω a)
          (Matrix.of fun (i : Fin n) b => Z i.1 ω b)
          (fun i : Fin n => Y₁ i.1 ω)) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Q_lim : Ω' → ℝ},
        HasLaw Q_lim (StatLean.MultipleTesting.chiSquared (ℓ - k)) P' →
        TendstoInDistribution (sarganStatistic Y₁ X Z) atTop Q_lim (fun _ => P) P') ∧
      (∀ {c α : ℝ},
        α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (ℓ - k)) c →
        Tendsto (fun n => P.real {ω | c < sarganStatistic Y₁ X Z n ω}) atTop (𝓝 α)) := by
  obtain ⟨hpop_var, hscore_eq, _⟩ := (theorem_12_2.{_, 0, 0} h).2.2.2.2 hZ0_meas hhomo
  have hℓ_pos : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le k) hkℓ
  have hσ2_pos : 0 < σ2 := by
    let v : Fin ℓ → ℝ := fun q => if q.1 = 0 then (1 : ℝ) else 0
    have hv_ne : v ≠ 0 := fun h0 =>
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrFun h0 (⟨0, hℓ_pos⟩ : Fin ℓ))
    have hp1 : 0 < v ⬝ᵥ (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β *ᵥ v) := by
      simpa [star_trivial] using h.posDef_Ω.dotProduct_mulVec_pos hv_ne
    have hp2 : 0 < v ⬝ᵥ (popCrossMat P (Z 0) (Z 0) *ᵥ v) := by
      simpa [star_trivial] using h.posDef_QZZ.dotProduct_mulVec_pos hv_ne
    rw [hscore_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hp1
    exact pos_of_mul_pos_left hp1 hp2.le
  refine ⟨⟨hσ2_pos, fun n hn ω => sarganStatistic_eq_sarganMat Y₁ X Z hn ω⟩,
    fun hQ => sargan_chiSq_of_scoreCov_eq hkℓ h hσ2_pos hscore_eq hpop_var hQ,
    fun {c α} hα => chiSq_tail_tendsto_of_clt (Nat.sub_pos_of_lt hkℓ)
      (fun hQ => sargan_chiSq_of_scoreCov_eq hkℓ h hσ2_pos hscore_eq hpop_var hQ) hα⟩

/-! ### Theorem 12.17 (Newey and C Subset Overidentification Tests) -/

/- Exact finite-sample algebraic equivalence `N = C*` (first claim of Theorem 12.17) whenever
`(Z' Z).PosDef` and `(X' P_a X).PosDef`. -/
private lemma neweyMat_eq_cStarMat {n k ℓ_a ℓ_b : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ)
    (Za : Matrix (Fin n) (Fin ℓ_a) ℝ) (Zb : Matrix (Fin n) (Fin ℓ_b) ℝ)
    (Y₁ : Fin n → ℝ)
    (hZZ : ((stackCols Za Zb)ᵀ * stackCols Za Zb).PosDef)
    (hXPaX : (Xᵀ * projMat Za * X).PosDef) :
    neweyMat X Za Zb Y₁ = cStarMat X Za Zb Y₁ ∧
      (let R := annihMat Za * Zb
       let X_hat := projMat (stackCols Za Zb) * X
       (Rᵀ * R - Rᵀ * X_hat * (X_hatᵀ * X_hat)⁻¹ * X_hatᵀ * R).PosDef) := by
  obtain ⟨hZa_pd, hR_pd, _, hP_decomp, hPa_PR, hPR_Pa⟩ := instrument_proj_decomp_c Za Zb hZZ
  obtain ⟨hPsym, hPidem, _, _, _, _⟩ := projMat_symm_idem_c hZZ
  obtain ⟨hPasym, hPaidem, _, _, _, _⟩ := projMat_symm_idem_c hZa_pd
  obtain ⟨hPRsym, hPRidem, hPR_R, _, _, _⟩ := projMat_symm_idem_c hR_pd
  set Z := stackCols Za Zb
  set P := projMat Z
  set Pa := projMat Za
  set Ma := annihMat Za
  set R := Ma * Zb
  set PR := projMat R
  set X_hat := P * X
  have hQrr_det : IsUnit (Rᵀ * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hR_pd.isUnit
  have hQrrinv_sym : ((Rᵀ * R)⁻¹)ᵀ = (Rᵀ * R)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hR_pd.inv.isHermitian
  have hXPaX_det : IsUnit (Xᵀ * Pa * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXPaX.isUnit
  have hXPaXinv_sym : ((Xᵀ * Pa * X)⁻¹)ᵀ = (Xᵀ * Pa * X)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hXPaX.inv.isHermitian
  -- P * R = R and P * PR = PR
  have hPa_R : Pa * R = 0 := by
    dsimp only [Pa, projMat]
    obtain ⟨_, _, hZaR_zero, _, _, _⟩ := instrument_proj_decomp_c Za Zb hZZ
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hZaR_zero, Matrix.mul_zero, Matrix.mul_zero]
  have hP_R : P * R = R := by
    rw [hP_decomp, Matrix.add_mul, hPa_R, hPR_R, zero_add]
  have hP_PR : P * PR = PR := by
    rw [hP_decomp, Matrix.add_mul, hPa_PR, hPRidem, zero_add]
  have hRT_Xhat : Rᵀ * X_hat = Rᵀ * X := by
    dsimp only [X_hat]
    calc Rᵀ * (P * X) = (Pᵀ * R)ᵀ * X := by
          rw [Matrix.transpose_mul Pᵀ R, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Rᵀ * X := by rw [hPsym, hP_R]
  -- X_hatᵀ * X_hat = Xᵀ * Pa * X + Uᵀ * (Rᵀ * R)⁻¹ * U where U = Rᵀ * X_hat
  set Q_rr := Rᵀ * R
  set U := Rᵀ * X_hat
  set M_xa := Xᵀ * Pa * X
  set M_x := X_hatᵀ * X_hat
  have hUT : Uᵀ = X_hatᵀ * R := by dsimp only [U]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMx_eq : M_x = Xᵀ * P * X := by
    dsimp only [M_x, X_hat]
    rw [Matrix.transpose_mul, hPsym]
    calc (Xᵀ * P) * (P * X) = Xᵀ * (P * P) * X := by simp only [Matrix.mul_assoc]
      _ = Xᵀ * P * X := by rw [hPidem]
  have hU_eq : U = Rᵀ * X := hRT_Xhat
  have hUT_eq : Uᵀ = Xᵀ * R := by
    rw [hU_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMx_decomp : M_x = M_xa + Uᵀ * Q_rr⁻¹ * U := by
    rw [hMx_eq, hP_decomp, Matrix.mul_add, Matrix.add_mul, hUT_eq, hU_eq]
    congr 1
    dsimp only [PR, projMat, Q_rr]
    simp only [Matrix.mul_assoc]
  have hUT_psd : (Uᵀ * Q_rr⁻¹ * U).PosSemidef := by
    have hp := hR_pd.inv.posSemidef.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial] at hp
  have hMx_pd : M_x.PosDef := by
    rw [hMx_decomp]; exact hXPaX.add_posSemidef hUT_psd
  have hMx_det : IsUnit M_x.det := (Matrix.isUnit_iff_isUnit_det _).mp hMx_pd.isUnit
  -- Woodbury inverse and strict PosDef of W_N := Q_rr - U * M_x⁻¹ * Uᵀ
  set W_N := Q_rr - U * M_x⁻¹ * Uᵀ
  let D_wood := U * M_xa⁻¹ * Uᵀ
  have hDwood_psd : D_wood.PosSemidef := by
    have hp := hXPaX.inv.posSemidef.conjTranspose_mul_mul_same Uᵀ
    simpa [D_wood, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hp
  have hQrrD_pd : (Q_rr + D_wood).PosDef := hR_pd.add_posSemidef hDwood_psd
  let W_cand := Q_rr⁻¹ * (Q_rr + D_wood) * Q_rr⁻¹
  have hWcand_pd : W_cand.PosDef := by
    have hinj : Function.Injective Q_rr⁻¹.mulVec :=
      Matrix.mulVec_injective_of_isUnit hR_pd.inv.isUnit
    have hp := hQrrD_pd.conjTranspose_mul_mul_same hinj
    simpa [W_cand, conjTranspose_eq_transpose_of_trivial, hQrrinv_sym] using hp
  have hWN_mul_cand : W_N * W_cand = 1 := by
    have hkey : M_x⁻¹ * Uᵀ * Q_rr⁻¹ * (Q_rr + D_wood) = M_xa⁻¹ * Uᵀ := by
      have h1 : Uᵀ * Q_rr⁻¹ * (Q_rr + D_wood) = M_x * M_xa⁻¹ * Uᵀ := by
        dsimp only [D_wood]
        rw [Matrix.mul_add, hMx_decomp, Matrix.add_mul, Matrix.add_mul]
        have ha1 : Uᵀ * Q_rr⁻¹ * Q_rr = Uᵀ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQrr_det, Matrix.mul_one]
        have ha2 : M_xa * M_xa⁻¹ * Uᵀ = Uᵀ := by
          rw [Matrix.mul_nonsing_inv _ hXPaX_det, Matrix.one_mul]
        rw [ha1, ha2]
        simp only [Matrix.mul_assoc]
      calc M_x⁻¹ * Uᵀ * Q_rr⁻¹ * (Q_rr + D_wood)
          = M_x⁻¹ * (Uᵀ * Q_rr⁻¹ * (Q_rr + D_wood)) := by simp only [Matrix.mul_assoc]
        _ = (M_x⁻¹ * M_x) * M_xa⁻¹ * Uᵀ := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = M_xa⁻¹ * Uᵀ := by rw [Matrix.nonsing_inv_mul _ hMx_det, Matrix.one_mul]
    dsimp only [W_N, W_cand]
    calc (Q_rr - U * M_x⁻¹ * Uᵀ) * (Q_rr⁻¹ * (Q_rr + D_wood) * Q_rr⁻¹)
        = ((Q_rr * Q_rr⁻¹) * (Q_rr + D_wood) - U * (M_x⁻¹ * Uᵀ * Q_rr⁻¹ * (Q_rr + D_wood))) *
            Q_rr⁻¹ := by
              simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Q_rr + D_wood - U * (M_xa⁻¹ * Uᵀ)) * Q_rr⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hQrr_det, Matrix.one_mul, hkey]
      _ = Q_rr * Q_rr⁻¹ := by dsimp only [D_wood]; simp only [Matrix.mul_assoc, add_sub_cancel_right]
      _ = 1 := Matrix.mul_nonsing_inv _ hQrr_det
  have hWN_inv : W_N⁻¹ = W_cand := Matrix.inv_eq_right_inv hWN_mul_cand
  have hWN_eq_inv : W_N = W_cand⁻¹ := by
    have hcand_det : IsUnit W_cand.det := (Matrix.isUnit_iff_isUnit_det _).mp hWcand_pd.isUnit
    calc W_N = W_N * (W_cand * W_cand⁻¹) := by rw [Matrix.mul_nonsing_inv _ hcand_det, Matrix.mul_one]
      _ = (W_N * W_cand) * W_cand⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = W_cand⁻¹ := by rw [hWN_mul_cand, Matrix.one_mul]
  have hWN_pd : W_N.PosDef := by rw [hWN_eq_inv]; exact hWcand_pd.inv
  have hWN_alt : W_N = Rᵀ * R - Rᵀ * X_hat * (X_hatᵀ * X_hat)⁻¹ * X_hatᵀ * R := by
    dsimp only [W_N]
    rw [hUT]
    simp only [Matrix.mul_assoc, Q_rr, U, M_x]
  refine ⟨?_, ?_⟩
  swap
  · rw [hWN_alt] at hWN_pd
    exact hWN_pd
  -- Expand W_cand = Q_rr⁻¹ + Q_rr⁻¹ * U * M_xa⁻¹ * Uᵀ * Q_rr⁻¹ and evaluate numerator!
  have hWcand_expand : W_cand = Q_rr⁻¹ + Q_rr⁻¹ * U * M_xa⁻¹ * Uᵀ * Q_rr⁻¹ := by
    dsimp only [W_cand, D_wood]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul _ hQrr_det, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  set β_hat := twoSLSMat X Z Y₁
  set e_hat := Y₁ - X *ᵥ β_hat
  set β_tilde := twoSLSMat X Za Y₁
  set e_tilde := Y₁ - X *ᵥ β_tilde
  -- 2SLS normal equation (Xᵀ * P) *ᵥ e_hat = 0
  have hXPe_zero : (Xᵀ * P) *ᵥ e_hat = 0 := by
    dsimp only [e_hat, β_hat, twoSLSMat]
    have hP1 : Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X = Xᵀ * P * X := by
      dsimp only [P, projMat]; simp only [Matrix.mul_assoc]
    have hP2 : Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ = Xᵀ * P := by
      dsimp only [P, projMat]; simp only [Matrix.mul_assoc]
    have hd : IsUnit (Xᵀ * P * X).det := by rwa [← hMx_eq]
    rw [hP1, hP2, Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hd, Matrix.one_mul, sub_self]
  have hXPRe_eq : (Xᵀ * PR) *ᵥ e_hat = -((Xᵀ * Pa) *ᵥ e_hat) := by
    have hsum : (Xᵀ * Pa) *ᵥ e_hat + (Xᵀ * PR) *ᵥ e_hat = 0 := by
      rw [← Matrix.add_mulVec, ← Matrix.mul_add, ← hP_decomp]
      exact hXPe_zero
    exact eq_neg_of_add_eq_zero_right hsum
  -- Evaluate Re ⬝ᵥ (W_N⁻¹ *ᵥ Re)
  set Re := Rᵀ *ᵥ e_hat
  have hnum_N : Re ⬝ᵥ (W_N⁻¹ *ᵥ Re) =
      e_hat ⬝ᵥ (PR *ᵥ e_hat) + ((Xᵀ * Pa) *ᵥ e_hat) ⬝ᵥ (M_xa⁻¹ *ᵥ ((Xᵀ * Pa) *ᵥ e_hat)) := by
    rw [hWN_inv, hWcand_expand, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · have hPR_eq : PR = R * (Q_rr⁻¹ * Rᵀ) := by
        dsimp only [PR, projMat, Q_rr]; rw [Matrix.mul_assoc]
      symm
      rw [hPR_eq, ← Matrix.mulVec_mulVec e_hat R (Q_rr⁻¹ * Rᵀ), Matrix.dotProduct_mulVec e_hat R,
        ← Matrix.mulVec_transpose R e_hat, ← Matrix.mulVec_mulVec e_hat Q_rr⁻¹ Rᵀ]
    · have hu_vec : (Uᵀ * Q_rr⁻¹) *ᵥ Re = -((Xᵀ * Pa) *ᵥ e_hat) := by
        dsimp only [Re, Q_rr]
        rw [hUT_eq, Matrix.mulVec_mulVec, ← hXPRe_eq]
        congr 1
        dsimp only [PR, projMat]
        simp only [Matrix.mul_assoc]
      have hterm2 : Re ⬝ᵥ ((Q_rr⁻¹ * U * M_xa⁻¹ * Uᵀ * Q_rr⁻¹) *ᵥ Re) =
          (((Uᵀ * Q_rr⁻¹) *ᵥ Re) ⬝ᵥ (M_xa⁻¹ *ᵥ ((Uᵀ * Q_rr⁻¹) *ᵥ Re))) := by
        have hassoc : Q_rr⁻¹ * U * M_xa⁻¹ * Uᵀ * Q_rr⁻¹ =
            (Q_rr⁻¹ * U) * (M_xa⁻¹ * (Uᵀ * Q_rr⁻¹)) := by simp only [Matrix.mul_assoc]
        have hvec : Re ᵥ* (Q_rr⁻¹ * U) = (Uᵀ * Q_rr⁻¹) *ᵥ Re := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, hQrrinv_sym]
        rw [hassoc, ← Matrix.mulVec_mulVec Re (Q_rr⁻¹ * U) (M_xa⁻¹ * (Uᵀ * Q_rr⁻¹)),
          Matrix.dotProduct_mulVec Re (Q_rr⁻¹ * U), hvec,
          ← Matrix.mulVec_mulVec Re M_xa⁻¹ (Uᵀ * Q_rr⁻¹)]
      rw [hterm2, hu_vec, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg]
  -- Evaluate e_tilde ⬝ᵥ (Pa *ᵥ e_tilde)
  have hY_split : Y₁ = X *ᵥ β_hat + e_hat := by
    dsimp only [e_hat]; abel
  have hβ_tilde_eq : β_tilde = β_hat + M_xa⁻¹ *ᵥ ((Xᵀ * Pa) *ᵥ e_hat) := by
    dsimp only [β_tilde, twoSLSMat]
    have h1 : Xᵀ * Za * (Zaᵀ * Za)⁻¹ * Zaᵀ * X = M_xa := by
      dsimp only [M_xa, Pa, projMat]; simp only [Matrix.mul_assoc]
    have h2 : Xᵀ * Za * (Zaᵀ * Za)⁻¹ * Zaᵀ = Xᵀ * Pa := by
      dsimp only [Pa, projMat]; simp only [Matrix.mul_assoc]
    rw [h1, h2, hY_split, Matrix.mulVec_add (Xᵀ * Pa), Matrix.mulVec_mulVec β_hat (Xᵀ * Pa) X,
      Matrix.mulVec_add M_xa⁻¹, Matrix.mulVec_mulVec β_hat M_xa⁻¹ (Xᵀ * Pa * X),
      Matrix.nonsing_inv_mul _ hXPaX_det, Matrix.one_mulVec]
  let d_a : Fin k → ℝ := M_xa⁻¹ *ᵥ ((Xᵀ * Pa) *ᵥ e_hat)
  have hetilde_eq : e_tilde = e_hat - X *ᵥ d_a := by
    dsimp only [e_tilde, d_a]
    rw [hY_split, hβ_tilde_eq, Matrix.mulVec_add]
    abel
  have hnum_tilde : e_tilde ⬝ᵥ (Pa *ᵥ e_tilde) =
      e_hat ⬝ᵥ (Pa *ᵥ e_hat) - ((Xᵀ * Pa) *ᵥ e_hat) ⬝ᵥ (M_xa⁻¹ *ᵥ ((Xᵀ * Pa) *ᵥ e_hat)) := by
    rw [hetilde_eq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hc1 : e_hat ⬝ᵥ (Pa *ᵥ (X *ᵥ d_a)) = ((Xᵀ * Pa) *ᵥ e_hat) ⬝ᵥ d_a := by
      rw [Matrix.dotProduct_mulVec e_hat Pa, Matrix.dotProduct_mulVec (e_hat ᵥ* Pa) X,
        ← Matrix.mulVec_transpose X, ← Matrix.mulVec_transpose Pa, hPasym,
        Matrix.mulVec_mulVec e_hat Xᵀ Pa]
    have hc2 : (X *ᵥ d_a) ⬝ᵥ (Pa *ᵥ e_hat) = ((Xᵀ * Pa) *ᵥ e_hat) ⬝ᵥ d_a := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec (Pa *ᵥ e_hat) X,
        ← Matrix.mulVec_transpose X, Matrix.mulVec_mulVec e_hat Xᵀ Pa]
    have hc3 : (X *ᵥ d_a) ⬝ᵥ (Pa *ᵥ (X *ᵥ d_a)) = ((Xᵀ * Pa) *ᵥ e_hat) ⬝ᵥ d_a := by
      have hM : (Xᵀ * Pa * X) *ᵥ d_a = (Xᵀ * Pa) *ᵥ e_hat := by
        change M_xa *ᵥ (M_xa⁻¹ *ᵥ ((Xᵀ * Pa) *ᵥ e_hat)) = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hXPaX_det, Matrix.one_mulVec]
      rw [Matrix.dotProduct_mulVec (X *ᵥ d_a) Pa, Matrix.dotProduct_mulVec ((X *ᵥ d_a) ᵥ* Pa) X,
        ← Matrix.mulVec_transpose X, ← Matrix.mulVec_transpose Pa, hPasym,
        Matrix.mulVec_mulVec (X *ᵥ d_a) Xᵀ Pa, Matrix.mulVec_mulVec d_a (Xᵀ * Pa) X, hM]
    rw [hc1, hc2, hc3]
    dsimp only [d_a]; ring
  have hP_quad : e_hat ⬝ᵥ (P *ᵥ e_hat) = e_hat ⬝ᵥ (Pa *ᵥ e_hat) + e_hat ⬝ᵥ (PR *ᵥ e_hat) := by
    rw [hP_decomp, Matrix.add_mulVec, dotProduct_add]
  have hnum_eq : Re ⬝ᵥ (W_N⁻¹ *ᵥ Re) = e_hat ⬝ᵥ (P *ᵥ e_hat) - e_tilde ⬝ᵥ (Pa *ᵥ e_tilde) := by
    rw [hnum_N, hP_quad, hnum_tilde]; ring
  rw [hWN_alt] at hnum_eq
  unfold neweyMat cStarMat
  exact congrArg (· / ((n : ℝ)⁻¹ * (e_hat ⬝ᵥ e_hat))) hnum_eq

private lemma aemeasurable_projMat_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {f : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hf : ∀ i j, AEMeasurable (fun ω => f ω i j) P) :
    ∀ i j, AEMeasurable (fun ω => projMat (f ω) i j) P := by
  have hgram : ∀ r s : Fin m, AEMeasurable (fun ω => ((f ω)ᵀ * f ω) r s) P := fun r s => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hf i r).mul (hf i s)
  have hinv : ∀ r s : Fin m, AEMeasurable (fun ω => ((f ω)ᵀ * f ω)⁻¹ r s) P :=
    fun r s => aemeasurable_matrix_inv_entry_c hgram r s
  intro i j
  simp only [projMat, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
    (Finset.aemeasurable_fun_sum Finset.univ fun s _ => (hf i s).mul (hinv s r)).mul (hf j r)

private lemma aemeasurable_neweyStatistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k ℓ_a ℓ_b : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Za : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a)} {Zb : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)}
    (hY : ∀ i, AEMeasurable (Y₁ i) P) (hX : ∀ i, AEMeasurable (X i) P)
    (hZa : ∀ i, AEMeasurable (Za i) P) (hZb : ∀ i, AEMeasurable (Zb i) P) (n : ℕ) :
    AEMeasurable (neweyStatistic Y₁ X Za Zb n) P := by
  let X_n : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i a => X i.1 ω a
  let Za_n : Ω → Matrix (Fin n) (Fin ℓ_a) ℝ := fun ω => Matrix.of fun i a => Za i.1 ω a
  let Zb_n : Ω → Matrix (Fin n) (Fin ℓ_b) ℝ := fun ω => Matrix.of fun i b => Zb i.1 ω b
  let Z_n : Ω → Matrix (Fin n) (Fin (ℓ_a + ℓ_b)) ℝ := fun ω => stackCols (Za_n ω) (Zb_n ω)
  have hXn : ∀ i a, AEMeasurable (fun ω => X_n ω i a) P :=
    fun i a => (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) a).measurable.comp_aemeasurable (hX i.1)
  have hZan : ∀ i a, AEMeasurable (fun ω => Za_n ω i a) P :=
    fun i a => (PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a).measurable.comp_aemeasurable (hZa i.1)
  have hZbn : ∀ i b, AEMeasurable (fun ω => Zb_n ω i b) P :=
    fun i b => (PiLp.continuous_apply 2 (fun _ : Fin ℓ_b => ℝ) b).measurable.comp_aemeasurable (hZb i.1)
  have hZn : ∀ i q, AEMeasurable (fun ω => Z_n ω i q) P := fun i q => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    cases s with
    | inl a =>
      have heq : (fun ω => Z_n ω i (finSumFinEquiv (Sum.inl a))) = fun ω => Za_n ω i a := by
        ext ω; exact stackCols_castAdd_c _ _ i a
      rw [heq]; exact hZan i a
    | inr b =>
      have heq : (fun ω => Z_n ω i (finSumFinEquiv (Sum.inr b))) = fun ω => Zb_n ω i b := by
        ext ω; exact stackCols_natAdd_c _ _ i b
      rw [heq]; exact hZbn i b
  have hPZ : ∀ i j, AEMeasurable (fun ω => projMat (Z_n ω) i j) P := aemeasurable_projMat_c hZn
  have hPa : ∀ i j, AEMeasurable (fun ω => projMat (Za_n ω) i j) P := aemeasurable_projMat_c hZan
  have hR : ∀ i b, AEMeasurable (fun ω => (annihMat (Za_n ω) * Zb_n ω) i b) P := fun i b => by
    simp only [annihMat, Matrix.mul_apply, Matrix.sub_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
      (aemeasurable_const.sub (hPa i j)).mul (hZbn j b)
  have hXhat : ∀ i a, AEMeasurable (fun ω => (projMat (Z_n ω) * X_n ω) i a) P := fun i a => by
    simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hPZ i j).mul (hXn j a)
  have hXhat_gram : ∀ a₁ a₂, AEMeasurable (fun ω =>
      ((projMat (Z_n ω) * X_n ω)ᵀ * (projMat (Z_n ω) * X_n ω)) a₁ a₂) P := fun a₁ a₂ => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hXhat i a₁).mul (hXhat i a₂)
  have hXhat_inv : ∀ a₁ a₂, AEMeasurable (fun ω =>
      ((projMat (Z_n ω) * X_n ω)ᵀ * (projMat (Z_n ω) * X_n ω))⁻¹ a₁ a₂) P :=
    fun a₁ a₂ => aemeasurable_matrix_inv_entry_c hXhat_gram a₁ a₂
  have hWN : ∀ b₁ b₂, AEMeasurable (fun ω =>
      let R := annihMat (Za_n ω) * Zb_n ω
      let Xh := projMat (Z_n ω) * X_n ω
      (Rᵀ * R - Rᵀ * Xh * (Xhᵀ * Xh)⁻¹ * Xhᵀ * R) b₁ b₂) P := fun b₁ b₂ => by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hR i b₁).mul (hR i b₂)).sub ?_
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun a₂ _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun a₁ _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
            (hR i b₁).mul (hXhat i a₁)).mul (hXhat_inv a₁ a₂)).mul (hXhat j a₂)).mul (hR j b₂)
  have hWN_inv : ∀ b₁ b₂, AEMeasurable (fun ω =>
      let R := annihMat (Za_n ω) * Zb_n ω
      let Xh := projMat (Z_n ω) * X_n ω
      (Rᵀ * R - Rᵀ * Xh * (Xhᵀ * Xh)⁻¹ * Xhᵀ * R)⁻¹ b₁ b₂) P :=
    fun b₁ b₂ => aemeasurable_matrix_inv_entry_c hWN b₁ b₂
  -- twoSLSMat X_n Z_n Y_n
  have hXPZX : ∀ a₁ a₂, AEMeasurable (fun ω =>
      ((X_n ω)ᵀ * Z_n ω * ((Z_n ω)ᵀ * Z_n ω)⁻¹ * (Z_n ω)ᵀ * X_n ω) a₁ a₂) P := fun a₁ a₂ => by
    have heq : ∀ ω, ((X_n ω)ᵀ * Z_n ω * ((Z_n ω)ᵀ * Z_n ω)⁻¹ * (Z_n ω)ᵀ * X_n ω) a₁ a₂ =
        ((X_n ω)ᵀ * projMat (Z_n ω) * X_n ω) a₁ a₂ := fun ω => by
      dsimp [projMat]; simp only [Matrix.mul_assoc]
    simp_rw [heq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hXn i a₁).mul (hPZ i j)).mul (hXn j a₂)
  have hXPZX_inv : ∀ a₁ a₂, AEMeasurable (fun ω =>
      ((X_n ω)ᵀ * Z_n ω * ((Z_n ω)ᵀ * Z_n ω)⁻¹ * (Z_n ω)ᵀ * X_n ω)⁻¹ a₁ a₂) P :=
    fun a₁ a₂ => aemeasurable_matrix_inv_entry_c hXPZX a₁ a₂
  have hβ : ∀ a, AEMeasurable (fun ω => twoSLSMat (X_n ω) (Z_n ω) (fun i => Y₁ i.1 ω) a) P := fun a => by
    have heq : ∀ ω, twoSLSMat (X_n ω) (Z_n ω) (fun i => Y₁ i.1 ω) a =
        ∑ a₂, ((X_n ω)ᵀ * Z_n ω * ((Z_n ω)ᵀ * Z_n ω)⁻¹ * (Z_n ω)ᵀ * X_n ω)⁻¹ a a₂ *
          ∑ i, (∑ j, X_n ω j a₂ * projMat (Z_n ω) j i) * Y₁ i.1 ω := fun ω => by
      unfold twoSLSMat projMat
      have ha : (X_n ω)ᵀ * Z_n ω * ((Z_n ω)ᵀ * Z_n ω)⁻¹ * (Z_n ω)ᵀ =
          (X_n ω)ᵀ * (Z_n ω * ((Z_n ω)ᵀ * Z_n ω)⁻¹ * (Z_n ω)ᵀ) := by simp only [Matrix.mul_assoc]
      rw [ha]; rfl
    simp_rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun a₂ _ =>
      (hXPZX_inv a a₂).mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
          (hXn j a₂).mul (hPZ j i)).mul (hY i.1))
  have hehat : ∀ i : Fin n, AEMeasurable (fun ω =>
      Y₁ i.1 ω - (X_n ω *ᵥ twoSLSMat (X_n ω) (Z_n ω) (fun m => Y₁ m.1 ω)) i) P := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact (hY i.1).sub (Finset.aemeasurable_fun_sum Finset.univ fun a _ => (hXn i a).mul (hβ a))
  have hRe : ∀ b, AEMeasurable (fun ω =>
      ((annihMat (Za_n ω) * Zb_n ω)ᵀ *ᵥ
        (fun i => Y₁ i.1 ω - (X_n ω *ᵥ twoSLSMat (X_n ω) (Z_n ω) (fun m => Y₁ m.1 ω)) i)) b) P :=
    fun b => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hR i b).mul (hehat i)
  unfold neweyStatistic neweyMat
  dsimp only
  refine (Finset.aemeasurable_fun_sum Finset.univ fun b₁ _ =>
    (hRe b₁).mul (Finset.aemeasurable_fun_sum Finset.univ fun b₂ _ =>
      (hWN_inv b₁ b₂).mul (hRe b₂))).div ?_
  exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    (hehat i).mul (hehat i)).const_mul _

/-- ECON Theorem 12.17.
Newey and Difference-in-Sargan (`C`) Subset Overidentification Tests:
1. Exact finite-sample algebraic identity `N = C*` (`neweyMat = cStarMat` and
   `(Rᵀ R - Rᵀ X̂ (X̂ᵀ X̂)⁻¹ X̂ᵀ R).PosDef` whenever `(Zᵀ Z).PosDef` and `(Xᵀ P_a X).PosDef`).
2. Under `Assumption12_2 P Y₁ X Z β` for partitioned instruments `Z = (Za, Zb)` with
   `0 < ℓ_b`, subset relevance `(popCrossMat P (Za 0) (X 0)).rank = k`, `Measurable (Z 0)`, and
   conditional homoskedasticity `P[e_0² | σ(Z 0)] =ᵐ[P] σ2`,
   (a) `neweyStatistic Y₁ X Za Zb →d χ²_{ℓ_b}`,
   (b) `cStatistic Y₁ X Za Zb - neweyStatistic Y₁ X Za Zb →p 0`,
   (c) `cStatistic Y₁ X Za Zb →d χ²_{ℓ_b}`, and
   (d) for `c, α : ℝ` with `α = 1 - cdf (chiSquared ℓ_b) c`, both tests `N > c` and `C > c` have
     asymptotic size `α`. -/
theorem theorem_12_17 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ_a ℓ_b : ℕ} (hℓb : 0 < ℓ_b)
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Za : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a)}
    {Zb : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)}
    {β : EuclideanSpace ℝ (Fin k)} :
    (∀ {n : ℕ} (X_m : Matrix (Fin n) (Fin k) ℝ)
      (Za_m : Matrix (Fin n) (Fin ℓ_a) ℝ) (Zb_m : Matrix (Fin n) (Fin ℓ_b) ℝ)
      (Y_m : Fin n → ℝ),
      ((stackCols Za_m Zb_m)ᵀ * stackCols Za_m Zb_m).PosDef →
      (X_mᵀ * projMat Za_m * X_m).PosDef →
      neweyMat X_m Za_m Zb_m Y_m = cStarMat X_m Za_m Zb_m Y_m ∧
        (let R_m := annihMat Za_m * Zb_m
         let X_hat_m := projMat (stackCols Za_m Zb_m) * X_m
         (R_mᵀ * R_m - R_mᵀ * X_hat_m * (X_hat_mᵀ * X_hat_m)⁻¹ * X_hat_mᵀ * R_m).PosDef)) ∧
    (∀ {σ2 : ℝ},
      let Z : ℕ → Ω → EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) := fun i ω =>
        WithLp.toLp 2 fun q =>
          if h : q.1 < ℓ_a then Za i ω ⟨q.1, h⟩ else Zb i ω ⟨q.1 - ℓ_a, by omega⟩
      Assumption12_2 P Y₁ X Z β →
      (popCrossMat P (Za 0) (X 0)).rank = k →
      Measurable (Z 0) →
      (P[fun ω => (structError Y₁ X β 0 ω) ^ 2 |
        MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] (fun _ => σ2)) →
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Q_lim : Ω' → ℝ},
        HasLaw Q_lim (StatLean.MultipleTesting.chiSquared ℓ_b) P' →
        TendstoInDistribution (neweyStatistic Y₁ X Za Zb) atTop Q_lim (fun _ => P) P' ∧
          TendstoInDistribution (cStatistic Y₁ X Za Zb) atTop Q_lim (fun _ => P) P') ∧
      TendstoInMeasure P
        (fun n ω => cStatistic Y₁ X Za Zb n ω - neweyStatistic Y₁ X Za Zb n ω)
        atTop (fun _ => 0) ∧
      (∀ {c α : ℝ},
        α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared ℓ_b) c →
        Tendsto (fun n => P.real {ω | c < neweyStatistic Y₁ X Za Zb n ω}) atTop (𝓝 α) ∧
          Tendsto (fun n => P.real {ω | c < cStatistic Y₁ X Za Zb n ω}) atTop (𝓝 α))) := by
  refine ⟨fun X_m Za_m Zb_m Y_m hZZ hXPaX => neweyMat_eq_cStarMat X_m Za_m Zb_m Y_m hZZ hXPaX, ?_⟩
  intro σ2 Z h hrank_a hZ0_meas hhomo
  have h1 := h.toAssumption12_1
  obtain ⟨hpop_var, hscore_eq, _⟩ := (theorem_12_2.{_, 0, 0} h).2.2.2.2 hZ0_meas hhomo
  have hℓ_pos : 0 < ℓ_a + ℓ_b := by omega
  have hσ2_pos : 0 < σ2 := by
    let v : Fin (ℓ_a + ℓ_b) → ℝ := fun q => if q.1 = 0 then (1 : ℝ) else 0
    have hv_ne : v ≠ 0 := fun h0 =>
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrFun h0 ⟨0, hℓ_pos⟩)
    have hp1 : 0 < v ⬝ᵥ (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β *ᵥ v) := by
      simpa [star_trivial] using h.posDef_Ω.dotProduct_mulVec_pos hv_ne
    have hp2 : 0 < v ⬝ᵥ (popCrossMat P (Z 0) (Z 0) *ᵥ v) := by
      simpa [star_trivial] using h.posDef_QZZ.dotProduct_mulVec_pos hv_ne
    rw [hscore_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hp1
    exact pos_of_mul_pos_left hp1 hp2.le
  -- 1. Extract MemLp 4 & MemLp 2 for Za and Zb from Z
  have hZa4 : MemLp (Za 0) 4 P := by
    rw [memLp_piLp_iff]
    intro a
    have heq : (fun ω => (Za 0 ω).ofLp a) = fun ω => (Z 0 ω).ofLp (Fin.castAdd ℓ_b a) := by
      ext ω; simp [Z, a.isLt]
    rw [heq]; exact h.memLp_Z.eval_piLp (Fin.castAdd ℓ_b a)
  have hZb4 : MemLp (Zb 0) 4 P := by
    rw [memLp_piLp_iff]
    intro b
    have heq : (fun ω => (Zb 0 ω).ofLp b) = fun ω => (Z 0 ω).ofLp (Fin.natAdd ℓ_a b) := by
      ext ω
      have hb : ¬ ((Fin.natAdd ℓ_a b).1 < ℓ_a) := by simp
      simp only [Z, hb, ↓reduceDIte]
      exact (congrArg (Zb 0 ω) (Fin.ext (by simp))).symm
    rw [heq]; exact h.memLp_Z.eval_piLp (Fin.natAdd ℓ_a b)
  have hZa2 : MemLp (Za 0) 2 P := hZa4.mono_exponent (by norm_num)
  have hZb2 : MemLp (Zb 0) 2 P := hZb4.mono_exponent (by norm_num)
  -- 2. Apply Result 12.17 to obtain Qaa.PosDef, Qbb_t.PosDef, M_a.PosDef, M = M_a + Δ_b!
  obtain ⟨⟨hQaa_pd, hQbb_t_pd, hZa_Zbt_zero, hMa_pd, _, hM_decomp, hM_pd⟩, _, _, _⟩ :=
    result_12_17_monotonicity_homoskedastic_2sls_asymptotic h1.memLp_X hZa2 hZb2
      h.posDef_QZZ hrank_a hσ2_pos
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set Qaa := popCrossMat P (Za 0) (Za 0)
  set Qba := popCrossMat P (Zb 0) (Za 0)
  set Qab := popCrossMat P (Za 0) (Zb 0)
  let Zb_tilde : Ω → EuclideanSpace ℝ (Fin ℓ_b) := fun ω =>
    WithLp.toLp 2 ((Zb 0 ω).ofLp - (Qba * Qaa⁻¹) *ᵥ (Za 0 ω).ofLp)
  set Qbb_t := popCrossMat P Zb_tilde Zb_tilde
  set QXb_t := popCrossMat P (X 0) Zb_tilde
  set QZb_tX := popCrossMat P Zb_tilde (X 0)
  set M_a := popCrossMat P (X 0) (Za 0) * Qaa⁻¹ * popCrossMat P (Za 0) (X 0)
  set M := QXZ * QZZ⁻¹ * QZX
  -- 3. Verify Assumption12_2 P Y₁ X Za β holds so Theorem 12.1 & 12.3 apply to Za!
  have hassm2_a : Assumption12_2 P Y₁ X Za β := by
    let projZa : EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) → EuclideanSpace ℝ (Fin ℓ_a) :=
      fun v => WithLp.toLp 2 fun a => v (Fin.castAdd ℓ_b a)
    have hpZa_cont : Continuous projZa :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
        PiLp.continuous_apply 2 (fun _ : Fin (ℓ_a + ℓ_b) => ℝ) (Fin.castAdd ℓ_b a))
    let map3 : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) →
        ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ_a) :=
      fun t => (t.1, t.2.1, projZa t.2.2)
    have hm3 : Measurable map3 :=
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (hpZa_cont.comp (continuous_snd.comp continuous_snd)))).measurable
    have hZ_to_Za : ∀ i ω, map3 (Y₁ i ω, X i ω, Z i ω) = (Y₁ i ω, X i ω, Za i ω) := fun i ω => by
      ext <;> simp [map3, projZa, Z]
    have hind_a : iIndepFun (fun i ω => (Y₁ i ω, X i ω, Za i ω)) P := by
      have hc := h.indep.comp (fun _ => map3) (fun _ => hm3)
      have hf : (fun i => map3 ∘ fun ω => (Y₁ i ω, X i ω, Z i ω)) =
          fun i ω => (Y₁ i ω, X i ω, Za i ω) := by ext i ω <;> simp [map3, projZa, Z]
      rwa [hf] at hc
    have hid_a : ∀ i, IdentDistrib (fun ω => (Y₁ i ω, X i ω, Za i ω))
        (fun ω => (Y₁ 0 ω, X 0 ω, Za 0 ω)) P P := fun i => by
      have hc := (h.ident i).comp hm3
      have hf1 : (map3 ∘ fun ω => (Y₁ i ω, X i ω, Z i ω)) = fun ω => (Y₁ i ω, X i ω, Za i ω) := by
        ext ω <;> simp [map3, projZa, Z]
      have hf0 : (map3 ∘ fun ω => (Y₁ 0 ω, X 0 ω, Z 0 ω)) = fun ω => (Y₁ 0 ω, X 0 ω, Za 0 ω) := by
        ext ω <;> simp [map3, projZa, Z]
      change IdentDistrib (map3 ∘ fun ω => (Y₁ i ω, X i ω, Z i ω))
        (map3 ∘ fun ω => (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P at hc
      rwa [hf1, hf0] at hc
    have hex_a : ∀ a : Fin ℓ_a, ∫ ω, Za 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫) ∂P = 0 := fun a => by
      have hz := h.exog (Fin.castAdd ℓ_b a)
      simpa [Z, a.isLt] using hz
    have hΩa_eq : scoreCov2SLS P (Y₁ 0) (X 0) (Za 0) β = σ2 • Qaa := by
      ext a₁ a₂
      have heq : scoreCov2SLS P (Y₁ 0) (X 0) (Za 0) β a₁ a₂ =
          scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β (Fin.castAdd ℓ_b a₁) (Fin.castAdd ℓ_b a₂) := by
        simp [scoreCov2SLS, Z, a₁.isLt, a₂.isLt]
      have hQeq : QZZ (Fin.castAdd ℓ_b a₁) (Fin.castAdd ℓ_b a₂) = Qaa a₁ a₂ := by
        simp [QZZ, Qaa, popCrossMat, Z, a₁.isLt, a₂.isLt]
      rw [heq, hscore_eq, Matrix.smul_apply, hQeq, Matrix.smul_apply]
    have hΩa_pd : (scoreCov2SLS P (Y₁ 0) (X 0) (Za 0) β).PosDef := by
      rw [hΩa_eq]; exact hQaa_pd.smul hσ2_pos
    exact ⟨hind_a, hid_a, h.memLp_Y₁, h.memLp_X, hZa4, hQaa_pd, hrank_a, hex_a, hΩa_pd⟩
  -- 4. Prove V₂ := Qbb_t - QZb_tX * M⁻¹ * QXb_t is strictly PosDef!
  set V₂ := Qbb_t - QZb_tX * M⁻¹ * QXb_t
  have hQbb_t_det : IsUnit Qbb_t.det := (Matrix.isUnit_iff_isUnit_det _).mp hQbb_t_pd.isUnit
  have hQbb_tinv_sym : (Qbb_t⁻¹)ᵀ = Qbb_t⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hQbb_t_pd.inv.isHermitian
  have hMa_det : IsUnit M_a.det := (Matrix.isUnit_iff_isUnit_det _).mp hMa_pd.isUnit
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hV₂_pd : V₂.PosDef := by
    let D₂ := QZb_tX * M_a⁻¹ * QXb_t
    have hD₂_psd : D₂.PosSemidef := by
      have hp := hMa_pd.inv.posSemidef.conjTranspose_mul_mul_same QXb_t
      rwa [conjTranspose_eq_transpose_of_trivial, popCrossMat_transpose_c] at hp
    have hQD₂_pd : (Qbb_t + D₂).PosDef := hQbb_t_pd.add_posSemidef hD₂_psd
    let W₂_cand := Qbb_t⁻¹ * (Qbb_t + D₂) * Qbb_t⁻¹
    have hW₂_pd : W₂_cand.PosDef := by
      have hinj : Function.Injective Qbb_t⁻¹.mulVec :=
        Matrix.mulVec_injective_of_isUnit hQbb_t_pd.inv.isUnit
      have hp := hQD₂_pd.conjTranspose_mul_mul_same hinj
      simpa [W₂_cand, conjTranspose_eq_transpose_of_trivial, hQbb_tinv_sym] using hp
    have hmul : V₂ * W₂_cand = 1 := by
      have hkey : M⁻¹ * QXb_t * Qbb_t⁻¹ * (Qbb_t + D₂) = M_a⁻¹ * QXb_t := by
        have h1' : QXb_t * Qbb_t⁻¹ * (Qbb_t + D₂) = M * M_a⁻¹ * QXb_t := by
          dsimp only [D₂]
          rw [Matrix.mul_add, hM_decomp, Matrix.add_mul, Matrix.add_mul]
          have ha1 : QXb_t * Qbb_t⁻¹ * Qbb_t = QXb_t := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQbb_t_det, Matrix.mul_one]
          have ha2 : M_a * M_a⁻¹ * QXb_t = QXb_t := by
            rw [Matrix.mul_nonsing_inv _ hMa_det, Matrix.one_mul]
          rw [ha1, ha2]; simp only [Matrix.mul_assoc]
        calc M⁻¹ * QXb_t * Qbb_t⁻¹ * (Qbb_t + D₂)
            = M⁻¹ * (QXb_t * Qbb_t⁻¹ * (Qbb_t + D₂)) := by simp only [Matrix.mul_assoc]
          _ = (M⁻¹ * M) * M_a⁻¹ * QXb_t := by rw [h1']; simp only [Matrix.mul_assoc]
          _ = M_a⁻¹ * QXb_t := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mul]
      dsimp only [V₂, W₂_cand]
      calc (Qbb_t - QZb_tX * M⁻¹ * QXb_t) * (Qbb_t⁻¹ * (Qbb_t + D₂) * Qbb_t⁻¹)
          = ((Qbb_t * Qbb_t⁻¹) * (Qbb_t + D₂) -
              QZb_tX * (M⁻¹ * QXb_t * Qbb_t⁻¹ * (Qbb_t + D₂))) * Qbb_t⁻¹ := by
                simp only [Matrix.sub_mul, Matrix.mul_assoc]
        _ = (Qbb_t + D₂ - QZb_tX * (M_a⁻¹ * QXb_t)) * Qbb_t⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hQbb_t_det, Matrix.one_mul, hkey]
        _ = Qbb_t * Qbb_t⁻¹ := by dsimp only [D₂]; simp only [Matrix.mul_assoc, add_sub_cancel_right]
        _ = 1 := Matrix.mul_nonsing_inv _ hQbb_t_det
    have hcand_det : IsUnit W₂_cand.det := (Matrix.isUnit_iff_isUnit_det _).mp hW₂_pd.isUnit
    have hV₂_eq : V₂ = W₂_cand⁻¹ := by
      calc V₂ = V₂ * (W₂_cand * W₂_cand⁻¹) := by rw [Matrix.mul_nonsing_inv _ hcand_det, Matrix.mul_one]
        _ = (V₂ * W₂_cand) * W₂_cand⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = W₂_cand⁻¹ := by rw [hmul, Matrix.one_mul]
    rw [hV₂_eq]; exact hW₂_pd.inv
  have hσV₂_pd : (σ2 • V₂).PosDef := hV₂_pd.smul hσ2_pos
  -- 5. Sample cross-moment WLLNs for Za, Zb, Z
  obtain ⟨_, hQZZ_inm, hQXZ_inm, hQZX_inm, _, _, hbread_inv_inm, _, _⟩ := theorem_12_1 h1
  obtain ⟨_, hQaa_inm, hQXa_inm, hQaX_inm, _, _, hMainv_inm, _, _⟩ :=
    theorem_12_1 hassm2_a.toAssumption12_1
  have hσhat_inm : TendstoInMeasure P (sigmaHatSq2SLS Y₁ X Z) atTop (fun _ => σ2) := by
    rw [← hpop_var]; exact (theorem_12_3 h).1
  have hσtilde_inm : TendstoInMeasure P (sigmaHatSq2SLS Y₁ X Za) atTop (fun _ => σ2) := by
    rw [← hpop_var]; exact (theorem_12_3 hassm2_a).1
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
  have hQaa_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Za Za n ω)⁻¹) atTop
      (fun _ => Qaa⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hQaa_pd) hQaa_inm
  have hQba_inm : TendstoInMeasure P (sampleCrossMat Zb Za) atTop (fun _ => Qba) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro b a
    have hsub := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQZZ_inm)
      (Fin.natAdd ℓ_a b) (Fin.castAdd ℓ_b a)
    have hZ_b : ∀ i ω, Z i ω (Fin.natAdd ℓ_a b) = Zb i ω b := fun i ω => by
      have hb : ¬ ((Fin.natAdd ℓ_a b).1 < ℓ_a) := by simp
      simp only [Z, hb, ↓reduceDIte]
      exact congrArg (Zb i ω) (Fin.ext (by simp))
    have hZ_a : ∀ i ω, Z i ω (Fin.castAdd ℓ_b a) = Za i ω a := fun i ω => by simp [Z, a.isLt]
    exact hsub.congr
      (fun n => Eventually.of_forall fun ω => by
        simp [sampleCrossMat, Matrix.sum_apply, hZ_b, hZ_a])
      (Eventually.of_forall fun _ => by simp [Qba, popCrossMat, hZ_b, hZ_a])
  -- 6. Build J_hat n ω and J₀ mapping Z to residualized Z̃_b!
  let J_hat : ℕ → Ω → Matrix (Fin ℓ_b) (Fin (ℓ_a + ℓ_b)) ℝ := fun n ω =>
    (Matrix.fromBlocks (-sampleCrossMat Zb Za n ω * (sampleCrossMat Za Za n ω)⁻¹) 1
      (0 : Matrix (Fin 0) (Fin ℓ_a) ℝ) (0 : Matrix (Fin 0) (Fin ℓ_b) ℝ)).submatrix
      Sum.inl finSumFinEquiv.symm
  let J₀ : Matrix (Fin ℓ_b) (Fin (ℓ_a + ℓ_b)) ℝ :=
    (Matrix.fromBlocks (-Qba * Qaa⁻¹) 1
      (0 : Matrix (Fin 0) (Fin ℓ_a) ℝ) (0 : Matrix (Fin 0) (Fin ℓ_b) ℝ)).submatrix
      Sum.inl finSumFinEquiv.symm
  have hJhat_inm : TendstoInMeasure P J_hat atTop (fun _ => J₀) := by
    have hleft : TendstoInMeasure P
        (fun n ω => -sampleCrossMat Zb Za n ω * (sampleCrossMat Za Za n ω)⁻¹)
        atTop (fun _ => -Qba * Qaa⁻¹) := by
      have hneg : TendstoInMeasure P (fun n ω => -sampleCrossMat Zb Za n ω) atTop (fun _ => -Qba) := by
        rw [Ch07.tendstoInMeasure_matrix_iff_entry]
        intro b a
        exact tendstoInMeasure_comp_continuousAt_const (h := Neg.neg) continuous_neg.continuousAt
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hQba_inm) b a)
      exact tendstoInMeasure_matMul_const_c hneg hQaa_inv_inm
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro b q
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    cases s with
    | inl a =>
      simpa [J_hat, J₀, finSumFinEquiv.symm_apply_apply] using
        (Ch07.tendstoInMeasure_matrix_iff_entry.mp hleft) b a
    | inr b' =>
      rw [tendstoInMeasure_iff_norm]; intro ε hε
      simp [J_hat, J₀, sub_self, hε.not_ge]
  -- Pointwise J₀ *ᵥ Z 0 ω = Zb_tilde ω, hence J₀ * QZZ * J₀ᵀ = Qbb_t and J₀ * QZX = QZb_tX!
  have hJ₀_Z : ∀ ω, J₀ *ᵥ (Z 0 ω).ofLp = (Zb_tilde ω).ofLp := by
    intro ω; ext b
    simp only [J₀, Zb_tilde, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.sub_apply]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [finSumFinEquiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_mul, Matrix.neg_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hZ_b : Z 0 ω (finSumFinEquiv (Sum.inr b)) = Zb 0 ω b := by
      change Z 0 ω (Fin.natAdd ℓ_a b) = Zb 0 ω b
      have hb : ¬ ((Fin.natAdd ℓ_a b).1 < ℓ_a) := by simp
      simp only [Z, hb, ↓reduceDIte]
      exact congrArg (Zb 0 ω) (Fin.ext (by simp))
    have hZ_a : ∀ a : Fin ℓ_a, Z 0 ω (finSumFinEquiv (Sum.inl a)) = Za 0 ω a := fun a => by
      change Z 0 ω (Fin.castAdd ℓ_b a) = Za 0 ω a; simp [Z, a.isLt]
    rw [hZ_b]
    have hs : (∑ a : Fin ℓ_a, -(Qba * Qaa⁻¹) b a * Z 0 ω (finSumFinEquiv (Sum.inl a))) =
        -∑ a : Fin ℓ_a, (Qba * Qaa⁻¹) b a * Za 0 ω a := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hZ_a a]; ring
    rw [hs]; ring
  have hJ₀_QZZ_J₀ : J₀ * QZZ * J₀ᵀ = Qbb_t := by
    ext b₁ b₂
    have hZ_coord : ∀ q, MemLp (fun ω => Z 0 ω q) 2 P := fun q => h1.memLp_Z.eval_piLp q
    have hint : ∀ q₁ q₂, Integrable (fun ω => (J₀ b₁ q₁ * J₀ b₂ q₂) * (Z 0 ω q₁ * Z 0 ω q₂)) P :=
      fun q₁ q₂ => ((hZ_coord q₁).integrable_mul (hZ_coord q₂)).const_mul _
    have hpt : (fun ω => Zb_tilde ω b₁ * Zb_tilde ω b₂) =
        fun ω => ∑ q₁, ∑ q₂, (J₀ b₁ q₁ * J₀ b₂ q₂) * (Z 0 ω q₁ * Z 0 ω q₂) := by
      ext ω
      have h1w := congrFun (hJ₀_Z ω) b₁
      have h2w := congrFun (hJ₀_Z ω) b₂
      change (Zb_tilde ω).ofLp b₁ * (Zb_tilde ω).ofLp b₂ = _
      rw [← h1w, ← h2w]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q₂ _ => by ring
    change (J₀ * QZZ * J₀ᵀ) b₁ b₂ = ∫ ω, Zb_tilde ω b₁ * Zb_tilde ω b₂ ∂P
    rw [hpt, integral_finsetSum Finset.univ fun q₁ _ =>
      integrable_finsetSum Finset.univ fun q₂ _ => hint q₁ q₂]
    simp only [QZZ, popCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun q₂ _ => hint q₁ q₂]
    exact Finset.sum_congr rfl fun q₂ _ => by rw [integral_const_mul]; ring
  have hJ₀_QZX : J₀ * QZX = QZb_tX := by
    ext b j
    have hZ_coord : ∀ q, MemLp (fun ω => Z 0 ω q) 2 P := fun q => h1.memLp_Z.eval_piLp q
    have hint : ∀ q, Integrable (fun ω => J₀ b q * (Z 0 ω q * X 0 ω j)) P :=
      fun q => ((hZ_coord q).integrable_mul (h1.memLp_X.eval_piLp j)).const_mul _
    have hpt : (fun ω => Zb_tilde ω b * X 0 ω j) =
        fun ω => ∑ q, J₀ b q * (Z 0 ω q * X 0 ω j) := by
      ext ω
      have hw := congrFun (hJ₀_Z ω) b
      change (Zb_tilde ω).ofLp b * X 0 ω j = _
      rw [← hw]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    change (J₀ * QZX) b j = ∫ ω, Zb_tilde ω b * X 0 ω j ∂P
    rw [hpt, integral_finsetSum Finset.univ fun q _ => hint q]
    simp only [QZX, popCrossMat, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun q _ => (integral_const_mul _ _).symm
  -- 7. Score linear map G_R_hat →p G_R₀ with G_R₀ * Ω * G_R₀ᵀ = σ2 • V₂!
  let M_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
  let M_a_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => sampleCrossMat X Za n ω * (sampleCrossMat Za Za n ω)⁻¹ * sampleCrossMat Za X n ω
  let G_R_hat : ℕ → Ω → Matrix (Fin ℓ_b) (Fin (ℓ_a + ℓ_b)) ℝ := fun n ω =>
    J_hat n ω - (J_hat n ω * sampleCrossMat Z X n ω) * (M_hat n ω)⁻¹ *
      sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹
  let G_R₀ : Matrix (Fin ℓ_b) (Fin (ℓ_a + ℓ_b)) ℝ :=
    J₀ - (J₀ * QZX) * M⁻¹ * QXZ * QZZ⁻¹
  have hGRhat_inm : TendstoInMeasure P G_R_hat atTop (fun _ => G_R₀) := by
    have hprod := tendstoInMeasure_matMul_const_c
      (tendstoInMeasure_matMul_const_c
        (tendstoInMeasure_matMul_const_c
          (tendstoInMeasure_matMul_const_c hJhat_inm hQZX_inm) hbread_inv_inm) hQXZ_inm)
      hQZZ_inv_inm
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro b q
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const
        ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hJhat_inm) b q)
        ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hprod) b q))
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hGR₀_cov : G_R₀ * scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β * G_R₀ᵀ = σ2 • V₂ := by
    rw [hscore_eq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_QZZ.isUnit
    have hQZZinv_sym : (QZZ⁻¹)ᵀ = QZZ⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact h.posDef_QZZ.inv.isHermitian
    have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hM_pd.inv.isHermitian
    have hJ₀T_QXZ : QXZ * J₀ᵀ = QXb_t := by
      have ht := congrArg Matrix.transpose hJ₀_QZX
      rwa [Matrix.transpose_mul, popCrossMat_transpose_c, popCrossMat_transpose_c] at ht
    dsimp only [G_R₀]
    rw [hJ₀_QZX]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    have hT_sub : (QZb_tX * M⁻¹ * QXZ * QZZ⁻¹)ᵀ = QZZ⁻¹ * QZX * M⁻¹ * QXb_t := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        hQZZinv_sym, popCrossMat_transpose_c, hMinv_sym, popCrossMat_transpose_c]
      simp only [Matrix.mul_assoc]
      rfl
    rw [hT_sub, hJ₀_QZZ_J₀]
    have ht1 : J₀ * QZZ * (QZZ⁻¹ * QZX * M⁻¹ * QXb_t) = QZb_tX * M⁻¹ * QXb_t := by
      calc J₀ * QZZ * (QZZ⁻¹ * QZX * M⁻¹ * QXb_t)
          = J₀ * (QZZ * QZZ⁻¹) * QZX * M⁻¹ * QXb_t := by simp only [Matrix.mul_assoc]
        _ = QZb_tX * M⁻¹ * QXb_t := by
              rw [Matrix.mul_nonsing_inv _ hQZZ_det, Matrix.mul_one, hJ₀_QZX]
    have ht2 : (QZb_tX * M⁻¹ * QXZ * QZZ⁻¹) * QZZ * J₀ᵀ = QZb_tX * M⁻¹ * QXb_t := by
      calc (QZb_tX * M⁻¹ * QXZ * QZZ⁻¹) * QZZ * J₀ᵀ
          = QZb_tX * M⁻¹ * QXZ * (QZZ⁻¹ * QZZ) * J₀ᵀ := by simp only [Matrix.mul_assoc]
        _ = QZb_tX * M⁻¹ * (QXZ * J₀ᵀ) := by
              rw [Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.mul_one, Matrix.mul_assoc,
                Matrix.mul_assoc]
        _ = QZb_tX * M⁻¹ * QXb_t := by rw [hJ₀T_QXZ]
    have ht3 : (QZb_tX * M⁻¹ * QXZ * QZZ⁻¹) * QZZ * (QZZ⁻¹ * QZX * M⁻¹ * QXb_t) =
        QZb_tX * M⁻¹ * QXb_t := by
      calc (QZb_tX * M⁻¹ * QXZ * QZZ⁻¹) * QZZ * (QZZ⁻¹ * QZX * M⁻¹ * QXb_t)
          = QZb_tX * M⁻¹ * QXZ * (QZZ⁻¹ * QZZ) * QZZ⁻¹ * QZX * M⁻¹ * QXb_t := by
              simp only [Matrix.mul_assoc]
        _ = QZb_tX * (M⁻¹ * M) * M⁻¹ * QXb_t := by
              rw [Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.mul_one]
              dsimp [M]; simp only [Matrix.mul_assoc]
        _ = QZb_tX * M⁻¹ * QXb_t := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_one]
    rw [ht1, ht2, ht3]
    dsimp [V₂]; abel
  -- 8. Define Z_R := G_R_hat *ᵥ S_Ze and V_hat_N →p σ2 • V₂!
  let S_Ze : ℕ → Ω → EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω
  let P_sc : Measure (EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b))) :=
    multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β)
  have hSZe_clt : TendstoInDistribution S_Ze atTop id (fun _ => P) P_sc :=
    (theorem_12_2.{_, _, 0} h).2.2.1 ⟨aemeasurable_id, Measure.map_id⟩
  let Z_R : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b) :=
    fun n ω => WithLp.toLp 2 (G_R_hat n ω *ᵥ (S_Ze n ω).ofLp)
  let V_hat_N : ℕ → Ω → Matrix (Fin ℓ_b) (Fin ℓ_b) ℝ := fun n ω =>
    sigmaHatSq2SLS Y₁ X Z n ω •
      (J_hat n ω * sampleCrossMat Z Z n ω * (J_hat n ω)ᵀ -
        (J_hat n ω * sampleCrossMat Z X n ω) * (M_hat n ω)⁻¹ *
          (sampleCrossMat X Z n ω * (J_hat n ω)ᵀ))
  have hVhatN_inm : TendstoInMeasure P V_hat_N atTop (fun _ => σ2 • V₂) := by
    have h1_m := tendstoInMeasure_matMul_const_c
      (tendstoInMeasure_matMul_const_c hJhat_inm hQZZ_inm)
      (tendstoInMeasure_matTranspose_const_c hJhat_inm)
    have h2_m := tendstoInMeasure_matMul_const_c
      (tendstoInMeasure_matMul_const_c
        (tendstoInMeasure_matMul_const_c hJhat_inm hQZX_inm) hbread_inv_inm)
      (tendstoInMeasure_matMul_const_c hQXZ_inm (tendstoInMeasure_matTranspose_const_c hJhat_inm))
    have hJ₀T_QXZ : QXZ * J₀ᵀ = QXb_t := by
      have ht := congrArg Matrix.transpose hJ₀_QZX
      rwa [Matrix.transpose_mul, popCrossMat_transpose_c, popCrossMat_transpose_c] at ht
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro b₁ b₂
    let fn : ℝ × (ℝ × ℝ) → ℝ := fun p => p.1 * (p.2.1 - p.2.2)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fn)
      (continuous_fst.mul ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd))).continuousAt
      (tendstoInMeasure_prodMk_const hσhat_inm
        (tendstoInMeasure_prodMk_const
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp h1_m) b₁ b₂)
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp h2_m) b₁ b₂)))
    have hval : fn (σ2, ((J₀ * QZZ * J₀ᵀ) b₁ b₂, ((J₀ * QZX) * M⁻¹ * (QXZ * J₀ᵀ)) b₁ b₂)) =
        (σ2 • V₂) b₁ b₂ := by
      rw [hJ₀_QZZ_J₀, hJ₀_QZX, hJ₀T_QXZ]
      simp [fn, V₂, Matrix.mul_assoc]
    rw [hval] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- Measurability of J_hat, G_R_hat, Z_R, V_hat_N, neweyStatistic
  have hY_aem : ∀ i, AEMeasurable (Y₁ i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hZa_aem : ∀ i, AEMeasurable (Za i) P := fun i =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => by
      have heq : (fun ω => Za i ω a) = fun ω => Z i ω (Fin.castAdd ℓ_b a) := by
        ext ω; simp [Z, a.isLt]
      rw [heq]
      exact (PiLp.continuous_apply 2 (fun _ : Fin (ℓ_a + ℓ_b) => ℝ) (Fin.castAdd ℓ_b a)).measurable.comp_aemeasurable
        (hZ_aem i))
  have hZb_aem : ∀ i, AEMeasurable (Zb i) P := fun i =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun b => by
      have heq : (fun ω => Zb i ω b) = fun ω => Z i ω (Fin.natAdd ℓ_a b) := by
        ext ω
        have hb : ¬ ((Fin.natAdd ℓ_a b).1 < ℓ_a) := by simp
        simp only [Z, hb, ↓reduceDIte]
        exact (congrArg (Zb i ω) (Fin.ext (by simp))).symm
      rw [heq]
      exact (PiLp.continuous_apply 2 (fun _ : Fin (ℓ_a + ℓ_b) => ℝ) (Fin.natAdd ℓ_a b)).measurable.comp_aemeasurable
        (hZ_aem i))
  have hZZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hZ_aem hZ_aem n r s
  have hXZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat X Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hX_aem hZ_aem n r s
  have hZX_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z X n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hZ_aem hX_aem n r s
  have hZZinv_aem : ∀ n r s, AEMeasurable (fun ω => (sampleCrossMat Z Z n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_c (hZZ_aem n) r s
  have hMhat_aem : ∀ n r s, AEMeasurable (fun ω => M_hat n ω r s) P := fun n r s => by
    simp only [M_hat, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hXZ_aem n r d).mul (hZZinv_aem n d c)).mul (hZX_aem n c s)
  have hMinv_aem : ∀ n r s, AEMeasurable (fun ω => (M_hat n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_c (hMhat_aem n) r s
  have haa_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Za Za n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hZa_aem hZa_aem n r s
  have haainv_aem : ∀ n r s, AEMeasurable (fun ω => (sampleCrossMat Za Za n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_c (haa_aem n) r s
  have hba_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Zb Za n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_c hZb_aem hZa_aem n r s
  have hJhat_aem : ∀ n b q, AEMeasurable (fun ω => J_hat n ω b q) P := fun n b q => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    simp only [J_hat, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply]
    cases s with
    | inl a =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
      exact (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hba_aem n b d).mul (haainv_aem n d a)).neg
    | inr _ => exact aemeasurable_const
  have hGRhat_aem : ∀ n b q, AEMeasurable (fun ω => G_R_hat n ω b q) P := fun n b q => by
    simp only [G_R_hat, Matrix.sub_apply, Matrix.mul_apply]
    refine (hJhat_aem n b q).sub ?_
    exact Finset.aemeasurable_fun_sum Finset.univ fun c₁ _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun c₂ _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun c₃ _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun c₄ _ =>
            (hJhat_aem n b c₄).mul (hZX_aem n c₄ c₃)).mul
            (hMinv_aem n c₃ c₂)).mul (hXZ_aem n c₂ c₁)).mul (hZZinv_aem n c₁ q)
  have hZR_aem : ∀ n, AEMeasurable (Z_R n) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun b => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.aemeasurable_fun_sum Finset.univ fun q _ =>
        (hGRhat_aem n b q).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (ℓ_a + ℓ_b) => ℝ) q).measurable.comp_aemeasurable
            (hSZe_clt.forall_aemeasurable n)))
  have hZR_clt : TendstoInDistribution Z_R atTop (id : EuclideanSpace ℝ (Fin ℓ_b) → _)
      (fun _ => P) (multivariateGaussian 0 (σ2 • V₂)) :=
    clt_linear_slutsky_c h.posDef_Ω.posSemidef hSZe_clt hGRhat_inm hGRhat_aem hZR_aem
      (by
        have hz : (fun n ω => Z_R n ω - WithLp.toLp 2 (G_R_hat n ω *ᵥ (S_Ze n ω).ofLp)) =
            fun _ _ => 0 := by ext n ω b; simp [Z_R]
        rw [hz, tendstoInMeasure_iff_norm]; intro ε hε; simp [sub_self, hε.not_ge])
      hGR₀_cov ⟨aemeasurable_id, Measure.map_id⟩
  have h2sls_aem : ∀ n d, AEMeasurable (fun ω => twoSLSEstimator Y₁ X Z n ω d) P := fun n d => by
    have hZY_a : AEMeasurable (Ch07.sampleCross Z Y₁ n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
    simp only [twoSLSEstimator, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
          (hMinv_aem n d r).mul (hXZ_aem n r c)).mul (hZZinv_aem n c a)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (ℓ_a + ℓ_b) => ℝ) a).measurable.comp_aemeasurable hZY_a)
  have hσhat_aem : ∀ n, AEMeasurable (sigmaHatSq2SLS Y₁ X Z n) P := fun n => by
    refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
    refine ((hY_aem i).sub ?_).pow_const 2
    have heq : (fun ω => ⟪X i ω, twoSLSEstimator Y₁ X Z n ω⟫) =
        fun ω => ∑ d : Fin k, twoSLSEstimator Y₁ X Z n ω d * X i ω d := by
      ext ω; simp [PiLp.inner_apply]
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
      (h2sls_aem n d).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) d).measurable.comp_aemeasurable (hX_aem i))
  have hVhatN_aem : ∀ n b₁ b₂, AEMeasurable (fun ω => V_hat_N n ω b₁ b₂) P := fun n b₁ b₂ => by
    simp only [V_hat_N, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    refine (hσhat_aem n).mul (AEMeasurable.sub ?_ ?_)
    · exact Finset.aemeasurable_fun_sum Finset.univ fun q₂ _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun q₁ _ =>
          (hJhat_aem n b₁ q₁).mul (hZZ_aem n q₁ q₂)).mul (hJhat_aem n b₂ q₂)
    · exact Finset.aemeasurable_fun_sum Finset.univ fun d₂ _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun d₁ _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun q₁ _ =>
            (hJhat_aem n b₁ q₁).mul (hZX_aem n q₁ d₁)).mul (hMinv_aem n d₁ d₂)).mul
          (Finset.aemeasurable_fun_sum Finset.univ fun q₂ _ =>
            (hXZ_aem n d₂ q₂).mul (hJhat_aem n b₂ q₂))
  have hN_aem : ∀ n, AEMeasurable (neweyStatistic Y₁ X Za Zb n) P :=
    fun n => aemeasurable_neweyStatistic hY_aem hX_aem hZa_aem hZb_aem n
  -- 9. Exact sample agreement on {n ≥ 1, Q̂_{ZZ}.PosDef, M̂_a.PosDef} between:
  --    (i) neweyStatistic and Z_R ⬝ᵥ (V_hat_N⁻¹ *ᵥ Z_R), AND
  --    (ii) neweyStatistic and cStarStatistic!
  obtain ⟨δ_Z, hδZ_pos, hδZ_pd⟩ := exists_pos_forall_posDef_of_symm h.posDef_QZZ
  obtain ⟨δ_Ma, hδMa_pos, hδMa_pd⟩ := exists_pos_forall_posDef_of_symm hMa_pd
  have hMahat_inm : TendstoInMeasure P M_a_hat atTop (fun _ => M_a) :=
    tendstoInMeasure_matMul_const_c (tendstoInMeasure_matMul_const_c hQXa_inm hQaa_inv_inm) hQaX_inm
  have hgood_algebra : ∀ (n : ℕ), 1 ≤ n → ∀ ω : Ω,
      (sampleCrossMat Z Z n ω).PosDef → (M_a_hat n ω).PosDef →
      neweyStatistic Y₁ X Za Zb n ω = cStarStatistic Y₁ X Za Zb n ω ∧
        neweyStatistic Y₁ X Za Zb n ω = (Z_R n ω).ofLp ⬝ᵥ ((V_hat_N n ω)⁻¹ *ᵥ (Z_R n ω).ofLp) := by
    intro n hn ω hZZ_pd hMa_hat_pd
    have hn_pos : 0 < n := hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    set X_n : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X i.1 ω a
    set Za_n : Matrix (Fin n) (Fin ℓ_a) ℝ := Matrix.of fun i a => Za i.1 ω a
    set Zb_n : Matrix (Fin n) (Fin ℓ_b) ℝ := Matrix.of fun i b => Zb i.1 ω b
    set Z_n : Matrix (Fin n) (Fin (ℓ_a + ℓ_b)) ℝ := stackCols Za_n Zb_n
    set Y_n : Fin n → ℝ := fun i => Y₁ i.1 ω
    have hZn_entry : ∀ (i : Fin n) (q : Fin (ℓ_a + ℓ_b)), Z_n i q = Z i.1 ω q := by
      intro i q
      by_cases hq : q.1 < ℓ_a <;> simp [Z_n, stackCols, Za_n, Zb_n, Z, hq]
    have hZnZn : Z_nᵀ * Z_n = (n : ℝ) • sampleCrossMat Z Z n ω := by
      ext q₁ q₂
      simp only [hZn_entry, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact Fin.sum_univ_eq_sum_range (fun m => Z m ω q₁ * Z m ω q₂) n
    have hZnZn_pd : (Z_nᵀ * Z_n).PosDef := by
      rw [hZnZn]; exact hZZ_pd.smul (Nat.cast_pos.mpr hn_pos)
    have hZanZan : Za_nᵀ * Za_n = (n : ℝ) • sampleCrossMat Za Za n ω := by
      ext a₁ a₂
      simp only [Za_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact Fin.sum_univ_eq_sum_range (fun m => Za m ω a₁ * Za m ω a₂) n
    have hXnZan : X_nᵀ * Za_n = (n : ℝ) • sampleCrossMat X Za n ω := by
      ext d a
      simp only [X_n, Za_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact Fin.sum_univ_eq_sum_range (fun m => X m ω d * Za m ω a) n
    have hZanXn : Za_nᵀ * X_n = (n : ℝ) • sampleCrossMat Za X n ω := by
      ext a d
      simp only [X_n, Za_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact Fin.sum_univ_eq_sum_range (fun m => Za m ω a * X m ω d) n
    have hXPaX_eq : X_nᵀ * projMat Za_n * X_n = (n : ℝ) • M_a_hat n ω := by
      dsimp only [projMat, M_a_hat]
      have ha : X_nᵀ * (Za_n * (Za_nᵀ * Za_n)⁻¹ * Za_nᵀ) * X_n =
          (X_nᵀ * Za_n) * (Za_nᵀ * Za_n)⁻¹ * (Za_nᵀ * X_n) := by simp only [Matrix.mul_assoc]
      rw [ha, hXnZan, hZanZan, Ch07.matrix_smul_inv hn0, hZanXn, smul_inv_smul_mul_c hn0]
    have hXPaX_pd : (X_nᵀ * projMat Za_n * X_n).PosDef := by
      rw [hXPaX_eq]; exact hMa_hat_pd.smul (Nat.cast_pos.mpr hn_pos)
    have hNCstar := (neweyMat_eq_cStarMat X_n Za_n Zb_n Y_n hZnZn_pd hXPaX_pd).1
    refine ⟨hNCstar, ?_⟩
    -- Relate R_n = Z_n * (J_hat n ω)ᵀ, R_nᵀ * R_n, R_nᵀ * X̂_n, X̂_nᵀ * X̂_n, R_nᵀ *ᵥ ê_n!
    obtain ⟨hZan_pd, _, _, hPZ_decomp, hPa_PR, _⟩ := instrument_proj_decomp_c Za_n Zb_n hZnZn_pd
    obtain ⟨hPZsym, hPZidem, _, _, _, _⟩ := projMat_symm_idem_c hZnZn_pd
    obtain ⟨_, _, hPR_R, _, _, _⟩ := projMat_symm_idem_c
      (instrument_proj_decomp_c Za_n Zb_n hZnZn_pd).2.1
    set R_n := annihMat Za_n * Zb_n
    set X_hat_n := projMat Z_n * X_n
    have hZanZbn : Za_nᵀ * Zb_n = (n : ℝ) • sampleCrossMat Za Zb n ω := by
      ext a b
      simp only [Za_n, Zb_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact Fin.sum_univ_eq_sum_range (fun m => Za m ω a * Zb m ω b) n
    have hRn_eq : R_n = Z_n * (J_hat n ω)ᵀ := by
      ext i b
      simp only [J_hat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [finSumFinEquiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hb_col : Z_n i (finSumFinEquiv (Sum.inr b)) = Zb_n i b := stackCols_natAdd_c _ _ i b
      have ha_col : ∀ a, Z_n i (finSumFinEquiv (Sum.inl a)) = Za_n i a :=
        fun a => stackCols_castAdd_c _ _ i a
      rw [hb_col]
      have haainv_sym : ((sampleCrossMat Za Za n ω)⁻¹)ᵀ = (sampleCrossMat Za Za n ω)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, sampleCrossMat_transpose_c]
      have hblock_T : (-sampleCrossMat Zb Za n ω * (sampleCrossMat Za Za n ω)⁻¹)ᵀ =
          -(sampleCrossMat Za Za n ω)⁻¹ * sampleCrossMat Za Zb n ω := by
        rw [Matrix.transpose_mul, Matrix.transpose_neg, haainv_sym, sampleCrossMat_transpose_c,
          Matrix.mul_neg, Matrix.neg_mul]
      have h1_sum : (∑ a : Fin ℓ_a, Z_n i (finSumFinEquiv (Sum.inl a)) *
          (-sampleCrossMat Zb Za n ω * (sampleCrossMat Za Za n ω)⁻¹) b a) =
          -(Za_n * ((sampleCrossMat Za Za n ω)⁻¹ * sampleCrossMat Za Zb n ω)) i b := by
        have hbt : ∀ a, (-sampleCrossMat Zb Za n ω * (sampleCrossMat Za Za n ω)⁻¹) b a =
            -((sampleCrossMat Za Za n ω)⁻¹ * sampleCrossMat Za Zb n ω) a b := fun a => by
          rw [← Matrix.transpose_apply (-sampleCrossMat Zb Za n ω * (sampleCrossMat Za Za n ω)⁻¹) a b,
            hblock_T, Matrix.neg_mul, Matrix.neg_apply]
        simp_rw [ha_col, hbt]
        simp only [Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib]
      rw [h1_sum]
      have hPZa_Zb : (projMat Za_n * Zb_n) i b =
          (Za_n * ((sampleCrossMat Za Za n ω)⁻¹ * sampleCrossMat Za Zb n ω)) i b := by
        dsimp only [projMat]
        have ha : Za_n * (Za_nᵀ * Za_n)⁻¹ * Za_nᵀ * Zb_n =
            Za_n * ((Za_nᵀ * Za_n)⁻¹ * (Za_nᵀ * Zb_n)) := by simp only [Matrix.mul_assoc]
        rw [ha, hZanZan, Ch07.matrix_smul_inv hn0, hZanZbn, inv_smul_mul_smul_c hn0]
      dsimp only [R_n, annihMat]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hPZa_Zb]
      ring
    have hPa_R : projMat Za_n * R_n = 0 := by
      dsimp only [projMat]
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        (instrument_proj_decomp_c Za_n Zb_n hZnZn_pd).2.2.1, Matrix.mul_zero, Matrix.mul_zero]
    have hPZ_R : projMat Z_n * R_n = R_n := by
      rw [hPZ_decomp, Matrix.add_mul, hPa_R, hPR_R, zero_add]
    have hRT_Xhat : R_nᵀ * X_hat_n = R_nᵀ * X_n := by
      dsimp only [X_hat_n]
      calc R_nᵀ * (projMat Z_n * X_n) = ((projMat Z_n)ᵀ * R_n)ᵀ * X_n := by
            rw [Matrix.transpose_mul (projMat Z_n)ᵀ R_n, Matrix.transpose_transpose,
              Matrix.mul_assoc]
        _ = R_nᵀ * X_n := by rw [hPZsym, hPZ_R]
    have hXnZn : X_nᵀ * Z_n = (n : ℝ) • sampleCrossMat X Z n ω := by
      ext d q
      simp only [X_n, hZn_entry, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact Fin.sum_univ_eq_sum_range (fun m => X m ω d * Z m ω q) n
    have hZnXn : Z_nᵀ * X_n = (n : ℝ) • sampleCrossMat Z X n ω := by
      ext q d
      simp only [X_n, hZn_entry, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact Fin.sum_univ_eq_sum_range (fun m => Z m ω q * X m ω d) n
    have hRR_eq : R_nᵀ * R_n =
        (n : ℝ) • (J_hat n ω * sampleCrossMat Z Z n ω * (J_hat n ω)ᵀ) := by
      rw [hRn_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc J_hat n ω * Z_nᵀ * (Z_n * (J_hat n ω)ᵀ)
          = J_hat n ω * (Z_nᵀ * Z_n) * (J_hat n ω)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hZnZn, Matrix.mul_smul, Matrix.smul_mul]
    have hRXhat_eq : R_nᵀ * X_hat_n = (n : ℝ) • (J_hat n ω * sampleCrossMat Z X n ω) := by
      rw [hRT_Xhat, hRn_eq, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        hZnXn, Matrix.mul_smul]
    have hXhatR_eq : X_hat_nᵀ * R_n = (n : ℝ) • (sampleCrossMat X Z n ω * (J_hat n ω)ᵀ) := by
      calc X_hat_nᵀ * R_n = (R_nᵀ * X_hat_n)ᵀ := by
            rw [Matrix.transpose_mul R_nᵀ X_hat_n, Matrix.transpose_transpose]
        _ = _ := by
            rw [hRXhat_eq, Matrix.transpose_smul,
              Matrix.transpose_mul (J_hat n ω) (sampleCrossMat Z X n ω), sampleCrossMat_transpose_c]
    have hXhat_gram_eq : X_hat_nᵀ * X_hat_n = (n : ℝ) • M_hat n ω := by
      dsimp only [X_hat_n, M_hat, projMat]
      rw [Matrix.transpose_mul]
      have hPsym' : (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)ᵀ = Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ := hPZsym
      have hPid' : (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) =
          Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ := hPZidem
      calc X_nᵀ * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)ᵀ * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ * X_n)
          = X_nᵀ * ((Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)) * X_n := by
              rw [hPsym']; simp only [Matrix.mul_assoc]
        _ = (X_nᵀ * Z_n) * (Z_nᵀ * Z_n)⁻¹ * (Z_nᵀ * X_n) := by
              rw [hPid']; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [hXnZn, hZnZn, Ch07.matrix_smul_inv hn0, hZnXn,
                smul_inv_smul_mul_c hn0]
    have hWN_mat_eq : R_nᵀ * R_n - R_nᵀ * X_hat_n * (X_hat_nᵀ * X_hat_n)⁻¹ * X_hat_nᵀ * R_n =
        (n : ℝ) • (J_hat n ω * sampleCrossMat Z Z n ω * (J_hat n ω)ᵀ -
          (J_hat n ω * sampleCrossMat Z X n ω) * (M_hat n ω)⁻¹ *
            (sampleCrossMat X Z n ω * (J_hat n ω)ᵀ)) := by
      rw [hRR_eq, hRXhat_eq, hXhat_gram_eq, Ch07.matrix_smul_inv hn0, smul_sub]
      congr 1
      have hassoc : ((n : ℝ) • (J_hat n ω * sampleCrossMat Z X n ω)) *
          ((n : ℝ)⁻¹ • (M_hat n ω)⁻¹) * X_hat_nᵀ * R_n =
          ((n : ℝ) • (J_hat n ω * sampleCrossMat Z X n ω)) *
            ((n : ℝ)⁻¹ • (M_hat n ω)⁻¹) * (X_hat_nᵀ * R_n) := by simp only [Matrix.mul_assoc]
      rw [hassoc, hXhatR_eq, smul_inv_smul_mul_c hn0]
    -- Show R_nᵀ *ᵥ ê_n = √n • (Z_R n ω).ofLp and sig2_hat = sigmaHatSq2SLS Y₁ X Z n ω!
    have hZnY : Z_nᵀ *ᵥ Y_n = (n : ℝ) • (Ch07.sampleCross Z Y₁ n ω).ofLp := by
      ext q
      have hsc : (∑ m ∈ Finset.range n, Y₁ m ω • Z m ω).ofLp q =
          ∑ m ∈ Finset.range n, Y₁ m ω * Z m ω q := by
        rw [euclideanSpace_sum_apply_c]; rfl
      simp only [hZn_entry, Y_n, Ch07.sampleCross, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact (Fin.sum_univ_eq_sum_range (fun m => Z m ω q * Y₁ m ω) n).trans
        (Finset.sum_congr rfl fun m _ => mul_comm _ _)
    have hβ_eq : twoSLSMat X_n Z_n Y_n = (twoSLSEstimator Y₁ X Z n ω).ofLp := by
      unfold twoSLSMat twoSLSEstimator
      dsimp only
      have h1' : X_nᵀ * Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ * X_n = (n : ℝ) • M_hat n ω := by
        calc X_nᵀ * Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ * X_n
            = (X_nᵀ * Z_n) * (Z_nᵀ * Z_n)⁻¹ * (Z_nᵀ * X_n) := by simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [hXnZn, hZnZn, Ch07.matrix_smul_inv hn0, hZnXn,
                  smul_inv_smul_mul_c hn0]
      have h2' : (X_nᵀ * Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) *ᵥ Y_n =
          (n : ℝ) • ((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ
            (Ch07.sampleCross Z Y₁ n ω).ofLp) := by
        rw [← Matrix.mulVec_mulVec, hZnY, hXnZn, hZnZn, Ch07.matrix_smul_inv hn0,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul,
          Matrix.mulVec_smul]
      rw [h1', h2', Ch07.matrix_smul_inv hn0, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, inv_mul_cancel₀ hn0, one_smul, Matrix.mulVec_mulVec]
      simp only [M_hat, Matrix.mul_assoc]
    set e_hat_n : Fin n → ℝ := Y_n - X_n *ᵥ twoSLSMat X_n Z_n Y_n
    have he_eq : ∀ i : Fin n, e_hat_n i = twoSLSResidual Y₁ X Z n i.1 ω := by
      intro i
      dsimp only [e_hat_n, Y_n, X_n, twoSLSResidual]
      rw [hβ_eq]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      congr 1; exact Finset.sum_congr rfl fun d _ => mul_comm _ _
    have hsig_eq : (n : ℝ)⁻¹ * (e_hat_n ⬝ᵥ e_hat_n) = sigmaHatSq2SLS Y₁ X Z n ω := by
      simp only [sigmaHatSq2SLS, dotProduct, he_eq, ← sq]
      congr 1; exact Fin.sum_univ_eq_sum_range (fun m => (twoSLSResidual Y₁ X Z n m ω) ^ 2) n
    -- M_hat is PosDef since n • M_hat = X_hat_nᵀ * X_hat_n is PosDef!
    have hMx_pd : (X_hat_nᵀ * X_hat_n).PosDef := by
      have hPR_psd : (X_nᵀ * projMat R_n * X_n).PosSemidef := by
        obtain ⟨_, hPR_pd', _, _, _, _⟩ := instrument_proj_decomp_c Za_n Zb_n hZnZn_pd
        have hp' := hPR_pd'.inv.posSemidef.conjTranspose_mul_mul_same (R_nᵀ * X_n)
        rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose] at hp'
        simpa only [projMat, Matrix.mul_assoc] using hp'
      have hsum_x : X_hat_nᵀ * X_hat_n = X_nᵀ * projMat Za_n * X_n + X_nᵀ * projMat R_n * X_n := by
        have h1x : X_hat_nᵀ * X_hat_n = X_nᵀ * projMat Z_n * X_n := by
          dsimp only [X_hat_n]
          rw [Matrix.transpose_mul, hPZsym]
          calc X_nᵀ * projMat Z_n * (projMat Z_n * X_n)
              = X_nᵀ * (projMat Z_n * projMat Z_n) * X_n := by simp only [Matrix.mul_assoc]
            _ = X_nᵀ * projMat Z_n * X_n := by rw [hPZidem]
        rw [h1x, hPZ_decomp, Matrix.mul_add, Matrix.add_mul]
      rw [hsum_x]
      exact hXPaX_pd.add_posSemidef hPR_psd
    have hMhat_det : IsUnit (M_hat n ω).det := by
      have hd : IsUnit (X_hat_nᵀ * X_hat_n).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hMx_pd.isUnit
      rw [hXhat_gram_eq, Matrix.det_smul] at hd
      exact isUnit_of_mul_isUnit_right hd
    -- Express Z_nᵀ *ᵥ e_hat_n = √n • (I - Q̂_{ZX} M̂⁻¹ Q̂_{XZ} Q̂_{ZZ}⁻¹) *ᵥ S_Ze n ω
    let qZe_true : Fin (ℓ_a + ℓ_b) → ℝ :=
      (n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, fun q => Z m ω q * structError Y₁ X β m ω
    have hZY_decomp : (Ch07.sampleCross Z Y₁ n ω).ofLp =
        sampleCrossMat Z X n ω *ᵥ β.ofLp + qZe_true := by
      ext q
      have hsc : (∑ m ∈ Finset.range n, Y₁ m ω • Z m ω).ofLp q =
          ∑ m ∈ Finset.range n, Y₁ m ω * Z m ω q := by
        rw [euclideanSpace_sum_apply_c]; rfl
      simp only [Ch07.sampleCross, qZe_true, structError, sampleCrossMat, Pi.add_apply,
        Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, PiLp.smul_apply, hsc,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum, Finset.mul_sum]
      have hfirst : (∑ x, ((n : ℝ)⁻¹ * ∑ c ∈ Finset.range n, Z c ω q * X c ω x) * β x) =
          ∑ c ∈ Finset.range n, ∑ x, (n : ℝ)⁻¹ * (Z c ω q * X c ω x) * β x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfirst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h2' : (∑ d : Fin k, (n : ℝ)⁻¹ * (Z m ω q * X m ω d) * β d) =
          (n : ℝ)⁻¹ * (Z m ω q * ∑ d : Fin k, β d * X m ω d) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      rw [h2']; ring
    have hβ_diff : (twoSLSEstimator Y₁ X Z n ω - β).ofLp =
        ((M_hat n ω)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ qZe_true := by
      change (((M_hat n ω)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ
        (Ch07.sampleCross Z Y₁ n ω).ofLp) - β.ofLp = _
      have h1_id : ((M_hat n ω)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *
          sampleCrossMat Z X n ω = 1 := by
        calc _ = (M_hat n ω)⁻¹ * M_hat n ω := by dsimp only [M_hat]; simp only [Matrix.mul_assoc]
          _ = 1 := Matrix.nonsing_inv_mul _ hMhat_det
      rw [hZY_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec, h1_id, Matrix.one_mulVec,
        add_sub_cancel_left]
    have hZehat : Z_nᵀ *ᵥ e_hat_n =
        (n : ℝ) • (qZe_true - sampleCrossMat Z X n ω *ᵥ (twoSLSEstimator Y₁ X Z n ω - β).ofLp) := by
      ext q
      simp only [hZn_entry, he_eq, twoSLSResidual, qZe_true, structError, sampleCrossMat,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, Pi.sub_apply,
        Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        PiLp.sub_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_eq_sum_range
        (fun m => Z m ω q * (Y₁ m ω - ∑ d, twoSLSEstimator Y₁ X Z n ω d * X m ω d)) n,
        mul_sub, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, Finset.mul_sum]
      have hs : (∑ i : Fin k, (n : ℝ) * (((n : ℝ)⁻¹ * ∑ c ∈ Finset.range n, Z c ω q * X c ω i) *
          (twoSLSEstimator Y₁ X Z n ω i - β i))) =
          ∑ c ∈ Finset.range n, Z c ω q * ∑ d : Fin k,
            (twoSLSEstimator Y₁ X Z n ω d - β d) * X c ω d := by
        have h1 : ∀ i : Fin k, (n : ℝ) * (((n : ℝ)⁻¹ * ∑ c ∈ Finset.range n, Z c ω q * X c ω i) *
            (twoSLSEstimator Y₁ X Z n ω i - β i)) =
            ∑ c ∈ Finset.range n, Z c ω q * ((twoSLSEstimator Y₁ X Z n ω i - β i) * X c ω i) := by
          intro i
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      rw [hs, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hs2 : (∑ d : Fin k, (twoSLSEstimator Y₁ X Z n ω d - β d) * X m ω d) =
          (∑ d : Fin k, twoSLSEstimator Y₁ X Z n ω d * X m ω d) - ∑ d : Fin k, β d * X m ω d := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hs2]; ring
    have hnqZe : (n : ℝ) • qZe_true = Real.sqrt (n : ℝ) • (S_Ze n ω).ofLp := by
      ext q
      have hsc : (∑ m ∈ Finset.range n, structError Y₁ X β m ω • Z m ω).ofLp q =
          ∑ m ∈ Finset.range n, structError Y₁ X β m ω * Z m ω q := by
        rw [euclideanSpace_sum_apply_c]; rfl
      simp only [qZe_true, S_Ze, Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, hsc,
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, mul_inv_cancel₀ hp.ne', one_mul]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hRe_eq : R_nᵀ *ᵥ e_hat_n = Real.sqrt (n : ℝ) • (Z_R n ω).ofLp := by
      have hRT : R_nᵀ = J_hat n ω * Z_nᵀ := by
        rw [hRn_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hinner : Z_nᵀ *ᵥ e_hat_n = Real.sqrt (n : ℝ) • ((S_Ze n ω).ofLp -
          sampleCrossMat Z X n ω *ᵥ (((M_hat n ω)⁻¹ * sampleCrossMat X Z n ω *
            (sampleCrossMat Z Z n ω)⁻¹) *ᵥ (S_Ze n ω).ofLp)) := by
        calc Z_nᵀ *ᵥ e_hat_n
            = (n : ℝ) • qZe_true - sampleCrossMat Z X n ω *ᵥ (((M_hat n ω)⁻¹ *
                sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ ((n : ℝ) • qZe_true)) := by
              simp only [hZehat, hβ_diff, smul_sub, Matrix.mulVec_smul]
          _ = Real.sqrt (n : ℝ) • (S_Ze n ω).ofLp - sampleCrossMat Z X n ω *ᵥ (((M_hat n ω)⁻¹ *
                sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ
                  (Real.sqrt (n : ℝ) • (S_Ze n ω).ofLp)) := by rw [hnqZe]
          _ = _ := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub]
      rw [hRT, ← Matrix.mulVec_mulVec, hinner, Matrix.mulVec_smul]
      congr 1
      show _ = G_R_hat n ω *ᵥ (S_Ze n ω).ofLp
      dsimp only [G_R_hat]
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub]
      congr 1
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    -- Conclude neweyStatistic = Z_R ⬝ᵥ (V_hat_N⁻¹ *ᵥ Z_R)!
    unfold neweyStatistic neweyMat
    dsimp only
    change ((R_nᵀ *ᵥ e_hat_n) ⬝ᵥ
      ((R_nᵀ * R_n - R_nᵀ * X_hat_n * (X_hat_nᵀ * X_hat_n)⁻¹ * X_hat_nᵀ * R_n)⁻¹ *ᵥ
        (R_nᵀ *ᵥ e_hat_n))) / ((n : ℝ)⁻¹ * (e_hat_n ⬝ᵥ e_hat_n)) = _
    rw [hRe_eq, hWN_mat_eq, Ch07.matrix_smul_inv hn0, hsig_eq]
    dsimp only [V_hat_N]
    by_cases hsig0 : sigmaHatSq2SLS Y₁ X Z n ω = 0
    · rw [hsig0, zero_smul, Matrix.inv_zero, Matrix.zero_mulVec, dotProduct_zero, div_zero]
    · rw [Ch07.matrix_smul_inv hsig0, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hsq_n : Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * Real.sqrt (n : ℝ)) = 1 := by
        field_simp [hn0]; exact Real.sq_sqrt (Nat.cast_nonneg n)
      have h1_sc : Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * (Real.sqrt (n : ℝ) *
          ((Z_R n ω).ofLp ⬝ᵥ
            ((J_hat n ω * sampleCrossMat Z Z n ω * (J_hat n ω)ᵀ -
              J_hat n ω * sampleCrossMat Z X n ω * (M_hat n ω)⁻¹ *
                (sampleCrossMat X Z n ω * (J_hat n ω)ᵀ))⁻¹ *ᵥ (Z_R n ω).ofLp)))) =
          (Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * Real.sqrt (n : ℝ))) *
            ((Z_R n ω).ofLp ⬝ᵥ
              ((J_hat n ω * sampleCrossMat Z Z n ω * (J_hat n ω)ᵀ -
                J_hat n ω * sampleCrossMat Z X n ω * (M_hat n ω)⁻¹ *
                  (sampleCrossMat X Z n ω * (J_hat n ω)ᵀ))⁻¹ *ᵥ (Z_R n ω).ofLp)) := by ring
      rw [h1_sc, hsq_n, one_mul, div_eq_mul_inv, mul_comm]
      rw [dotProduct_smul, smul_eq_mul]
  -- 10. Helper: any event included in {¬ Q̂_{ZZ}.PosDef} ∪ {¬ M̂_a.PosDef} for n ≥ 1 has prob → 0!
  have hbad_prob0 : Tendsto (fun n =>
      P {ω | δ_Z ≤ ‖sampleCrossMat Z Z n ω - QZZ‖} +
      P {ω | δ_Ma ≤ ‖M_a_hat n ω - M_a‖}) atTop (𝓝 0) := by
    have h1_t := (tendstoInMeasure_iff_norm.mp hQZZ_inm) δ_Z hδZ_pos
    have h2_t := (tendstoInMeasure_iff_norm.mp hMahat_inm) δ_Ma hδMa_pos
    simpa using h1_t.add h2_t
  have hN_rem : TendstoInMeasure P
      (fun n ω => neweyStatistic Y₁ X Za Zb n ω -
        (Z_R n ω).ofLp ⬝ᵥ ((V_hat_N n ω)⁻¹ *ᵥ (Z_R n ω).ofLp))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad_prob0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hZZ_sym : (sampleCrossMat Z Z n ω)ᵀ = sampleCrossMat Z Z n ω :=
      sampleCrossMat_transpose_c Z Z n ω
    have hMahat_sym : (M_a_hat n ω)ᵀ = M_a_hat n ω := by
      dsimp [M_a_hat]
      have haainv_sym : ((sampleCrossMat Za Za n ω)⁻¹)ᵀ = (sampleCrossMat Za Za n ω)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, sampleCrossMat_transpose_c]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, haainv_sym,
        sampleCrossMat_transpose_c, sampleCrossMat_transpose_c, Matrix.mul_assoc]
    have hZZ_pd := hδZ_pd _ hZZ_sym (not_le.mp hnot.1)
    have hMa_hat_pd := hδMa_pd _ hMahat_sym (not_le.mp hnot.2)
    have heq := (hgood_algebra n hn ω hZZ_pd hMa_hat_pd).2
    simp [heq, hε.not_ge] at hω
  have hNCstar_inm : TendstoInMeasure P
      (fun n ω => cStarStatistic Y₁ X Za Zb n ω - neweyStatistic Y₁ X Za Zb n ω)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad_prob0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hZZ_sym : (sampleCrossMat Z Z n ω)ᵀ = sampleCrossMat Z Z n ω :=
      sampleCrossMat_transpose_c Z Z n ω
    have hMahat_sym : (M_a_hat n ω)ᵀ = M_a_hat n ω := by
      dsimp [M_a_hat]
      have haainv_sym : ((sampleCrossMat Za Za n ω)⁻¹)ᵀ = (sampleCrossMat Za Za n ω)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, sampleCrossMat_transpose_c]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, haainv_sym,
        sampleCrossMat_transpose_c, sampleCrossMat_transpose_c, Matrix.mul_assoc]
    have hZZ_pd := hδZ_pd _ hZZ_sym (not_le.mp hnot.1)
    have hMa_hat_pd := hδMa_pd _ hMahat_sym (not_le.mp hnot.2)
    have heq := (hgood_algebra n hn ω hZZ_pd hMa_hat_pd).1
    simp [heq, hε.not_ge] at hω
  -- 11. Show C - C* →p 0 via S_a = O_p(1) and (1 - σ̃²/σ̂²) = o_p(1)!
  -- First show sarganStatistic Y₁ X Za = O_p(1) (for ANY ℓ_a, including k = ℓ_a!)
  have hSa_op : BoundedInProbability (fun _ : ℕ => P) (sarganStatistic Y₁ X Za) atTop 1 := by
    -- Express sarganStatistic Y₁ X Za as quadratic form in T_res_a = O_p(1)!
    let S_Zae : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a) :=
      fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Za i ω
    let P_sca : Measure (EuclideanSpace ℝ (Fin ℓ_a)) :=
      multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Za 0) β)
    have hSZae_clt : TendstoInDistribution S_Zae atTop id (fun _ => P) P_sca :=
      (theorem_12_2.{_, _, 0} hassm2_a).2.2.1 ⟨aemeasurable_id, Measure.map_id⟩
    let T_res_a : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a) := fun n ω =>
      WithLp.toLp 2 (Real.sqrt (n : ℝ) •
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Za i ω a * twoSLSResidual Y₁ X Za n i ω))
    let G_a_hat : ℕ → Ω → Matrix (Fin ℓ_a) (Fin ℓ_a) ℝ := fun n ω =>
      1 - sampleCrossMat Za X n ω * (M_a_hat n ω)⁻¹ *
        sampleCrossMat X Za n ω * (sampleCrossMat Za Za n ω)⁻¹
    let G_a₀ : Matrix (Fin ℓ_a) (Fin ℓ_a) ℝ :=
      1 - popCrossMat P (Za 0) (X 0) * M_a⁻¹ * popCrossMat P (X 0) (Za 0) * Qaa⁻¹
    have hGahat_inm : TendstoInMeasure P G_a_hat atTop (fun _ => G_a₀) := by
      have hp := tendstoInMeasure_matMul_const_c
        (tendstoInMeasure_matMul_const_c
          (tendstoInMeasure_matMul_const_c hQaX_inm hMainv_inm) hQXa_inm) hQaa_inv_inm
      rw [Ch07.tendstoInMeasure_matrix_iff_entry]
      intro a₁ a₂
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun x : ℝ => (1 : Matrix (Fin ℓ_a) (Fin ℓ_a) ℝ) a₁ a₂ - x)
        (continuous_const.sub continuous_id).continuousAt
        ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hp) a₁ a₂)
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    have hXa_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat X Za n ω r s) P :=
      fun n r s => aemeasurable_sampleCrossMat_entry_c hX_aem hZa_aem n r s
    have haX_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Za X n ω r s) P :=
      fun n r s => aemeasurable_sampleCrossMat_entry_c hZa_aem hX_aem n r s
    have hMahat_aem : ∀ n r s, AEMeasurable (fun ω => M_a_hat n ω r s) P := fun n r s => by
      simp only [M_a_hat, Matrix.mul_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (hXa_aem n r d).mul (haainv_aem n d c)).mul (haX_aem n c s)
    have hMainv_aem : ∀ n r s, AEMeasurable (fun ω => (M_a_hat n ω)⁻¹ r s) P :=
      fun n r s => aemeasurable_matrix_inv_entry_c (hMahat_aem n) r s
    have hGahat_aem : ∀ n a₁ a₂, AEMeasurable (fun ω => G_a_hat n ω a₁ a₂) P := fun n a₁ a₂ => by
      simp only [G_a_hat, Matrix.sub_apply, Matrix.mul_apply]
      exact aemeasurable_const.sub (Finset.aemeasurable_fun_sum Finset.univ fun c₁ _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun c₂ _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun c₃ _ =>
            (haX_aem n a₁ c₃).mul (hMainv_aem n c₃ c₂)).mul (hXa_aem n c₂ c₁)).mul
          (haainv_aem n c₁ a₂))
    have h2slsa_aem : ∀ n d, AEMeasurable (fun ω => twoSLSEstimator Y₁ X Za n ω d) P := fun n d => by
      have hZaY_a : AEMeasurable (Ch07.sampleCross Za Y₁ n) P :=
        (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          (hY_aem i).smul (hZa_aem i)).const_smul (n : ℝ)⁻¹
      simp only [twoSLSEstimator, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
            (hMainv_aem n d r).mul (hXa_aem n r c)).mul (haainv_aem n c a)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a).measurable.comp_aemeasurable hZaY_a)
    have hresa_aem : ∀ n i, AEMeasurable (twoSLSResidual Y₁ X Za n i) P := fun n i => by
      unfold twoSLSResidual
      refine (hY_aem i).sub ?_
      have heq : (fun ω => ⟪X i ω, twoSLSEstimator Y₁ X Za n ω⟫) =
          fun ω => ∑ d : Fin k, twoSLSEstimator Y₁ X Za n ω d * X i ω d := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]
      exact Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (h2slsa_aem n d).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) d).measurable.comp_aemeasurable (hX_aem i))
    have hTresa_aem : ∀ n, AEMeasurable (T_res_a n) P := fun n =>
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => by
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a).measurable.comp_aemeasurable (hZa_aem i)).mul
            (hresa_aem n i)).const_mul _).const_mul _)
    have hdet_Ma_inm : TendstoInMeasure P (fun n ω => (M_a_hat n ω).det) atTop (fun _ => M_a.det) :=
      tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
        continuous_id.matrix_det.continuousAt hMahat_inm
    have hTresa_rem : TendstoInMeasure P
        (fun n ω => T_res_a n ω - WithLp.toLp 2 (G_a_hat n ω *ᵥ (S_Zae n ω).ofLp))
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hdet_Ma_inm) (M_a.det / 2) (half_pos hMa_pd.det_pos)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine measure_mono fun ω hω => ?_
      by_contra hlt
      rw [Set.mem_ofPred_eq] at hlt
      have hm_u : IsUnit (M_a_hat n ω).det :=
        Ne.isUnit (by linarith [(abs_lt.mp (by simpa [Real.norm_eq_abs] using not_le.mp hlt)).1,
          hMa_pd.det_pos] : 0 < (M_a_hat n ω).det).ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
        field_simp [hn0, hp.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      let qZae_true : Fin ℓ_a → ℝ :=
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Za i ω a * structError Y₁ X β i ω
      have hZY_d : (Ch07.sampleCross Za Y₁ n ω).ofLp =
          sampleCrossMat Za X n ω *ᵥ β.ofLp + qZae_true := by
        ext a
        have hsc : (∑ i ∈ Finset.range n, Y₁ i ω • Za i ω).ofLp a =
            ∑ i ∈ Finset.range n, Y₁ i ω * Za i ω a := by
          rw [euclideanSpace_sum_apply_c]; rfl
        simp only [Ch07.sampleCross, qZae_true, structError, sampleCrossMat, Pi.add_apply,
          Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, PiLp.smul_apply, hsc,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.mul_sum, Finset.mul_sum]
        have hfirst : (∑ x, ((n : ℝ)⁻¹ * ∑ c ∈ Finset.range n, Za c ω a * X c ω x) * β x) =
            ∑ c ∈ Finset.range n, ∑ x, (n : ℝ)⁻¹ * (Za c ω a * X c ω x) * β x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfirst, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2' : (∑ d : Fin k, (n : ℝ)⁻¹ * (Za i ω a * X i ω d) * β d) =
            (n : ℝ)⁻¹ * (Za i ω a * ∑ d : Fin k, β d * X i ω d) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
        rw [h2']; ring
      have hβ_d : (twoSLSEstimator Y₁ X Za n ω - β).ofLp =
          ((M_a_hat n ω)⁻¹ * sampleCrossMat X Za n ω * (sampleCrossMat Za Za n ω)⁻¹) *ᵥ qZae_true := by
        change (((M_a_hat n ω)⁻¹ * sampleCrossMat X Za n ω * (sampleCrossMat Za Za n ω)⁻¹) *ᵥ
          (Ch07.sampleCross Za Y₁ n ω).ofLp) - β.ofLp = _
        have h1_id : ((M_a_hat n ω)⁻¹ * sampleCrossMat X Za n ω * (sampleCrossMat Za Za n ω)⁻¹) *
            sampleCrossMat Za X n ω = 1 := by
          calc _ = (M_a_hat n ω)⁻¹ * M_a_hat n ω := by dsimp only [M_a_hat]; simp only [Matrix.mul_assoc]
            _ = 1 := Matrix.nonsing_inv_mul _ hm_u
        rw [hZY_d, Matrix.mulVec_add, Matrix.mulVec_mulVec, h1_id, Matrix.one_mulVec,
          add_sub_cancel_left]
      have hqZahat : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          fun a => Za i ω a * twoSLSResidual Y₁ X Za n i ω) = G_a_hat n ω *ᵥ qZae_true := by
        have hsub : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            fun a => Za i ω a * twoSLSResidual Y₁ X Za n i ω) =
            qZae_true - sampleCrossMat Za X n ω *ᵥ (twoSLSEstimator Y₁ X Za n ω - β).ofLp := by
          ext a
          simp only [qZae_true, twoSLSResidual, structError, sampleCrossMat, Pi.sub_apply,
            Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
            Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, PiLp.sub_apply, PiLp.inner_apply,
            RCLike.inner_apply, conj_trivial]
          rw [Finset.mul_sum, Finset.mul_sum]
          have hfirst : (∑ d : Fin k, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Za i ω a * X i ω d) *
              (twoSLSEstimator Y₁ X Za n ω d - β d)) =
              ∑ i ∈ Finset.range n, ∑ d : Fin k, (n : ℝ)⁻¹ * (Za i ω a * X i ω d) *
                (twoSLSEstimator Y₁ X Za n ω d - β d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hfirst, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hs : (∑ d : Fin k, (n : ℝ)⁻¹ * (Za i ω a * X i ω d) *
              (twoSLSEstimator Y₁ X Za n ω d - β d)) =
              (n : ℝ)⁻¹ * (Za i ω a * ∑ d : Fin k, (twoSLSEstimator Y₁ X Za n ω d - β d) * X i ω d) := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          have hs2 : (∑ d : Fin k, (twoSLSEstimator Y₁ X Za n ω d - β d) * X i ω d) =
              (∑ d : Fin k, twoSLSEstimator Y₁ X Za n ω d * X i ω d) - ∑ d : Fin k, β d * X i ω d := by
            simp only [sub_mul, Finset.sum_sub_distrib]
          rw [hs, hs2]; ring
        rw [hsub, hβ_d]
        dsimp only [G_a_hat]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        congr 1; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h0 : T_res_a n ω - WithLp.toLp 2 (G_a_hat n ω *ᵥ (S_Zae n ω).ofLp) = 0 := by
        ext a
        change (Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          fun a' => Za i ω a' * twoSLSResidual Y₁ X Za n i ω)) a -
          (G_a_hat n ω *ᵥ (S_Zae n ω).ofLp) a = 0
        rw [hqZahat, ← Matrix.mulVec_smul]
        have hsc_eq : Real.sqrt (n : ℝ) • qZae_true = (S_Zae n ω).ofLp := by
          ext a'
          have hsc : (∑ i ∈ Finset.range n, structError Y₁ X β i ω • Za i ω).ofLp a' =
              ∑ i ∈ Finset.range n, structError Y₁ X β i ω * Za i ω a' := by
            rw [euclideanSpace_sum_apply_c]; rfl
          simp only [qZae_true, S_Zae, Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, hsc,
            smul_eq_mul, ← mul_assoc, hsq]
          congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hsc_eq, sub_self]
      simp [h0, hε.not_ge] at hω
    let V_a_res := G_a₀ * scoreCov2SLS P (Y₁ 0) (X 0) (Za 0) β * G_a₀ᵀ
    have hTresa_clt : TendstoInDistribution T_res_a atTop (id : EuclideanSpace ℝ (Fin ℓ_a) → _)
        (fun _ => P) (multivariateGaussian 0 V_a_res) :=
      clt_linear_slutsky_c hassm2_a.posDef_Ω.posSemidef hSZae_clt hGahat_inm hGahat_aem
        hTresa_aem hTresa_rem rfl ⟨aemeasurable_id, Measure.map_id⟩
    -- Push T_res_a and (σ̃²)⁻¹ • Q̂_{Za Za}⁻¹ through quadratic form to get S_a →d ...!
    let B_sa : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a × Fin ℓ_a) := fun n ω =>
      WithLp.toLp 2 fun p => (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹ * (sampleCrossMat Za Za n ω)⁻¹ p.1 p.2
    let B_sa₀ : EuclideanSpace ℝ (Fin ℓ_a × Fin ℓ_a) :=
      WithLp.toLp 2 fun p => σ2⁻¹ * Qaa⁻¹ p.1 p.2
    have hBsa_inm : TendstoInMeasure P B_sa atTop (fun _ => B_sa₀) := by
      have hsinv : TendstoInMeasure P (fun n ω => (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹) atTop
          (fun _ => σ2⁻¹) :=
        tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
          (continuousAt_inv₀ hσ2_pos.ne') hσtilde_inm
      rw [tendstoInMeasure_euclideanSpace_iff_coord]
      intro p
      have hm := tendstoInMeasure_comp_continuousAt_const (h := fun q : ℝ × ℝ => q.1 * q.2)
        (continuous_fst.mul continuous_snd).continuousAt
        (tendstoInMeasure_prodMk_const hsinv
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hQaa_inv_inm) p.1 p.2))
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    have hBsa_aem : ∀ n, AEMeasurable (B_sa n) P := fun n => by
      have hst : AEMeasurable (sigmaHatSq2SLS Y₁ X Za n) P :=
        (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          (hresa_aem n i).pow_const 2).const_mul _
      exact (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => hst.inv.mul (haainv_aem n p.1 p.2))
    let qf_a : EuclideanSpace ℝ (Fin ℓ_a) × EuclideanSpace ℝ (Fin ℓ_a × Fin ℓ_a) → ℝ :=
      fun p => p.1.ofLp ⬝ᵥ ((Matrix.of fun a₁ a₂ => p.2 (a₁, a₂)) *ᵥ p.1.ofLp)
    have hqfa_cont : Continuous qf_a := by
      simp only [qf_a, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine continuous_finsetSum Finset.univ fun a₁ _ =>
        continuous_finsetSum Finset.univ fun a₂ _ => ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a₁).comp continuous_fst).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin ℓ_a × Fin ℓ_a => ℝ) (a₁, a₂)).comp continuous_snd).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a₂).comp continuous_fst))
    have hSa_clt0 := (hTresa_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
      hqfa_cont hBsa_inm hBsa_aem).congr
      (fun n => Eventually.of_forall fun ω => by
        let qZae : Fin ℓ_a → ℝ :=
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Za i ω a * twoSLSResidual Y₁ X Za n i ω
        have h1_qf : qf_a (T_res_a n ω, B_sa n ω) =
            sarganStatistic Y₁ X Za n ω := by
          dsimp only [qf_a, T_res_a, B_sa]
          unfold sarganStatistic; dsimp only
          have hm : (Matrix.of fun a₁ a₂ =>
              (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹ * (sampleCrossMat Za Za n ω)⁻¹ a₁ a₂) =
              (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹ • (sampleCrossMat Za Za n ω)⁻¹ := by
            ext a₁ a₂; rfl
          change (Real.sqrt (n : ℝ) • qZae) ⬝ᵥ
              ((Matrix.of fun a₁ a₂ =>
                (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹ * (sampleCrossMat Za Za n ω)⁻¹ a₁ a₂) *ᵥ
                (Real.sqrt (n : ℝ) • qZae)) =
            ((n : ℝ) * (qZae ⬝ᵥ ((sampleCrossMat Za Za n ω)⁻¹ *ᵥ qZae))) /
              sigmaHatSq2SLS Y₁ X Za n ω
          rw [hm, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          calc Real.sqrt (n : ℝ) *
                ((sigmaHatSq2SLS Y₁ X Za n ω)⁻¹ *
                  (Real.sqrt (n : ℝ) * (qZae ⬝ᵥ ((sampleCrossMat Za Za n ω)⁻¹ *ᵥ qZae))))
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                  (qZae ⬝ᵥ ((sampleCrossMat Za Za n ω)⁻¹ *ᵥ qZae)) *
                  (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹ := by ring
            _ = ((n : ℝ) * (qZae ⬝ᵥ ((sampleCrossMat Za Za n ω)⁻¹ *ᵥ qZae))) /
                  sigmaHatSq2SLS Y₁ X Za n ω := by rw [hsq_n, div_eq_mul_inv]
        exact h1_qf)
      (Eventually.of_forall fun _ => rfl)
    exact tendstoInDistribution_boundedInProbability hSa_clt0
  -- Deduce cStatistic - cStarStatistic →p 0!
  have hCCstar_inm : TendstoInMeasure P
      (fun n ω => cStatistic Y₁ X Za Zb n ω - cStarStatistic Y₁ X Za Zb n ω)
      atTop (fun _ => 0) := by
    let rat_diff : ℕ → Ω → ℝ :=
      fun n ω => 1 - sigmaHatSq2SLS Y₁ X Za n ω / sigmaHatSq2SLS Y₁ X Z n ω
    have hrat_inm : TendstoInMeasure P rat_diff atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => 1 - p.1 / p.2)
        (continuousAt_const.sub (continuousAt_fst.div continuousAt_snd hσ2_pos.ne'))
        (tendstoInMeasure_prodMk_const hσtilde_inm hσhat_inm)
      rw [div_self hσ2_pos.ne', sub_self] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    have hprod_lo := ((isLittleOpF_one_iff_tendstoInMeasure_zero_c.mpr hrat_inm).mul_boundedInProbability
      hSa_op).congr_rate (s := 1) (Eventually.of_forall fun _ => by simp)
    have hprod_inm := isLittleOpF_one_iff_tendstoInMeasure_zero_c.mp hprod_lo
    -- Show cStatistic - cStarStatistic = -rat_diff * S_a on {n ≥ 1, σ̃² > σ2 / 2}!
    have hneg_prod : TendstoInMeasure P
        (fun n ω => -(rat_diff n ω * sarganStatistic Y₁ X Za n ω)) atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const (h := Neg.neg)
        continuous_neg.continuousAt hprod_inm
      rw [neg_zero] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb1 := (tendstoInMeasure_iff_norm.mp hσtilde_inm) (σ2 / 2) (half_pos hσ2_pos)
    have hb2 := (tendstoInMeasure_iff_norm.mp hneg_prod) ε hε
    have hsum_t : Tendsto (fun n =>
        P {ω | σ2 / 2 ≤ ‖sigmaHatSq2SLS Y₁ X Za n ω - σ2‖} +
        P {ω | ε ≤ ‖-(rat_diff n ω * sarganStatistic Y₁ X Za n ω) - 0‖}) atTop (𝓝 0) := by
      simpa using hb1.add hb2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_t
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hst_close : |sigmaHatSq2SLS Y₁ X Za n ω - σ2| < σ2 / 2 := by
      have h1_not : ¬ (σ2 / 2 ≤ ‖sigmaHatSq2SLS Y₁ X Za n ω - σ2‖) := hnot.1
      simpa [Real.norm_eq_abs] using not_le.mp h1_not
    have hst_ne : sigmaHatSq2SLS Y₁ X Za n ω ≠ 0 := by
      linarith [(abs_lt.mp hst_close).1, hσ2_pos]
    -- Relate sarganStatistic Y₁ X Z, sarganStatistic Y₁ X Za, and cStarStatistic for n ≥ 1!
    have hSZ := sarganStatistic_eq_sarganMat Y₁ X Z hn ω
    have hSZa := sarganStatistic_eq_sarganMat Y₁ X Za hn ω
    set X_n : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X i.1 ω a
    set Za_n : Matrix (Fin n) (Fin ℓ_a) ℝ := Matrix.of fun i a => Za i.1 ω a
    set Zb_n : Matrix (Fin n) (Fin ℓ_b) ℝ := Matrix.of fun i b => Zb i.1 ω b
    set Y_n : Fin n → ℝ := fun i => Y₁ i.1 ω
    have hstack_eq : (Matrix.of fun (i : Fin n) q => Z i.1 ω q) = stackCols Za_n Zb_n := by
      ext i q; by_cases hq : q.1 < ℓ_a <;> simp [stackCols, Za_n, Zb_n, Z, hq]
    rw [hstack_eq] at hSZ
    have hden_Z : ((n : ℝ)⁻¹ *
        ((Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n) ⬝ᵥ
          (Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n))) =
        sigmaHatSq2SLS Y₁ X Z n ω := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have hZnZn : (stackCols Za_n Zb_n)ᵀ * stackCols Za_n Zb_n =
          (n : ℝ) • sampleCrossMat Z Z n ω := by
        ext q₁ q₂
        rw [← hstack_eq]
        simp only [sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact Fin.sum_univ_eq_sum_range (fun m => Z m ω q₁ * Z m ω q₂) n
      have hXnZn : X_nᵀ * stackCols Za_n Zb_n = (n : ℝ) • sampleCrossMat X Z n ω := by
        ext d q
        rw [← hstack_eq]
        simp only [X_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact Fin.sum_univ_eq_sum_range (fun m => X m ω d * Z m ω q) n
      have hZnXn : (stackCols Za_n Zb_n)ᵀ * X_n = (n : ℝ) • sampleCrossMat Z X n ω := by
        ext q d
        rw [← hstack_eq]
        simp only [X_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact Fin.sum_univ_eq_sum_range (fun m => Z m ω q * X m ω d) n
      have hZnY : (stackCols Za_n Zb_n)ᵀ *ᵥ Y_n = (n : ℝ) • (Ch07.sampleCross Z Y₁ n ω).ofLp := by
        ext q
        rw [← hstack_eq]
        have hsc : (∑ m ∈ Finset.range n, Y₁ m ω • Z m ω).ofLp q =
            ∑ m ∈ Finset.range n, Y₁ m ω * Z m ω q := by
          rw [euclideanSpace_sum_apply_c]; rfl
        simp only [Y_n, Ch07.sampleCross, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact (Fin.sum_univ_eq_sum_range (fun m => Z m ω q * Y₁ m ω) n).trans
          (Finset.sum_congr rfl fun m _ => mul_comm _ _)
      have hβ : twoSLSMat X_n (stackCols Za_n Zb_n) Y_n = (twoSLSEstimator Y₁ X Z n ω).ofLp := by
        unfold twoSLSMat twoSLSEstimator; dsimp only
        have h1' : X_nᵀ * stackCols Za_n Zb_n * ((stackCols Za_n Zb_n)ᵀ * stackCols Za_n Zb_n)⁻¹ *
            (stackCols Za_n Zb_n)ᵀ * X_n =
            (n : ℝ) • (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) := by
          calc _ = (X_nᵀ * stackCols Za_n Zb_n) * ((stackCols Za_n Zb_n)ᵀ * stackCols Za_n Zb_n)⁻¹ *
                ((stackCols Za_n Zb_n)ᵀ * X_n) := by simp only [Matrix.mul_assoc]
            _ = _ := by
                  rw [hXnZn, hZnZn, Ch07.matrix_smul_inv hn0, hZnXn,
                    smul_inv_smul_mul_c hn0]
        have h2' : (X_nᵀ * stackCols Za_n Zb_n * ((stackCols Za_n Zb_n)ᵀ * stackCols Za_n Zb_n)⁻¹ *
            (stackCols Za_n Zb_n)ᵀ) *ᵥ Y_n =
            (n : ℝ) • ((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ
              (Ch07.sampleCross Z Y₁ n ω).ofLp) := by
          rw [← Matrix.mulVec_mulVec, hZnY, hXnZn, hZnZn, Ch07.matrix_smul_inv hn0,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul,
            Matrix.mulVec_smul]
        rw [h1', h2', Ch07.matrix_smul_inv hn0, Matrix.smul_mulVec, Matrix.mulVec_smul,
          smul_smul, inv_mul_cancel₀ hn0, one_smul, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
      have he : ∀ i : Fin n,
          (Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n) i =
            twoSLSResidual Y₁ X Z n i.1 ω := by
        intro i; dsimp only [Y_n, X_n, twoSLSResidual]; rw [hβ]
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        congr 1; exact Finset.sum_congr rfl fun d _ => mul_comm _ _
      simp only [sigmaHatSq2SLS, dotProduct, he, ← sq]
      congr 1; exact Fin.sum_univ_eq_sum_range (fun m => (twoSLSResidual Y₁ X Z n m ω) ^ 2) n
    have hden_Za : ((n : ℝ)⁻¹ *
        ((Y_n - X_n *ᵥ twoSLSMat X_n Za_n Y_n) ⬝ᵥ
          (Y_n - X_n *ᵥ twoSLSMat X_n Za_n Y_n))) =
        sigmaHatSq2SLS Y₁ X Za n ω := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have hZanZan : Za_nᵀ * Za_n = (n : ℝ) • sampleCrossMat Za Za n ω := by
        ext a₁ a₂
        simp only [Za_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact Fin.sum_univ_eq_sum_range (fun m => Za m ω a₁ * Za m ω a₂) n
      have hXnZan : X_nᵀ * Za_n = (n : ℝ) • sampleCrossMat X Za n ω := by
        ext d a
        simp only [X_n, Za_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact Fin.sum_univ_eq_sum_range (fun m => X m ω d * Za m ω a) n
      have hZanXn : Za_nᵀ * X_n = (n : ℝ) • sampleCrossMat Za X n ω := by
        ext a d
        simp only [X_n, Za_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact Fin.sum_univ_eq_sum_range (fun m => Za m ω a * X m ω d) n
      have hZanY : Za_nᵀ *ᵥ Y_n = (n : ℝ) • (Ch07.sampleCross Za Y₁ n ω).ofLp := by
        ext a
        have hsc : (∑ m ∈ Finset.range n, Y₁ m ω • Za m ω).ofLp a =
            ∑ m ∈ Finset.range n, Y₁ m ω * Za m ω a := by
          rw [euclideanSpace_sum_apply_c]; rfl
        simp only [Za_n, Y_n, Ch07.sampleCross, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact (Fin.sum_univ_eq_sum_range (fun m => Za m ω a * Y₁ m ω) n).trans
          (Finset.sum_congr rfl fun m _ => mul_comm _ _)
      have hβ : twoSLSMat X_n Za_n Y_n = (twoSLSEstimator Y₁ X Za n ω).ofLp := by
        unfold twoSLSMat twoSLSEstimator; dsimp only
        have h1' : X_nᵀ * Za_n * (Za_nᵀ * Za_n)⁻¹ * Za_nᵀ * X_n =
            (n : ℝ) • (sampleCrossMat X Za n ω * (sampleCrossMat Za Za n ω)⁻¹ * sampleCrossMat Za X n ω) := by
          calc _ = (X_nᵀ * Za_n) * (Za_nᵀ * Za_n)⁻¹ * (Za_nᵀ * X_n) := by simp only [Matrix.mul_assoc]
            _ = _ := by
                  rw [hXnZan, hZanZan, Ch07.matrix_smul_inv hn0, hZanXn,
                    smul_inv_smul_mul_c hn0]
        have h2' : (X_nᵀ * Za_n * (Za_nᵀ * Za_n)⁻¹ * Za_nᵀ) *ᵥ Y_n =
            (n : ℝ) • ((sampleCrossMat X Za n ω * (sampleCrossMat Za Za n ω)⁻¹) *ᵥ
              (Ch07.sampleCross Za Y₁ n ω).ofLp) := by
          rw [← Matrix.mulVec_mulVec, hZanY, hXnZan, hZanZan, Ch07.matrix_smul_inv hn0,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul,
            Matrix.mulVec_smul]
        rw [h1', h2', Ch07.matrix_smul_inv hn0, Matrix.smul_mulVec, Matrix.mulVec_smul,
          smul_smul, inv_mul_cancel₀ hn0, one_smul, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
      have he : ∀ i : Fin n,
          (Y_n - X_n *ᵥ twoSLSMat X_n Za_n Y_n) i = twoSLSResidual Y₁ X Za n i.1 ω := by
        intro i; dsimp only [Y_n, X_n, twoSLSResidual]; rw [hβ]
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        congr 1; exact Finset.sum_congr rfl fun d _ => mul_comm _ _
      simp only [sigmaHatSq2SLS, dotProduct, he, ← sq]
      congr 1; exact Fin.sum_univ_eq_sum_range (fun m => (twoSLSResidual Y₁ X Za n m ω) ^ 2) n
    have hdiff_id : cStatistic Y₁ X Za Zb n ω - cStarStatistic Y₁ X Za Zb n ω =
        -(rat_diff n ω * sarganStatistic Y₁ X Za n ω) := by
      unfold cStatistic cStarStatistic cStarMat
      dsimp only
      change sarganStatistic Y₁ X Z n ω - sarganStatistic Y₁ X Za n ω -
        (((Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n) ⬝ᵥ
            (projMat (stackCols Za_n Zb_n) *ᵥ
              (Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n)) -
          (Y_n - X_n *ᵥ twoSLSMat X_n Za_n Y_n) ⬝ᵥ
            (projMat Za_n *ᵥ (Y_n - X_n *ᵥ twoSLSMat X_n Za_n Y_n))) /
          ((n : ℝ)⁻¹ * ((Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n) ⬝ᵥ
            (Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n)))) = _
      rw [hSZ, hSZa]
      unfold sarganMat
      dsimp only
      rw [hden_Z, hden_Za]
      dsimp only [rat_diff]
      set num_Z := (Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n) ⬝ᵥ
        (projMat (stackCols Za_n Zb_n) *ᵥ (Y_n - X_n *ᵥ twoSLSMat X_n (stackCols Za_n Zb_n) Y_n))
      set num_a := (Y_n - X_n *ᵥ twoSLSMat X_n Za_n Y_n) ⬝ᵥ
        (projMat Za_n *ᵥ (Y_n - X_n *ᵥ twoSLSMat X_n Za_n Y_n))
      rw [sub_div]
      have hmul_div : (sigmaHatSq2SLS Y₁ X Za n ω / sigmaHatSq2SLS Y₁ X Z n ω) *
          (num_a / sigmaHatSq2SLS Y₁ X Za n ω) =
          num_a / sigmaHatSq2SLS Y₁ X Z n ω := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc sigmaHatSq2SLS Y₁ X Za n ω * (sigmaHatSq2SLS Y₁ X Z n ω)⁻¹ *
              (num_a * (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹)
            = num_a * (sigmaHatSq2SLS Y₁ X Za n ω * (sigmaHatSq2SLS Y₁ X Za n ω)⁻¹) *
                (sigmaHatSq2SLS Y₁ X Z n ω)⁻¹ := by ring
          _ = num_a * (sigmaHatSq2SLS Y₁ X Z n ω)⁻¹ := by rw [mul_inv_cancel₀ hst_ne, mul_one]
      calc num_Z / sigmaHatSq2SLS Y₁ X Z n ω - num_a / sigmaHatSq2SLS Y₁ X Za n ω -
            (num_Z / sigmaHatSq2SLS Y₁ X Z n ω - num_a / sigmaHatSq2SLS Y₁ X Z n ω)
          = (sigmaHatSq2SLS Y₁ X Za n ω / sigmaHatSq2SLS Y₁ X Z n ω) *
              (num_a / sigmaHatSq2SLS Y₁ X Za n ω) - num_a / sigmaHatSq2SLS Y₁ X Za n ω := by
                rw [hmul_div]; ring
        _ = -((1 - sigmaHatSq2SLS Y₁ X Za n ω / sigmaHatSq2SLS Y₁ X Z n ω) *
              (num_a / sigmaHatSq2SLS Y₁ X Za n ω)) := by ring
    simp only [Set.mem_ofPred_eq] at hω
    rw [hdiff_id] at hω
    exact hnot.2 hω
  -- Combine C - N = (C - C*) + (C* - N) →p 0!
  have hCN_inm : TendstoInMeasure P
      (fun n ω => cStatistic Y₁ X Za Zb n ω - neweyStatistic Y₁ X Za Zb n ω)
      atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hCCstar_inm hNCstar_inm)
    rw [add_zero] at hm
    exact hm.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  -- Measurability of cStatistic and C →d χ²_{ℓ_b}!
  have hC_aem : ∀ n, AEMeasurable (cStatistic Y₁ X Za Zb n) P := fun n => by
    have hSZ_aem : AEMeasurable (sarganStatistic Y₁ X Z n) P := by
      let qZe : Ω → Fin (ℓ_a + ℓ_b) → ℝ := fun ω =>
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun q => Z i ω q * twoSLSResidual Y₁ X Z n i ω
      have hres_Z : ∀ i, AEMeasurable (twoSLSResidual Y₁ X Z n i) P := fun i => by
        unfold twoSLSResidual
        refine (hY_aem i).sub ?_
        have heq : (fun ω => ⟪X i ω, twoSLSEstimator Y₁ X Z n ω⟫) =
            fun ω => ∑ d : Fin k, twoSLSEstimator Y₁ X Z n ω d * X i ω d := by
          ext ω; simp [PiLp.inner_apply]
        rw [heq]
        exact Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (h2sls_aem n d).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) d).measurable.comp_aemeasurable (hX_aem i))
      have hq : ∀ q, AEMeasurable (fun ω => qZe ω q) P := fun q => by
        simp only [qZe, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          ((PiLp.continuous_apply 2 (fun _ : Fin (ℓ_a + ℓ_b) => ℝ) q).measurable.comp_aemeasurable
            (hZ_aem i)).mul (hres_Z i)).const_mul _
      unfold sarganStatistic; dsimp only
      refine ((Finset.aemeasurable_fun_sum Finset.univ fun q₁ _ =>
        (hq q₁).mul (Finset.aemeasurable_fun_sum Finset.univ fun q₂ _ =>
          (hZZinv_aem n q₁ q₂).mul (hq q₂))).const_mul _).div (hσhat_aem n)
    have hSZa_aem : AEMeasurable (sarganStatistic Y₁ X Za n) P := by
      have hXa_a : ∀ r s, AEMeasurable (fun ω => sampleCrossMat X Za n ω r s) P :=
        fun r s => aemeasurable_sampleCrossMat_entry_c hX_aem hZa_aem n r s
      have haX_a : ∀ r s, AEMeasurable (fun ω => sampleCrossMat Za X n ω r s) P :=
        fun r s => aemeasurable_sampleCrossMat_entry_c hZa_aem hX_aem n r s
      have hMah_a : ∀ r s, AEMeasurable (fun ω => M_a_hat n ω r s) P := fun r s => by
        simp only [M_a_hat, Matrix.mul_apply]
        exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
            (hXa_a r d).mul (haainv_aem n d c)).mul (haX_a c s)
      have hMai_a : ∀ r s, AEMeasurable (fun ω => (M_a_hat n ω)⁻¹ r s) P :=
        fun r s => aemeasurable_matrix_inv_entry_c hMah_a r s
      have h2slsa_a : ∀ d, AEMeasurable (fun ω => twoSLSEstimator Y₁ X Za n ω d) P := fun d => by
        have hZaY_a : AEMeasurable (Ch07.sampleCross Za Y₁ n) P :=
          (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
            (hY_aem i).smul (hZa_aem i)).const_smul (n : ℝ)⁻¹
        simp only [twoSLSEstimator, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
            (Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
              (hMai_a d r).mul (hXa_a r c)).mul (haainv_aem n c a)).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a).measurable.comp_aemeasurable hZaY_a)
      have hresa_a : ∀ i, AEMeasurable (twoSLSResidual Y₁ X Za n i) P := fun i => by
        unfold twoSLSResidual
        refine (hY_aem i).sub ?_
        have heq : (fun ω => ⟪X i ω, twoSLSEstimator Y₁ X Za n ω⟫) =
            fun ω => ∑ d : Fin k, twoSLSEstimator Y₁ X Za n ω d * X i ω d := by
          ext ω; simp [PiLp.inner_apply]
        rw [heq]
        exact Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (h2slsa_a d).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) d).measurable.comp_aemeasurable (hX_aem i))
      let qZae : Ω → Fin ℓ_a → ℝ := fun ω =>
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun a => Za i ω a * twoSLSResidual Y₁ X Za n i ω
      have hqa : ∀ a, AEMeasurable (fun ω => qZae ω a) P := fun a => by
        simp only [qZae, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a).measurable.comp_aemeasurable
            (hZa_aem i)).mul (hresa_a i)).const_mul _
      have hst_a : AEMeasurable (sigmaHatSq2SLS Y₁ X Za n) P :=
        (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          (hresa_a i).pow_const 2).const_mul _
      unfold sarganStatistic; dsimp only
      exact ((Finset.aemeasurable_fun_sum Finset.univ fun a₁ _ =>
        (hqa a₁).mul (Finset.aemeasurable_fun_sum Finset.univ fun a₂ _ =>
          (haainv_aem n a₁ a₂).mul (hqa a₂))).const_mul _).div hst_a
    exact hSZ_aem.sub hSZa_aem
  have hC_rem : TendstoInMeasure P
      (fun n ω => cStatistic Y₁ X Za Zb n ω -
        (Z_R n ω).ofLp ⬝ᵥ ((V_hat_N n ω)⁻¹ *ᵥ (Z_R n ω).ofLp))
      atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hCN_inm hN_rem)
    rw [add_zero] at hm
    exact hm.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  refine ⟨fun hQ => ⟨wald_chiSq_slutsky_clt_c hℓb hσV₂_pd hZR_clt hVhatN_inm hVhatN_aem hN_aem hN_rem hQ,
      wald_chiSq_slutsky_clt_c hℓb hσV₂_pd hZR_clt hVhatN_inm hVhatN_aem hC_aem hC_rem hQ⟩,
    hCN_inm,
    fun {c α} hα => ⟨chiSq_tail_tendsto_of_clt hℓb
        (fun hQ => wald_chiSq_slutsky_clt_c hℓb hσV₂_pd hZR_clt hVhatN_inm hVhatN_aem hN_aem hN_rem hQ) hα,
      chiSq_tail_tendsto_of_clt hℓb
        (fun hQ => wald_chiSq_slutsky_clt_c hℓb hσV₂_pd hZR_clt hVhatN_inm hVhatN_aem hC_aem hC_rem hQ) hα⟩⟩

end Hansen_METRICS.Ch12
