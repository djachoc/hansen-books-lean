import Hansen_METRICS.Ch16.JohansenMomentReciprocal
import Hansen_METRICS.Ch16.JohansenNormalizedPencil

/-! The sample-root correspondence and the positive limit of the reciprocal pencil. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

abbrev MomentSquare (r d : ℕ) := Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ

/-- ECON Theorem 16.22. The exact sample numerator before balancing the rates. -/
def johansenUnbalancedNumerator {r d m : ℕ} (z : JohansenMomentBlocks r d m)
    (ε : ℝ) : MomentSquare r d :=
  Matrix.fromBlocks (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ) (ε • (z.1.2.1*z.2⁻¹*z.1.2.2ᵀ))
    (ε • (z.1.2.2*z.2⁻¹*z.1.2.1ᵀ)) (ε^2 • (z.1.2.2*z.2⁻¹*z.1.2.2ᵀ))

/-- ECON Theorem 16.22. The exact sample Gram before the stationary coordinates are balanced. -/
def johansenUnbalancedGram {r d m : ℕ} (z : JohansenMomentBlocks r d m) : MomentSquare r d :=
  Matrix.fromBlocks z.1.1.1 0 0 z.1.1.2

/-- ECON Theorem 16.22. An invertible recoding of the long-regressor columns preserves a normalized
generalized eigenfit, including its prescribed ordered roots. -/
theorem johansen_gram_pencil_recoded_fit {n m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin n) ι ℝ)
    (R V : Matrix ι ι ℝ) (hR : IsUnit R) (lam : ι → ℝ)
    (hNorm : Vᵀ*(johansenGramPencil U L).2*V = 1)
    (hEig : (johansenGramPencil U L).1*V = (johansenGramPencil U L).2*V*diagonal lam) :
    let W := R⁻¹*V
    Wᵀ*(johansenGramPencil U (L*R)).2*W = 1 ∧
      (johansenGramPencil U (L*R)).1*W = (johansenGramPencil U (L*R)).2*W*diagonal lam := by
  intro W
  have hRW : R*W = V :=
    Matrix.mul_nonsing_inv_cancel_left R V ((Matrix.isUnit_iff_isUnit_det _).1 hR)
  rw [johansen_gram_pencil_recoding]
  constructor
  · calc
      _ = (R*W)ᵀ*(johansenGramPencil U L).2*(R*W) := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hRW,hNorm]
  · calc
      _ = Rᵀ*((johansenGramPencil U L).1*(R*W)) := by simp only [Matrix.mul_assoc]
      _ = Rᵀ*((johansenGramPencil U L).2*(R*W)*diagonal lam) := by rw [hRW,hEig]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- ECON Theorem 16.22. The sample reciprocal matrix has exactly the reciprocal rescaled roots
of the normalized moment pencil. -/
theorem johansen_moment_reciprocal_sample_roots {m r d : ℕ}
    (n : ℕ) (hn : 0 < n) (z : JohansenMomentBlocks r d m)
    (V : MomentSquare r d) (lam : Fin (r+d) → ℝ) (hNonneg : ∀ j, 0 ≤ lam j)
    (hNorm : Vᵀ*(johansenUnbalancedGram z)*V = 1)
    (hEig : (johansenUnbalancedNumerator z (Real.sqrt (n:ℝ))⁻¹)*V =
      (johansenUnbalancedGram z)*V*diagonal (lam ∘ finSumFinEquiv)) :
    matrixDetSamples (r+d) (johansenMomentReciprocal (Real.sqrt (n:ℝ))⁻¹ z) =
      rootDetSamples (fun j => (1+(n:ℝ)*lam j)⁻¹) := by
  let ε := (Real.sqrt (n:ℝ))⁻¹
  let Q := johansenUnbalancedNumerator z ε
  let G := johansenUnbalancedGram z
  let T := johansenStationaryScale (i := Fin r) (j := Fin d) ε
  let W := T⁻¹ * V
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : ε ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hnR).ne'
  have hScale : (n:ℝ)*ε^2 = 1 := by
    dsimp only [ε]
    rw [inv_pow,Real.sq_sqrt hnR.le,mul_inv_cancel₀ hnR.ne']
  have hN : Tᵀ*G*T = johansenMomentGram ε z := by
    simp only [T,G,johansenMomentGram,johansenUnbalancedGram,johansenStationaryScale,
      Matrix.fromBlocks_transpose,Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_zero,
      Matrix.fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      Matrix.zero_mul,Matrix.mul_zero,smul_zero,zero_add,add_zero,smul_smul,pow_two]
  have hM : Tᵀ*((n:ℝ) • Q+G)*T = johansenMomentNumerator z+johansenMomentGram ε z := by
    rw [← hN]
    exact johansen_rate_balanced_pencil _ _ _ _ G hScale
  have hT : IsUnit T := johansenStationaryScale_isUnit hε
  obtain ⟨_,hW,hVec⟩ := johansen_reciprocal_diagonalization Q G T V
    (lam ∘ finSumFinEquiv) (Nat.cast_nonneg n) hT hNorm hEig (fun j => hNonneg _)
  have hE : johansenMomentReciprocal ε z*W =
      W*diagonal ((fun j => (1+(n:ℝ)*lam j)⁻¹) ∘ finSumFinEquiv) := by
    rw [hM,hN] at hVec
    exact hVec
  exact matrixDetSamples_of_diagonalization finSumFinEquiv.symm _ W hW _ hE

/-- ECON Theorem 16.22. The limiting Schur numerator is positive semidefinite. -/
theorem johansen_moment_schur_posSemidef {r d m : ℕ}
    (z : JohansenMomentBlocks r d m) (hH : z.2.PosDef)
    (hA : IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)) :
    let A := z.1.2.1*z.2⁻¹*z.1.2.1ᵀ
    let B := z.1.2.1*z.2⁻¹*z.1.2.2ᵀ
    let C := z.1.2.2*z.2⁻¹*z.1.2.1ᵀ
    let D := z.1.2.2*z.2⁻¹*z.1.2.2ᵀ
    (D-C*A⁻¹*B).PosSemidef := by
  intro A B C D
  let L := Matrix.fromRows z.1.2.1 z.1.2.2
  let W := Matrix.fromRows (-(A⁻¹*B)) (1 : Matrix (Fin d) (Fin d) ℝ)
  let Q := johansenMomentNumerator z
  have hQ : Q = L*z.2⁻¹*Lᵀ := by
    rw [show L*z.2⁻¹ = Matrix.fromRows (z.1.2.1*z.2⁻¹) (z.1.2.2*z.2⁻¹) from
      Matrix.fromRows_mul _ _ _]
    rw [show Lᵀ = Matrix.fromCols z.1.2.1ᵀ z.1.2.2ᵀ from Matrix.transpose_fromRows _ _]
    exact (Matrix.fromRows_mul_fromCols _ _ _ _).symm
  have hp : Q.PosSemidef := by
    rw [hQ]
    have h := hH.inv.posSemidef.conjTranspose_mul_mul_same Lᵀ
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using h
  have hA' : IsUnit A := hA
  have hAdet := (Matrix.isUnit_iff_isUnit_det _).1 hA'
  have hQW : Q*W = Matrix.fromRows (0 : Matrix (Fin r) (Fin d) ℝ) (D-C*A⁻¹*B) := by
    change Matrix.fromBlocks A B C D * W = _
    dsimp only [W]
    rw [Matrix.fromBlocks_mul_fromRows]
    have ha : A*(A⁻¹*B) = B := by
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hAdet,Matrix.one_mul]
    rw [Matrix.mul_neg,Matrix.mul_neg,ha,Matrix.mul_one,Matrix.mul_one,neg_add_cancel,
      ← Matrix.mul_assoc C A⁻¹ B]
    congr 1
    abel_nf
  have hGram : Wᵀ*Q*W = D-C*A⁻¹*B := by
    rw [Matrix.mul_assoc,hQW]
    dsimp only [W]
    rw [Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows,
      Matrix.mul_zero,Matrix.transpose_one,Matrix.one_mul,zero_add]
  rw [← hGram]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hp.conjTranspose_mul_mul_same W

/-- ECON Theorem 16.22. The balanced limiting pencil is nonsingular, with its stationary reciprocal
roots equal to zero and the remaining positive roots encoding the Schur trace. -/
theorem johansen_moment_reciprocal_limit_roots {m r d : ℕ}
    (z : JohansenMomentBlocks r d m) (hH : z.2.PosDef) (hG : z.1.1.2.PosDef)
    (hA : IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)) :
    let A := z.1.2.1*z.2⁻¹*z.1.2.1ᵀ
    let B := z.1.2.1*z.2⁻¹*z.1.2.2ᵀ
    let C := z.1.2.2*z.2⁻¹*z.1.2.1ᵀ
    let D := z.1.2.2*z.2⁻¹*z.1.2.2ᵀ
    IsUnit (johansenMomentNumerator z+johansenMomentGram 0 z) ∧
      ∃ u ∈ orderedUnitRoots (r+d),
        matrixDetSamples (r+d) (johansenMomentReciprocal 0 z) = rootDetSamples u ∧
        (∀ j : Fin d, 0 < u (Fin.natAdd r j)) ∧
        (∑ j : Fin d, ((u (Fin.natAdd r j))⁻¹ - 1)) =
          Matrix.trace (z.1.1.2⁻¹*(D-C*A⁻¹*B)) := by
  intro A B C D
  let G := z.1.1.2
  have hK := johansen_moment_schur_posSemidef z hH hA
  have hN : johansenMomentGram 0 z =
      Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0 G := by
    simp only [johansenMomentGram,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_smul,G]
  have hM : johansenMomentNumerator z+johansenMomentGram 0 z =
      Matrix.fromBlocks A B C (D+G) := by
    rw [hN,johansenMomentNumerator,Matrix.fromBlocks_add]
    simp only [add_zero,A,B,C,D]
  simp only [johansenMomentReciprocal]
  rw [hM,hN]
  exact johansen_reciprocal_limit_readout A B C D G hA hG hK

end Hansen_METRICS.Ch16
