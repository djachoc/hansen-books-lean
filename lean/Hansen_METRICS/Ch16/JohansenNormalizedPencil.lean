import Hansen_METRICS.Ch07.ConsistencyAndCLT
import Hansen_METRICS.Ch16.JohansenSampleBlocks
import Hansen_METRICS.Ch16.JohansenSpectralLimit

/-! Exact normalized blocks of the residualized Johansen sample pencil. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The response projection and long-design Gram defining a sample pencil. -/
def johansenGramPencil {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin n) ι ℝ) :
    Matrix ι ι ℝ × Matrix ι ι ℝ :=
  (Lᵀ*U*(Uᵀ*U)⁻¹*Uᵀ*L,Lᵀ*L)

/-- ECON Theorem 16.22. A nonsingular long-design recoding acts by congruence on both pencil blocks. -/
theorem johansen_gram_pencil_recoding {n m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin n) ι ℝ)
    (R : Matrix ι ι ℝ) :
    johansenGramPencil U (L*R) =
      (Rᵀ*(johansenGramPencil U L).1*R,Rᵀ*(johansenGramPencil U L).2*R) := by
  simp only [johansenGramPencil,Matrix.transpose_mul,Matrix.mul_assoc]

private theorem johansen_gram_pencil_response_scale {n m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin n) ι ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    johansenGramPencil (c • U) L = johansenGramPencil U L := by
  have hG : (c • U)ᵀ * (c • U) = (c*c) • (Uᵀ*U) := by
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : c*((c*c)⁻¹*c) = 1 := by
    rw [mul_comm (c*c)⁻¹ c,← mul_assoc,mul_inv_cancel₀ (mul_ne_zero hc hc)]
  rw [johansenGramPencil,johansenGramPencil,hG,
    Hansen_METRICS.Ch07.matrix_smul_inv (mul_ne_zero hc hc)]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,one_smul]

private theorem johansen_orthogonal_residual {n r d : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (hS : IsUnit (Sᵀ*S)) :
    Sᵀ*(johansenResidualizer S*X) = 0 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hS
  have h0 : Sᵀ * (S*(Sᵀ*S)⁻¹*Sᵀ) = ((Sᵀ*S)*(Sᵀ*S)⁻¹)*Sᵀ := by
    simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,johansenResidualizer,Matrix.mul_sub,Matrix.mul_one,h0,
    Matrix.mul_nonsing_inv _ hd,Matrix.one_mul,sub_self,Matrix.zero_mul]

private theorem johansen_scalar_identity_isUnit {r : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin r) (Fin r) ℝ)) := by
  exact isUnit_of_mul_isUnit_left (show IsUnit
    ((c • (1 : Matrix (Fin r) (Fin r) ℝ)) * (c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ))) by
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ hc,one_smul]
      exact isUnit_one)

/-- ECON Theorem 16.22. The normalized residualized Johansen pencil has an exactly block-diagonal
long Gram. Its numerator is the Gram of the stationary and integrated
response scores with the two different normalizations. -/
theorem johansen_normalized_residualized_sample_pencil {n m r d : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 0 < n)
    (Z : Matrix (Fin n) ι ℝ) (U₀ : Matrix (Fin n) (Fin m) ℝ)
    (S₀ : Matrix (Fin n) (Fin r) ℝ) (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hS : IsUnit ((johansenResidualizer Z*S₀)ᵀ*(johansenResidualizer Z*S₀))) :
    let c := (n:ℝ)⁻¹
    let ε := (Real.sqrt (n:ℝ))⁻¹
    let M := johansenResidualizer Z
    let U := M*U₀
    let S := M*S₀
    let X := M*X₀
    let Xc := johansenResidualizer S*X
    let L := Matrix.fromCols S X
    let R₀ := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (-((Sᵀ*S)⁻¹*Sᵀ*X)) 0
      (1 : Matrix (Fin d) (Fin d) ℝ)
    let R₁ := Matrix.fromBlocks (ε • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
      (c • (1 : Matrix (Fin d) (Fin d) ℝ))
    let R := R₀*R₁
    let H := c • (Uᵀ*U)
    let A := c • (Sᵀ*U)
    let B := c • (Xcᵀ*U)
    let Gs := c • (Sᵀ*S)
    let Gx := c^2 • (Xcᵀ*Xc)
    IsUnit R ∧
      johansenGramPencil U (L*R) =
      (Matrix.fromBlocks (A*H⁻¹*Aᵀ) (ε • (A*H⁻¹*Bᵀ)) (ε • (B*H⁻¹*Aᵀ)) (ε^2 • (B*H⁻¹*Bᵀ)),
        Matrix.fromBlocks Gs 0 0 Gx) := by
  intro c ε M U S X Xc L R₀ R₁ R H A B Gs Gx
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : ε ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hnR).ne'
  have hc : c ≠ 0 := inv_ne_zero hnR.ne'
  have hεc : ε*ε = c := by
    dsimp only [ε,c]
    rw [← pow_two,inv_pow,Real.sq_sqrt hnR.le]
  have hU₀ : IsUnit R₀ := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,isUnit_one⟩
  have hU₁ : IsUnit R₁ := Matrix.isUnit_fromBlocks_zero₂₁.mpr
    ⟨johansen_scalar_identity_isUnit hε,johansen_scalar_identity_isUnit hc⟩
  refine ⟨hU₀.mul hU₁,?_⟩
  have hC : Sᵀ*Xc = 0 := johansen_orthogonal_residual S X hS
  have hCt : Xcᵀ*S = 0 := by
    have hh := congrArg Matrix.transpose hC
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using hh
  have hL₀ : L*R₀ = Matrix.fromCols S Xc := by
    dsimp only [L,R₀]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.mul_neg]
    congr 1
    change -(S*((Sᵀ*S)⁻¹*Sᵀ*X))+X = (1-S*(Sᵀ*S)⁻¹*Sᵀ)*X
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_add_neg,add_comm]
    simp only [Matrix.mul_assoc]
  have hL : L*R = Matrix.fromCols (ε • S) (c • Xc) := by
    change L*(R₀*R₁) = _
    rw [← Matrix.mul_assoc,hL₀]
    dsimp only [R₁]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero,Matrix.mul_smul,Matrix.mul_one,add_zero,zero_add]
  let N := L*R
  have hH : (ε • U)ᵀ*(ε • U) = H := by
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hεc,H]
  have hCross : Nᵀ*(ε • U) = Matrix.fromRows A (ε • B) := by
    change (L*R)ᵀ*(ε • U) = _
    rw [hL,Matrix.transpose_fromCols,Matrix.fromRows_mul]
    simp only [A,B,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hεc]
  rw [← johansen_gram_pencil_response_scale U (L*R) hε]
  apply Prod.ext
  · change Nᵀ*(ε • U)*((ε • U)ᵀ*(ε • U))⁻¹*(ε • U)ᵀ*N = _
    have hTr : (ε • U)ᵀ*N = (Nᵀ*(ε • U))ᵀ := by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = (Nᵀ*(ε • U))*H⁻¹*((ε • U)ᵀ*N) := by simp only [hH,Matrix.mul_assoc]
      _ = _ := by
        rw [hTr,hCross,Matrix.fromRows_mul,Matrix.transpose_fromRows,Matrix.fromRows_mul_fromCols]
        simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  · change (L*R)ᵀ*(L*R) = _
    rw [hL,Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols]
    simp only [Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hC,hCt,
      smul_zero,hεc,Gs,Gx,pow_two]

end Hansen_METRICS.Ch16
