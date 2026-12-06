import Hansen_METRICS.Ch11.RRRPrincipalComponentsAndWishart

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.21. The orthogonal residualization matrix for the lagged
differences and intercept columns. -/
def vecmResidualizer {n l : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ

/-- ECON Theorem 16.21. Residual cross moments use the effective sample size. -/
def vecmResidualMoment {n m l : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ)
    (A B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (n : ℝ)⁻¹ • ((vecmResidualizer Z * A)ᵀ * (vecmResidualizer Z * B))

/-- ECON Theorem 16.21. The Gaussian VECM maximum uses the top normalized
generalized eigenvectors of the residual moment pencil. Positive definite
unrestricted residual covariance ensures a finite maximum. Identical full-rank
response and level residuals can have positive marginal Gram matrices with
zero joint regression residual and unbounded Gaussian likelihood. -/
theorem theorem_16_21 {n m l r : ℕ}
    (hn : 0 < n) (hr : 1 ≤ r) (hrm : r ≤ m)
    (Y X : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin l) ℝ)
    (hZ : (Zᵀ * Z).PosDef)
    (hX : ((vecmResidualizer Z * X)ᵀ * (vecmResidualizer Z * X)).PosDef)
    (hE : (let U₀ := vecmResidualizer Z * Y
      let U₁ := vecmResidualizer Z * X
      U₀ᵀ * U₀ - U₀ᵀ * U₁ * (U₁ᵀ * U₁)⁻¹ * U₁ᵀ * U₀).PosDef) :
    let S00 := vecmResidualMoment Z Y Y
    let S01 := vecmResidualMoment Z Y X
    let S10 := vecmResidualMoment Z X Y
    let S11 := vecmResidualMoment Z X X
    ∃ (lam : Fin m → ℝ) (V : Matrix (Fin m) (Fin m) ℝ),
      Antitone lam ∧ (∀ i, 0 ≤ lam i ∧ lam i < 1) ∧ IsUnit V ∧
      Vᵀ * S11 * V = 1 ∧ (S10 * S00⁻¹ * S01) * V = S11 * V * diagonal lam ∧
      let β := V.submatrix id (Fin.castLE hrm)
      let α := S01 * β
      let C := (Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * β * αᵀ)
      let E := Y - X * β * αᵀ - Z * C
      let Sigma := (n : ℝ)⁻¹ • (Eᵀ * E)
      βᵀ * S11 * β = 1 ∧ Sigma.PosDef ∧
      Hansen_METRICS.Ch11.rrrGaussianLogLik Y X Z α β C Sigma⁻¹ =
        -((n : ℝ) * (m : ℝ) / 2) * (Real.log (2*Real.pi) + 1) -
          ((n : ℝ)/2) * Real.log S00.det -
          ((n : ℝ)/2) * ∑ j : Fin r, Real.log (1 - lam (Fin.castLE hrm j)) ∧
      ∀ (a b : Matrix (Fin m) (Fin r) ℝ) (c : Matrix (Fin l) (Fin m) ℝ)
          (P : Matrix (Fin m) (Fin m) ℝ), P.PosDef →
        Hansen_METRICS.Ch11.rrrGaussianLogLik Y X Z a b c P ≤
          Hansen_METRICS.Ch11.rrrGaussianLogLik Y X Z α β C Sigma⁻¹ := by
  classical
  let U₀ := vecmResidualizer Z * Y
  let U₁ := vecmResidualizer Z * X
  let G00 := U₀ᵀ * U₀
  let G01 := U₀ᵀ * U₁
  let G10 := U₁ᵀ * U₀
  let G11 := U₁ᵀ * U₁
  have hE' : (let M_Z : Matrix (Fin n) (Fin n) ℝ := 1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ
    let Yt := M_Z * Y
    let Xt := M_Z * X
    Ytᵀ * Yt - Ytᵀ * Xt * (Xtᵀ * Xt)⁻¹ * Xtᵀ * Yt).PosDef := hE
  obtain ⟨h00, lam, V, hOrder, hRange, hInv, hV, hEig, hRest⟩ :=
    Hansen_METRICS.Ch11.theorem_11_7 hn hr hrm hrm Y X Z hZ hX hE'
  let G := V.submatrix id (Fin.castLE hrm)
  let A := G01 * G
  let C₀ := (Zᵀ * Z)⁻¹ * Zᵀ * (Y - X * G * Aᵀ)
  let E₀ := Y - X * G * Aᵀ - Z * C₀
  let Sigma₀ := (n : ℝ)⁻¹ • (E₀ᵀ * E₀)
  rcases hRest with ⟨hG, hSigma, _, hVal, hMax, _⟩
  change G00.PosDef at h00
  change Vᵀ * G11 * V = 1 at hV
  change (G10 * G00⁻¹ * G01) * V = G11 * V * diagonal lam at hEig
  change Gᵀ * G11 * G = 1 at hG
  change Sigma₀.PosDef at hSigma
  change Hansen_METRICS.Ch11.rrrGaussianLogLik Y X Z A G C₀ Sigma₀⁻¹ =
    -((n : ℝ)*(m : ℝ)/2)*(Real.log (2*Real.pi) - Real.log (n : ℝ) + 1) -
      ((n : ℝ)/2)*Real.log G00.det -
      ((n : ℝ)/2)*∑ j : Fin r, Real.log (1 - lam (Fin.castLE hrm j)) at hVal
  let d : ℝ := Real.sqrt n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d := Real.sqrt_pos.mpr hnR
  have hd2 : d*d = (n : ℝ) := by
    simpa only [← pow_two] using Real.sq_sqrt hnR.le
  have hsc : d*((n : ℝ)⁻¹*d) = 1 := by
    rw [show d*((n : ℝ)⁻¹*d) = (n : ℝ)⁻¹ * (d*d) by ring, hd2, inv_mul_cancel₀ hnR.ne']
  have hsc' : d*(n : ℝ)⁻¹ = d⁻¹ := by
    rw [← hd2]
    field_simp [hd.ne']
  have hdinv : IsUnit (d : ℝ) := isUnit_iff_ne_zero.mpr hd.ne'
  have hnorm {t : ℕ} (B : Matrix (Fin m) (Fin t) ℝ) (hB : Bᵀ * G11 * B = 1) :
      (d • B)ᵀ * ((n : ℝ)⁻¹ • G11) * (d • B) = 1 := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB]
    rw [hsc, one_smul]
  have hinv : ((n : ℝ)⁻¹ • G00)⁻¹ = (n : ℝ) • G00⁻¹ := by
    let _ : Invertible ((n : ℝ)⁻¹) := invertibleOfNonzero (inv_ne_zero hnR.ne')
    rw [Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp h00.isUnit),
      invOf_eq_inv, inv_inv]
  have hEig' : (((n : ℝ)⁻¹ • G10) * ((n : ℝ)⁻¹ • G00)⁻¹ * ((n : ℝ)⁻¹ • G01)) *
      (d • V) = ((n : ℝ)⁻¹ • G11) * (d • V) * diagonal lam := by
    rw [hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hnR.ne', mul_one]
    rw [hEig]
  have hSub : (d • V).submatrix id (Fin.castLE hrm) = d • G := rfl
  have hA : (n : ℝ)⁻¹ • G01 * (d • G) = d⁻¹ • A := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc', A]
  have hCoef : X * (d • G) * (d⁻¹ • A)ᵀ = X * G * Aᵀ := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hd.ne', one_smul]
  have hLike (P : Matrix (Fin m) (Fin m) ℝ) :
      Hansen_METRICS.Ch11.rrrGaussianLogLik Y X Z (d⁻¹ • A) (d • G) C₀ P =
        Hansen_METRICS.Ch11.rrrGaussianLogLik Y X Z A G C₀ P := by
    simp only [Hansen_METRICS.Ch11.rrrGaussianLogLik, hCoef]
  have hLog : Real.log (((n : ℝ)⁻¹ • G00).det) =
      Real.log G00.det - (m : ℝ)*Real.log (n : ℝ) := by
    rw [Matrix.det_smul, Fintype.card_fin,
      Real.log_mul (pow_ne_zero _ (inv_ne_zero hnR.ne')) h00.det_pos.ne',
      Real.log_pow, Real.log_inv]
    ring
  change ∃ (lam : Fin m → ℝ) (V : Matrix (Fin m) (Fin m) ℝ), _
  have hScaledUnit : IsUnit (d • V) := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [Matrix.det_smul]
    exact (hdinv.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).1 hInv)
  refine ⟨lam, d • V, hOrder, hRange, hScaledUnit, hnorm V hV, hEig', ?_⟩
  dsimp only [vecmResidualMoment]
  rw [hSub, hA, hCoef]
  change _ ∧ Sigma₀.PosDef ∧ _ ∧ _
  refine ⟨hnorm G hG, hSigma, ?_, ?_⟩
  · rw [hLike, hVal, hLog]
    ring
  · intro a b c P hP
    rw [hLike]
    exact hMax a b c P hP

/-- ECON Theorem 16.21. With rank zero the level regressor block is absent,
and the Gaussian profile has the same expression with the empty eigenvalue sum. -/
theorem johansen_rank_zero_profile {n m l : ℕ} (hn : 0 < n)
    (Y X : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin l) ℝ)
    (hZ : (Zᵀ * Z).PosDef) (hS : (vecmResidualMoment Z Y Y).PosDef) :
    let C := (Zᵀ * Z)⁻¹ * Zᵀ * Y
    let S := vecmResidualMoment Z Y Y
    Hansen_METRICS.Ch11.rrrGaussianLogLik (r := 0) Y X Z 0 0 C S⁻¹ =
      -((n : ℝ)*(m : ℝ)/2)*(Real.log (2*Real.pi)+1) -
        ((n : ℝ)/2)*Real.log S.det ∧
    ∀ (c : Matrix (Fin l) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ), P.PosDef →
      Hansen_METRICS.Ch11.rrrGaussianLogLik (r := 0) Y X Z 0 0 c P ≤
        Hansen_METRICS.Ch11.rrrGaussianLogLik (r := 0) Y X Z 0 0 C S⁻¹ := by
  let C := (Zᵀ * Z)⁻¹ * Zᵀ * Y
  let R := vecmResidualizer Z * Y
  let S := vecmResidualMoment Z Y Y
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change S.PosDef at hS
  have hR : R = Y-Z*C := by
    unfold R C vecmResidualizer
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hSZ := (Matrix.isUnit_iff_isUnit_det _).mp hZ.isUnit
  have hZR : Zᵀ * R = 0 := by
    rw [hR, Matrix.mul_sub, ← Matrix.mul_assoc]
    unfold C
    rw [← Matrix.mul_assoc (Zᵀ * Z) ((Zᵀ * Z)⁻¹ * Zᵀ) Y,
      ← Matrix.mul_assoc (Zᵀ * Z) ((Zᵀ * Z)⁻¹) Zᵀ,
      Matrix.mul_nonsing_inv _ hSZ, Matrix.one_mul, sub_self]
  have hRZ : Rᵀ * Z = 0 := by
    have hz := congrArg Matrix.transpose hZR
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using hz
  have hSS : Rᵀ*R = (n : ℝ) • S := by
    change Rᵀ*R = (n : ℝ) • ((n : ℝ)⁻¹ • (Rᵀ*R))
    rw [smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hLog : Real.log (S⁻¹).det = -Real.log S.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv]
  have hT : (S⁻¹ * (Rᵀ*R)).trace = (n : ℝ)*(m : ℝ) := by
    rw [hSS, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hunit, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
  have hEmpty (a b : Matrix (Fin m) (Fin 0) ℝ) : X*b*aᵀ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
  have hValue :
      Hansen_METRICS.Ch11.rrrGaussianLogLik (r := 0) Y X Z 0 0 C S⁻¹ =
        -((n : ℝ)*(m : ℝ)/2)*(Real.log (2*Real.pi)+1) -
          ((n : ℝ)/2)*Real.log S.det := by
    rw [Hansen_METRICS.Ch11.rrrGaussianLogLik]
    simp only [hEmpty, sub_zero]
    rw [← hR, hLog, hT]
    ring
  refine ⟨hValue, ?_⟩
  intro c P hP
  let H := Z * (C-c)
  have hE : Y-Z*c = R+H := by
    rw [hR]
    simp only [H, Matrix.mul_sub]
    abel
  have hRH : Rᵀ * H = 0 := by
    dsimp [H]
    rw [← Matrix.mul_assoc, hRZ, Matrix.zero_mul]
  have hHR : Hᵀ * R = 0 := by
    have hh := congrArg Matrix.transpose hRH
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using hh
  have hGram : (Y-Z*c)ᵀ * (Y-Z*c) = Rᵀ*R + Hᵀ*H := by
    rw [hE]
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, hRH, hHR,
      add_zero, zero_add]
  have hTrace : 0 ≤ (P * (Hᵀ*H)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P*Hᵀ) H, ← Matrix.mul_assoc]
    have hh := (hP.posSemidef.mul_mul_conjTranspose_same H).trace_nonneg
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hProf := (Hansen_METRICS.Ch11.gaussianPrecisionProfileMax hS hP).1
  rw [hLog] at hProf
  have hb := mul_le_mul_of_nonneg_left hProf (by positivity : 0 ≤ (n : ℝ)/2)
  rw [hValue, Hansen_METRICS.Ch11.rrrGaussianLogLik]
  simp only [hEmpty, sub_zero]
  rw [hGram, Matrix.mul_add, Matrix.trace_add, hSS, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  linarith only [hb, hTrace]

end Hansen_METRICS.Ch16
