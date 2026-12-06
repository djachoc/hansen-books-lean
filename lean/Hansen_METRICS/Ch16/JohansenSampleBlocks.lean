import Hansen_METRICS.Ch16.JohansenTraceApproximation
import Hansen_METRICS.Ch16.JohansenLikelihood
import Hansen_METRICS.Ch16.GrangerFilter

/-! Regression identities for the short-run residualized Johansen pencil. -/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix
namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Orthogonal residualization on an arbitrary finite nuisance index set. -/
def johansenResidualizer {n : ℕ} {l : Type*} [Fintype l] [DecidableEq l]
    (Z : Matrix (Fin n) l ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1-Z*(Zᵀ*Z)⁻¹*Zᵀ

private theorem johansen_residualizer_annihilates {n : ℕ} {l : Type*}
    [Fintype l] [DecidableEq l] (Z : Matrix (Fin n) l ℝ) (hZ : IsUnit (Zᵀ*Z)) :
    johansenResidualizer Z * Z = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hZ
  have he : Z * (Zᵀ*Z)⁻¹ * Zᵀ * Z = Z := calc
    _ = Z * ((Zᵀ*Z)⁻¹ * (Zᵀ*Z)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [johansenResidualizer, Matrix.sub_mul, Matrix.one_mul, he, sub_self]

/-- ECON Theorem 16.22. The residualized response cross moment contains
the residualized stationary cross moment times the structural loading. -/
theorem johansen_fwl_sample_cross {n m r d : ℕ} {l : Type*} [Fintype l] [DecidableEq l]
    (Z : Matrix (Fin n) l ℝ) (hZ : IsUnit (Zᵀ*Z))
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin m) (Fin r) ℝ) (L : Matrix l (Fin m) ℝ)
    (U E : Matrix (Fin n) (Fin m) ℝ) (hU : U = S*Aᵀ + Z*L + E) :
    let M := johansenResidualizer Z
    (M*X)ᵀ*(M*U) = ((M*X)ᵀ*(M*S))*Aᵀ + (M*X)ᵀ*(M*E) := by
  intro M
  have hMZ : M*Z = 0 := johansen_residualizer_annihilates Z hZ
  have hMU : M*U = (M*S)*Aᵀ + M*E := by
    rw [hU, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc M S,
      ← Matrix.mul_assoc M Z, hMZ, Matrix.zero_mul, add_zero]
  rw [hMU, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

/-- ECON Theorem 16.22. The short-run sample design including the chosen unrestricted intercept. -/
def johansenShortDesign {m : ℕ} (n p : ℕ) (model : JohansenDeterministic)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) ((Fin p × Fin m) ⊕ Fin model.shortColumns) ℝ :=
  fun i => Sum.elim (fun j =>
    (Y ((i.val:ℤ)+p+1-j.1.val-1)-Y ((i.val:ℤ)+p+1-j.1.val-2)).ofLp j.2) (fun _ => 1)

/-- ECON Theorem 16.22. The lagged levels and any restricted deterministic column. -/
def johansenLongDesign {m : ℕ} (n p : ℕ) (model : JohansenDeterministic)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin (m+model.longColumns)) ℝ :=
  fun i j => if hj : j.val < m then (Y ((i.val:ℤ)+p+1-1)).ofLp ⟨j.val,hj⟩ else
    match model with
    | .restrictedIntercept => 1
    | .restrictedTrend => (((i.val:ℤ)+p+1-1 : ℤ) : ℝ)
    | _ => 0

/-- ECON Theorem 16.22. The contemporaneous response differences. -/
def johansenResponse {m : ℕ} (n p : ℕ) (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j => (Y ((i.val:ℤ)+p+1)-Y ((i.val:ℤ)+p+1-1)).ofLp j

/-- ECON Theorem 16.22. Exact finite-sample blocks of the Johansen pencil. -/
theorem johansenSamplePencil_blocks {m : ℕ} (n p : ℕ) (model : JohansenDeterministic)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    let M := johansenResidualizer (johansenShortDesign n p model Y)
    let U₀ := M * johansenResponse n p Y
    let U₁ := M * johansenLongDesign n p model Y
    johansenSamplePencil n p model Y =
      (U₁ᵀ*U₀*(U₀ᵀ*U₀)⁻¹*U₀ᵀ*U₁,U₁ᵀ*U₁) := rfl

private theorem johansen_matrix_transpose_unit {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : IsUnit H) : IsUnit Hᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det H).1 hH

/-- ECON Theorem 16.22. The finite response projection is invariant to nonsingular response
rescaling. Long-column recoding acts by congruence on both pencil blocks. -/
theorem johansen_pencil_congr_sample {n m k : ℕ}
    (U₀ : Matrix (Fin n) (Fin m) ℝ) (U₁ : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hH : IsUnit H) :
    let Q (X : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :=
      Zᵀ*X*(Xᵀ*X)⁻¹*Xᵀ*Z
    (Q (U₀*H) (U₁*R), (U₁*R)ᵀ*(U₁*R)) =
      (Rᵀ * Q U₀ U₁ * R, Rᵀ * (U₁ᵀ*U₁) * R) := by
  intro Q
  apply Prod.ext
  · have hHt := (Matrix.isUnit_iff_isUnit_det _).1 (johansen_matrix_transpose_unit hH)
    have hHd := (Matrix.isUnit_iff_isUnit_det _).1 hH
    have hProj : (U₀*H)*((U₀*H)ᵀ*(U₀*H))⁻¹*(U₀*H)ᵀ =
        U₀*(U₀ᵀ*U₀)⁻¹*U₀ᵀ := by
      rw [Matrix.transpose_mul,
        show Hᵀ*U₀ᵀ*(U₀*H) = (Hᵀ*(U₀ᵀ*U₀))*H by simp only [Matrix.mul_assoc],
        Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      calc
        _ = U₀*(H*H⁻¹)*(U₀ᵀ*U₀)⁻¹*((Hᵀ)⁻¹*Hᵀ)*U₀ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [Matrix.mul_nonsing_inv _ hHd, Matrix.nonsing_inv_mul _ hHt,
            Matrix.mul_one, Matrix.mul_one]
    change Q (U₀*H) (U₁*R) = Rᵀ * Q U₀ U₁ * R
    dsimp only [Q]
    calc
      _ = Rᵀ * U₁ᵀ * ((U₀*H)*((U₀*H)ᵀ*(U₀*H))⁻¹*(U₀*H)ᵀ) * U₁ * R := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hProj]; simp only [Matrix.mul_assoc]
  · change (U₁*R)ᵀ*(U₁*R) = _
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- ECON Theorem 16.22. Normalized generalized eigenvector fits transfer across an invertible
congruence. -/
theorem johansen_pencil_congr_fit {k : ℕ}
    (Q G R V : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ)
    (hR : IsUnit R) (hG : Vᵀ*G*V = 1) (hQ : Q*V = G*V*diagonal lam) :
    let W := R⁻¹ * V
    Wᵀ*(Rᵀ*G*R)*W = 1 ∧ (Rᵀ*Q*R)*W = (Rᵀ*G*R)*W*diagonal lam := by
  intro W
  have hRW : R*W = V :=
    Matrix.mul_nonsing_inv_cancel_left R V ((Matrix.isUnit_iff_isUnit_det _).1 hR)
  refine ⟨?_,?_⟩
  · calc
      _ = (R*W)ᵀ*G*(R*W) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hRW,hG]
  · calc
      _ = Rᵀ*(Q*(R*W)) := by simp only [Matrix.mul_assoc]
      _ = Rᵀ*(G*(R*W)*diagonal lam) := by rw [hRW,hQ]
      _ = _ := by simp only [Matrix.mul_assoc]

end Hansen_METRICS.Ch16
