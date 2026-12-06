import Hansen_METRICS.Ch16.CointegrationStatistics
import Hansen_METRICS.Ch03.LeastSquaresAlgebra

noncomputable section

open Function Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.19. The deterministic columns of the cointegrating design. -/
def cointegratingDeterministicDesign (n : ℕ) (trend : Bool) :
    Matrix (Fin n) (Fin (if trend then 2 else 1)) ℝ :=
  fun i j => if j.val = 0 then 1 else (((i.val : ℤ)+1):ℝ)

/-- ECON Theorem 16.19. The stochastic columns of the cointegrating design. -/
def cointegratingStochasticDesign {m : ℕ} (n : ℕ)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => (Y ((i.val:ℤ)+1)).ofLp j.succ

private theorem olsCoef_add_fitted {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {X : Matrix n k ℝ} (hX : (Xᵀ*X).PosDef) (b : k → ℝ) (e : n → ℝ) :
    Ch03.olsCoef X (X *ᵥ b+e) = b+Ch03.olsCoef X e := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  unfold Ch03.olsCoef
  rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc (Xᵀ*X)⁻¹ Xᵀ X, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- ECON Theorem 16.19. Finite-sample FWL gives the n-rate slope error
as the inverse normalized residual Gram applied to the normalized error score. -/
theorem cointegratingCoefficient_scaled_fwl {n m : ℕ} (hn : 0 < n) (trend : Bool)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1)))
    (a : Fin (if trend then 2 else 1) → ℝ) (b : Fin m → ℝ)
    (e : Fin n → ℝ) :
    let D := cointegratingDeterministicDesign n trend
    let X := cointegratingStochasticDesign n Y
    let A := Matrix.fromCols D X
    let R := Ch03.annih D * X
    ((Aᵀ*A).PosDef) →
    (∀ i : Fin n, (Y ((i.val:ℤ)+1)).ofLp 0 = (A *ᵥ (Sum.elim a b)) i+e i) →
    (fun j : Fin m => (n:ℝ)*(cointegratingCoefficient n trend Y (Sum.inr j)-b j)) =
      (((n:ℝ)^2)⁻¹ • (Rᵀ*R))⁻¹ *ᵥ ((n:ℝ)⁻¹ • (Rᵀ *ᵥ e)) := by
  intro D X A R hA hModel
  have hD := (Ch03.posDef_fromCols_iff D X).mp hA |>.1
  have hGram : (Rᵀ*R).PosDef := (Ch03.theorem_3_5 hA e).1
  have hFWL : Ch03.olsCoef R (Ch03.annih D *ᵥ e) =
      (Ch03.olsCoef A e) ∘ Sum.inr := (Ch03.theorem_3_5 hA e).2.1
  have hScore : Rᵀ *ᵥ (Ch03.annih D *ᵥ e) = Rᵀ *ᵥ e := by
    unfold R
    rw [Matrix.transpose_mul,Ch03.annih_transpose,Matrix.mulVec_mulVec,
      Matrix.mul_assoc,Ch03.annih_idempotent hD]
  have hSample : cointegratingCoefficient n trend Y =
      Ch03.olsCoef A (A *ᵥ Sum.elim a b + e) := by
    have hDesign : (fun i : Fin n => cointegratingDesign trend Y ((i.val:ℤ)+1)) = A := by
      funext i j
      cases j with
      | inl j => simp [cointegratingDesign,A,D,cointegratingDeterministicDesign]
      | inr j => rfl
    unfold cointegratingCoefficient Ch03.olsCoef
    rw [hDesign,funext hModel]
    rfl
  have hR (j : Fin m) : cointegratingCoefficient n trend Y (Sum.inr j)-b j =
      ((Rᵀ*R)⁻¹ *ᵥ (Rᵀ *ᵥ e)) j := by
    rw [hSample,olsCoef_add_fitted hA]
    change b j + (Ch03.olsCoef A e) (Sum.inr j) - b j = _
    rw [add_sub_cancel_left]
    change ((Ch03.olsCoef A e) ∘ Sum.inr) j = _
    rw [← hFWL, Ch03.olsCoef,hScore]
  simp_rw [hR]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let c : ℝˣ := Units.mk0 ((n:ℝ)^2)⁻¹ (inv_ne_zero (pow_ne_zero _ hnR))
  have hc : (c : ℝ) = ((n:ℝ)^2)⁻¹ := rfl
  have hInv : (((n:ℝ)^2)⁻¹ • (Rᵀ*R))⁻¹ = (n:ℝ)^2 • (Rᵀ*R)⁻¹ := by
    have hh := Matrix.inv_smul' (Rᵀ*R) c ((Matrix.isUnit_iff_isUnit_det _).mp hGram.isUnit)
    change (((c : ℝ) • (Rᵀ*R))⁻¹) = (↑(c⁻¹) : ℝ) • (Rᵀ*R)⁻¹ at hh
    rw [Units.val_inv_eq_inv_val,hc,inv_inv] at hh
    exact hh
  rw [hInv,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]
  have he : (n:ℝ)^2*(n:ℝ)⁻¹=(n:ℝ) := by field_simp
  rw [he]
  rfl

end Hansen_METRICS.Ch16
