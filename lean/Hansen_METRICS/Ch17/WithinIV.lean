import Hansen_METRICS.Ch17.Dummies
import Mathlib.Tactic

noncomputable section

open Matrix

namespace Hansen_METRICS.Ch17

def projectedTwoSLS {n : ℕ} {k l : Type*}
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ) (Y : Fin n → ℝ) : k → ℝ :=
  let P := Ch03.hat Z
  (Xᵀ * P * X)⁻¹ *ᵥ ((Xᵀ * P) *ᵥ Y)

private theorem projectedTwoSLS_eq_ols {n : ℕ} {k l : Type*}
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ) (Y : Fin n → ℝ)
    (hZ : (Zᵀ * Z).PosDef) :
    projectedTwoSLS X Z Y = Ch03.olsCoef (Ch03.hat Z * X) (Ch03.hat Z *ᵥ Y) := by
  let P := Ch03.hat Z
  have hP : Pᵀ = P := Ch03.hat_transpose Z
  have hp : P * P = P := Ch03.hat_idempotent hZ
  have hQ : (P * X)ᵀ * (P * X) = Xᵀ * P * X := by
    rw [transpose_mul, hP, Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc P, hp, Matrix.mul_assoc]
  have hy : (P * X)ᵀ *ᵥ (P *ᵥ Y) = (Xᵀ * P) *ᵥ Y := by
    rw [transpose_mul, hP, mulVec_mulVec, Matrix.mul_assoc, hp]
  change _ = ((P * X)ᵀ * (P * X))⁻¹ *ᵥ ((P * X)ᵀ *ᵥ (P *ᵥ Y))
  rw [hQ, hy]
  rfl

private theorem within_projected_instruments {n N z : ℕ}
    (D : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin n) (Fin z) ℝ)
    (hD : (Dᵀ * D).PosDef)
    (hZ : ((Ch03.annih D * Z)ᵀ * (Ch03.annih D * Z)).PosDef) :
    let R := Ch03.annih D
    let Zt := R * Z
    let p := Ch03.hat (Matrix.fromCols D Z)
    R * p = Ch03.hat Zt ∧ p * D = D ∧
      ((Matrix.fromCols D Z)ᵀ * (Matrix.fromCols D Z)).PosDef := by
  intro R Zt p
  let U := Matrix.fromCols D Z
  have hRs : Rᵀ = R := Ch03.annih_transpose D
  have hRi : R * R = R := Ch03.annih_idempotent hD
  have hRD : R * D = 0 := Ch03.annih_mul_self_design hD
  have hZT : Ztᵀ * Zt = Zᵀ * R * Z := by
    dsimp only [Zt]
    rw [transpose_mul, hRs, Matrix.mul_assoc Zᵀ, ← Matrix.mul_assoc R, hRi, Matrix.mul_assoc]
  have hU : (Uᵀ * U).PosDef := (Ch03.posDef_fromCols_iff D Z).mpr ⟨hD, hZT ▸ hZ⟩
  have hFix : p * U = U := Ch03.hat_mul_self_design hU
  have hUD : U * Matrix.fromRows (1 : Matrix (Fin N) (Fin N) ℝ) (0 : Matrix (Fin z) (Fin N) ℝ) = D := by
    dsimp only [U]
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hUZ : U * Matrix.fromRows (0 : Matrix (Fin N) (Fin z) ℝ) (1 : Matrix (Fin z) (Fin z) ℝ) = Z := by
    dsimp only [U]
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hpD : p * D = D := by rw [← hUD, ← Matrix.mul_assoc, hFix]
  have hpZ : p * Z = Z := by rw [← hUZ, ← Matrix.mul_assoc, hFix]
  have hpS : pᵀ = p := Ch03.hat_transpose U
  let q := Ch03.hat D
  have hpq : p * q = q := by
    change p * (D * (Dᵀ * D)⁻¹ * Dᵀ) = q
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpD]
    rfl
  have hqp : q * p = q := by
    have h := congrArg Matrix.transpose hpq
    simpa only [transpose_mul, hpS, show qᵀ = q from Ch03.hat_transpose D] using h
  have hRp : R * p = p * R := by
    change (1 - q) * p = p * (1 - q)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hpq, hqp]
  have hPz : p * Zt = Zt := by
    change p * (R * Z) = R * Z
    rw [← Matrix.mul_assoc, ← hRp, Matrix.mul_assoc, hpZ]
  have hRz : R * Zt = Zt := by
    change R * (R * Z) = R * Z
    rw [← Matrix.mul_assoc, hRi]
  have hRps : (R * p)ᵀ = R * p := by rw [transpose_mul, hpS, hRs, hRp]
  have hRight : (R * p) * Zt = Zt := by rw [Matrix.mul_assoc, hPz, hRz]
  have hLeft : Ztᵀ * (R * p) = Ztᵀ := by
    simpa only [transpose_mul, hRps] using congrArg Matrix.transpose hRight
  let S : Matrix (Fin z) (Fin N ⊕ Fin z) ℝ := Matrix.fromCols 0 1
  have hRU : R * U = Zt * S := by
    ext i j
    cases j with
    | inl j =>
      have h := congrFun (congrFun hRD i) j
      simpa only [U, S, mul_apply, Matrix.fromCols_apply_inl, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero] using h
    | inr j =>
      simp only [U, S, mul_apply, Matrix.fromCols_apply_inr, Zt]
      exact (congrFun (congrFun (Matrix.mul_one Zt) i) j).symm
  let F := S * (Uᵀ * U)⁻¹ * Uᵀ
  have hRF : R * p = Zt * F := by
    change R * (U * (Uᵀ * U)⁻¹ * Uᵀ) = Zt * F
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRU]
    dsimp [F]
    simp only [Matrix.mul_assoc]
  have hF : F = (Ztᵀ * Zt)⁻¹ * Ztᵀ := by
    rw [hRF, ← Matrix.mul_assoc] at hLeft
    have hInv : (Ztᵀ * Zt)⁻¹ * (Ztᵀ * Zt) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ.isUnit)
    calc
      F = (Ztᵀ * Zt)⁻¹ * ((Ztᵀ * Zt) * F) := by rw [← Matrix.mul_assoc, hInv, Matrix.one_mul]
      _ = (Ztᵀ * Zt)⁻¹ * Ztᵀ := congrArg ((Ztᵀ * Zt)⁻¹ * ·) hLeft
  refine ⟨?_, hpD, hU⟩
  rw [hRF, hF, ← Matrix.mul_assoc]
  rfl

/-- ECON Result (17.28 within-transformation representation of fixed effects 2SLS).
Adding unit dummies to both the regressor and instrument matrices yields
the same structural slope and residual as 2SLS on both within-transformed
matrices. -/
theorem result_17_28_within_transformation_representation_fixed {n N k z : ℕ}
    (unit : Fin n → Fin N) (hCount : ∀ i, 0 < panelCount unit i)
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin z) ℝ) (Y : Fin n → ℝ)
    (hZ : ((panelWithin unit * Z)ᵀ * (panelWithin unit * Z)).PosDef)
    (hRank : ((panelWithin unit * Z)ᵀ * (panelWithin unit * X)).rank = k) :
    let D := panelDummies unit
    let M := panelWithin unit
    let XX := Matrix.fromCols D X
    let ZZ := Matrix.fromCols D Z
    let β := projectedTwoSLS XX ZZ Y
    let βt := projectedTwoSLS (M * X) (M * Z) (M *ᵥ Y)
    β ∘ Sum.inr = βt ∧ Y - XX *ᵥ β = M *ᵥ Y - (M * X) *ᵥ βt := by
  intro D M XX ZZ β βt
  have hD : (Dᵀ * D).PosDef := by
    dsimp [D]
    rw [panelDummies_gram, Matrix.posDef_diagonal_iff]
    exact hCount
  have hM : Ch03.annih D = M := annih_panelDummies unit hCount
  obtain ⟨hMp, hpD, hZZ⟩ := within_projected_instruments D Z hD (hM ▸ hZ)
  rw [hM] at hMp
  let P := Ch03.hat ZZ
  let Zt := M * Z
  let Xt := M * X
  let Pt := Ch03.hat Zt
  let Xp := P * X
  have hMp' : M * P = Pt := hMp
  have hPD : P * D = D := hpD
  have hPs : Pᵀ = P := Ch03.hat_transpose ZZ
  have hMs : Mᵀ = M := hM ▸ Ch03.annih_transpose D
  have hMZ : M * Zt = Zt := by
    change M * (M * Z) = M * Z
    have hMi : M * M = M := hM ▸ Ch03.annih_idempotent hD
    rw [← Matrix.mul_assoc, hMi]
  have hPtM : Pt * M = Pt := by
    have ht : Ztᵀ * M = Ztᵀ := by
      simpa only [transpose_mul, hMs] using congrArg Matrix.transpose hMZ
    change Zt * (Ztᵀ * Zt)⁻¹ * Ztᵀ * M = _
    rw [Matrix.mul_assoc _ Ztᵀ, ht]
    rfl
  have hXwithin : Ch03.annih D * Xp = Pt * Xt := by
    change Ch03.annih D * (P * X) = Pt * (M * X)
    rw [hM, ← Matrix.mul_assoc, hMp', ← Matrix.mul_assoc, hPtM]
  have hPtZ : Pt * Zt = Zt := Ch03.hat_mul_self_design hZ
  have hZPt : Ztᵀ * Pt = Ztᵀ := by
    simpa only [transpose_mul, show Ptᵀ = Pt from Ch03.hat_transpose Zt] using
      congrArg Matrix.transpose hPtZ
  have hXfull : ((Pt * Xt)ᵀ * (Pt * Xt)).PosDef := by
    apply (Ch03.posDef_transpose_mul_self_iff (Pt * Xt)).mpr
    have hCross : Function.Injective (Ztᵀ * Xt).mulVec :=
      (Ch03.posDef_transpose_mul_self_iff _).mp ((Ch03.posDef_transpose_mul_self_iff_rank _).mpr (by simpa only [Fintype.card_fin] using hRank))
    intro a b hab
    apply hCross
    have h := congrArg (fun u => Ztᵀ *ᵥ u) hab
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZPt] using h
  have hXGram : (Xpᵀ * Ch03.annih D * Xp).PosDef := by
    have hG : ((Ch03.annih D * Xp)ᵀ * (Ch03.annih D * Xp)) = Xpᵀ * Ch03.annih D * Xp := by
      rw [transpose_mul, Ch03.annih_transpose, Matrix.mul_assoc Xpᵀ,
        ← Matrix.mul_assoc (Ch03.annih D), Ch03.annih_idempotent hD, Matrix.mul_assoc]
    rw [← hG, hXwithin]
    exact hXfull
  have hFull : ((Matrix.fromCols D Xp)ᵀ * Matrix.fromCols D Xp).PosDef :=
    (Ch03.posDef_fromCols_iff D Xp).mpr ⟨hD, hXGram⟩
  have hXXp : P * XX = Matrix.fromCols D Xp := by
    ext i j
    cases j with
    | inl j => simpa only [XX, mul_apply, Matrix.fromCols_apply_inl] using
        congrFun (congrFun hPD i) j
    | inr j => rfl
  have hβ : β = Ch03.olsCoef (Matrix.fromCols D Xp) (P *ᵥ Y) := by
    change projectedTwoSLS XX ZZ Y = _
    rw [projectedTwoSLS_eq_ols XX ZZ Y hZZ, ← hXXp]
  have hβt : βt = Ch03.olsCoef (Pt * Xt) (Pt *ᵥ (M *ᵥ Y)) :=
    projectedTwoSLS_eq_ols Xt Zt (M *ᵥ Y) hZ
  have hLeft : β ∘ Sum.inr = βt := by
    rw [hβ, hβt]
    have h := (Ch03.theorem_3_5 hFull (P *ᵥ Y)).2.1
    have hYp : Ch03.annih D *ᵥ (P *ᵥ Y) = Pt *ᵥ (M *ᵥ Y) := by
      rw [hM, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMp', hPtM]
    rw [hXwithin, hYp] at h
    exact h.symm
  refine ⟨hLeft, ?_⟩
  let δ := β ∘ Sum.inl
  have hN := Ch03.theorem_3_2 hFull (P *ᵥ Y)
  rw [← hβ] at hN
  have hNX : Dᵀ *ᵥ (P *ᵥ Y - Matrix.fromCols D Xp *ᵥ β) = 0 := by
    ext i
    have h := congrFun hN (Sum.inl i)
    simpa only [Matrix.mulVec, Matrix.transpose_apply, Matrix.fromCols_apply_inl, Pi.zero_apply] using h
  have hDT : Dᵀ * P = Dᵀ := by
    simpa only [transpose_mul, hPs] using congrArg Matrix.transpose hPD
  have hδ : (Dᵀ * D) *ᵥ δ = Dᵀ *ᵥ (Y - X *ᵥ βt) := by
    have hF : Matrix.fromCols D Xp *ᵥ β = D *ᵥ δ + Xp *ᵥ βt := by
      conv_lhs => rw [← Sum.elim_comp_inl_inr β, Matrix.fromCols_mulVec_sumElim, hLeft]
    rw [hF, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec Y, hDT,
      Matrix.mulVec_mulVec δ, Matrix.mulVec_mulVec βt] at hNX
    have h' : Dᵀ * Xp = Dᵀ * X := by
      change Dᵀ * (P * X) = _
      rw [← Matrix.mul_assoc, hDT]
    rw [h', sub_eq_zero] at hNX
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec βt, hNX]
    abel
  have hδfit : D *ᵥ δ = Ch03.hat D *ᵥ (Y - X *ᵥ βt) := by
    rw [Ch03.hat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hδ,
      Matrix.mulVec_mulVec δ, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit),
      Matrix.one_mulVec]
  have hXβ : XX *ᵥ β = D *ᵥ δ + X *ᵥ βt := by
    change Matrix.fromCols D X *ᵥ β = _
    conv_lhs => rw [← Sum.elim_comp_inl_inr β, Matrix.fromCols_mulVec_sumElim, hLeft]
  rw [hXβ, hδfit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub, ← hM]
  simp only [Ch03.annih, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

end Hansen_METRICS.Ch17
