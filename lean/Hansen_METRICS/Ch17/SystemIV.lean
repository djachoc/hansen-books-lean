import Hansen_METRICS.Ch17.Dummies
import Hansen_METRICS.AppA.InversesDetAndSpectral
import Mathlib.Tactic

noncomputable section

open Matrix

namespace Hansen_METRICS.Ch17

/-- ECON Result (17.18 system 2SLS equivalence to fixed effects estimator).
The common within coefficient estimated by system 2SLS equals its fixed-effects
estimate even if some of the period-specific instrument blocks are singular.
The Moore-Penrose projector implements the 2SLS weighting on the instrument span. -/
theorem result_17_18_system_2sls_equivalence_fixed {N T k : ℕ}
    (X : Matrix (Fin N × Fin T) (Fin k) ℝ) (Y : Fin N × Fin T → ℝ)
    (hX : (Xᵀ * X).PosDef) :
    let Z : Matrix (Fin N × Fin T) (Fin T × Fin k) ℝ :=
      Matrix.of fun it sj => if it.2 = sj.1 then X it sj.2 else 0
    let P := Z * AppA.moorePenroseInverse Z
    (Xᵀ * P * X).PosDef ∧
      (Xᵀ * P * X)⁻¹ *ᵥ ((Xᵀ * P) *ᵥ Y) = Ch03.olsCoef X Y := by
  intro Z P
  let R : Matrix (Fin T × Fin k) (Fin k) ℝ := Matrix.of fun sj j => if sj.2 = j then 1 else 0
  have hX' : Z * R = X := by
    ext it j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (it.2, j)]
    · simp [Z, R]
    · rintro ⟨s,l⟩ _ hs
      by_cases h : it.2 = s
      · have hl : l ≠ j := by
          intro hj
          exact hs (Prod.ext h.symm hj)
        simp [Z, R, hl]
      · simp [Z, R, h]
    · exact fun h => (h (Finset.mem_univ _)).elim
  obtain ⟨h₁, _, h₃, _⟩ := AppA.moorePenroseInverse_spec Z
  have hPX : P * X = X := by
    rw [← hX', ← Matrix.mul_assoc]
    change (Z * AppA.moorePenroseInverse Z * Z) * R = Z * R
    rw [h₁]
  have hXP : Xᵀ * P = Xᵀ := by
    have hP : Pᵀ = P := h₃
    simpa only [transpose_mul, hP] using congrArg Matrix.transpose hPX
  rw [hXP]
  exact ⟨hX, rfl⟩

private theorem blockIV_solution {k ℓ : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) (C : Matrix (Fin ℓ) (Fin k) ℝ)
    (a : Fin k → ℝ) (b : Fin ℓ → ℝ) :
    let β := A⁻¹ *ᵥ a
    IsUnit (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin ℓ) ℝ) C B).det ∧
      (Matrix.fromBlocks A 0 C B)⁻¹ *ᵥ Sum.elim a b =
        Sum.elim β (B⁻¹ *ᵥ (b - C *ᵥ β)) := by
  intro β
  let Q := Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin ℓ) ℝ) C B
  have hQ : IsUnit Q.det := by
    dsimp [Q]
    rw [Matrix.det_fromBlocks_zero₁₂]
    exact hA.mul hB
  refine ⟨hQ, ?_⟩
  have h : Q *ᵥ Sum.elim β (B⁻¹ *ᵥ (b - C *ᵥ β)) = Sum.elim a b := by
    simp only [Q, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    congr 1
    · change A *ᵥ β = a
      simp only [β, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
    · change C *ᵥ β + B *ᵥ (B⁻¹ *ᵥ (b - C *ᵥ β)) = b
      have hBv (v : Fin ℓ → ℝ) : B *ᵥ (B⁻¹ *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
      rw [hBv]
      abel
  change Q⁻¹ *ᵥ Sum.elim a b = _
  rw [← h, Matrix.mulVec_mulVec, nonsing_inv_mul _ hQ, Matrix.one_mulVec]

private theorem crossed_transpose_fromCols {n k ℓ : ℕ}
    (R X : Matrix (Fin n) (Fin k) ℝ) (W Z : Matrix (Fin n) (Fin ℓ) ℝ) :
    (Matrix.fromCols R W)ᵀ * Matrix.fromCols X Z =
      Matrix.fromBlocks (Rᵀ * X) (Rᵀ * Z) (Wᵀ * X) (Wᵀ * Z) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> rfl

private theorem transpose_fromCols_mulVec {n k ℓ : ℕ}
    (R : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin ℓ) ℝ) (Y : Fin n → ℝ) :
    (Matrix.fromCols R W)ᵀ *ᵥ Y = Sum.elim (Rᵀ *ᵥ Y) (Wᵀ *ᵥ Y) := by
  ext i
  cases i <;> rfl

private theorem justIdentifiedTwoSLS {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (X Z : Matrix (Fin n) K ℝ) (y : Fin n → ℝ) (hC : IsUnit (Zᵀ * X).det) :
    let P := Ch03.hat Z
    (Xᵀ * P * X)⁻¹ *ᵥ ((Xᵀ * P) *ᵥ y) = (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ y) := by
  intro P
  let C := Zᵀ * X
  let G := Zᵀ * Z
  let L := Cᵀ * G⁻¹
  have hCtDet : IsUnit Cᵀ.det := by rw [Matrix.det_transpose]; exact hC
  have hCtUnit : IsUnit Cᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr hCtDet
  have hCtInj : Function.Injective Cᵀ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hCtUnit
  have hZinj : Function.Injective Z.mulVec := by
    intro u v h
    apply hCtInj
    change (Zᵀ * X)ᵀ *ᵥ u = (Zᵀ * X)ᵀ *ᵥ v
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h]
  have hG : G.PosDef := (Ch03.posDef_transpose_mul_self_iff Z).mpr hZinj
  have hL : IsUnit L := hCtUnit.mul hG.inv.isUnit
  have hLC : IsUnit (L * C).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (hL.mul ((Matrix.isUnit_iff_isUnit_det _).mpr hC))
  have hXPt : Xᵀ * P = L * Zᵀ := by
    change Xᵀ * (Z * G⁻¹ * Zᵀ) = (Zᵀ * X)ᵀ * G⁻¹ * Zᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hXPX : Xᵀ * P * X = L * C := by rw [hXPt, Matrix.mul_assoc]
  have hF : (L * C)⁻¹ * L = C⁻¹ := by
    have hCi : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ hC
    have hLCi : L * C * C⁻¹ = L := by rw [Matrix.mul_assoc L C C⁻¹, hCi, Matrix.mul_one]
    calc
      _ = (L * C)⁻¹ * (L * C * C⁻¹) := congrArg ((L * C)⁻¹ * ·) hLCi.symm
      _ = C⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLC, Matrix.one_mul]
  rw [hXPX, hXPt, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (Zᵀ *ᵥ y), hF]


/-- ECON Result (17.33 two-step simplification of just-identified Hausman-Taylor 2SLS estimator).
For the just-identified instrument set, the joint coefficient is the
within slope followed by IV of the unit residual on the time-invariant
regressors. Stacking the repeated rows weights the unit means by their counts. -/
theorem result_17_33_two_step_simplification_just {n N k ℓ : ℕ}
    (unit : Fin n → Fin N) (hCount : ∀ i, 0 < panelCount unit i)
    (X : Matrix (Fin n) (Fin k) ℝ) (Z W : Matrix (Fin N) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ)
    (hWithin : ((panelWithin unit * X)ᵀ * (panelWithin unit * X)).PosDef)
    (hBetween : IsUnit ((panelDummies unit * W)ᵀ * (panelDummies unit * Z)).det) :
    let D := panelDummies unit
    let M := panelWithin unit
    let Xt := M * X
    let β := Ch03.olsCoef Xt (M *ᵥ Y)
    let Zr := D * Z
    let Wr := D * W
    let A := Matrix.fromCols X Zr
    let B := Matrix.fromCols Xt Wr
    let P := Ch03.hat B
    IsUnit (Bᵀ * A).det ∧
      (Bᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ Y) =
        Sum.elim β ((Wrᵀ * Zr)⁻¹ *ᵥ (Wrᵀ *ᵥ (Y - X *ᵥ β))) ∧
      (Aᵀ * P * A)⁻¹ *ᵥ ((Aᵀ * P) *ᵥ Y) =
        Sum.elim β ((Wrᵀ * Zr)⁻¹ *ᵥ (Wrᵀ *ᵥ (Y - X *ᵥ β))) := by
  intro D M Xt β Zr Wr A B P
  have hD : (Dᵀ * D).PosDef := by
    dsimp [D]
    rw [panelDummies_gram, Matrix.posDef_diagonal_iff]
    exact hCount
  have hM : Ch03.annih D = M := annih_panelDummies unit hCount
  have hMs := Ch03.annih_transpose D
  rw [hM] at hMs
  have hMId := Ch03.annih_idempotent hD
  rw [hM] at hMId
  have hMD := Ch03.annih_mul_self_design hD
  rw [hM] at hMD
  have h11 : Xtᵀ * X = Xtᵀ * Xt := by
    dsimp [Xt]
    rw [transpose_mul, hMs, ← Matrix.mul_assoc (Xᵀ * M), Matrix.mul_assoc Xᵀ M M, hMId]
  have h12 : Xtᵀ * Zr = 0 := by
    dsimp [Xt, Zr]
    rw [transpose_mul, hMs, Matrix.mul_assoc, ← Matrix.mul_assoc M, hMD,
      Matrix.zero_mul, Matrix.mul_zero]
  have hRhs : β = (Xtᵀ * Xt)⁻¹ *ᵥ (Xtᵀ *ᵥ Y) := by
    dsimp [β, Ch03.olsCoef]
    congr 1
    rw [Matrix.mulVec_mulVec]
    rw [show Xtᵀ * M = Xtᵀ from by
      dsimp [Xt]
      rw [transpose_mul, hMs, Matrix.mul_assoc, hMId]]
  suffices h : IsUnit (Bᵀ * A).det ∧
      (Bᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ Y) = Sum.elim β ((Wrᵀ * Zr)⁻¹ *ᵥ (Wrᵀ *ᵥ (Y - X *ᵥ β))) by
    exact ⟨h.1, h.2, (justIdentifiedTwoSLS A B Y h.1).trans h.2⟩
  change IsUnit (((Matrix.fromCols Xt Wr)ᵀ * Matrix.fromCols X Zr).det) ∧ _
  rw [crossed_transpose_fromCols, h11, h12, transpose_fromCols_mulVec]
  have hBlk := blockIV_solution
    ((Matrix.isUnit_iff_isUnit_det _).mp hWithin.isUnit) hBetween (Wrᵀ * X)
    (Xtᵀ *ᵥ Y) (Wrᵀ *ᵥ Y)
  dsimp only at hBlk
  rw [← hRhs] at hBlk
  simpa only [Matrix.mulVec_sub, Matrix.mulVec_mulVec] using hBlk

/-- ECON Result (17.32 equivalence of IV and two-step fixed effects estimators with time-invariant regressors).
When the between instruments equal the repeated invariant regressors, the
second step is least squares on the unit residuals with unit size weights. -/
theorem result_17_32_equivalence_iv_two_step {n N k ℓ : ℕ}
    (unit : Fin n → Fin N) (hCount : ∀ i, 0 < panelCount unit i)
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin N) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ)
    (hWithin : ((panelWithin unit * X)ᵀ * (panelWithin unit * X)).PosDef)
    (hBetween : ((panelDummies unit * Z)ᵀ * (panelDummies unit * Z)).PosDef) :
    let D := panelDummies unit
    let M := panelWithin unit
    let Xt := M * X
    let β := Ch03.olsCoef Xt (M *ᵥ Y)
    let Zr := D * Z
    let A := Matrix.fromCols X Zr
    let B := Matrix.fromCols Xt Zr
    IsUnit (Bᵀ * A).det ∧
      (Bᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ Y) =
        Sum.elim β (Ch03.olsCoef Zr (Y - X *ᵥ β)) := by
  have h := result_17_33_two_step_simplification_just unit hCount X Z Z Y hWithin
    ((Matrix.isUnit_iff_isUnit_det _).mp hBetween.isUnit)
  exact ⟨h.1, h.2.1⟩

/-- ECON Result (17.32 equivalence of IV and two-step fixed effects estimators with time-invariant regressors).
The second step of `result_17_32_equivalence_iv_two_step` is least squares of the
observation-stacked estimated fixed effects `D û` on the repeated regressors, with
`û = (D'D)⁻¹D'(Y − Xb)` (Definition 17.17). Its Gram and score weight unit `i` by `T_i`. -/
theorem result_17_32_equivalence_iv_two_step_uhat {n N k ℓ : ℕ}
    (unit : Fin n → Fin N) (hCount : ∀ i, 0 < panelCount unit i)
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin N) (Fin ℓ) ℝ) (b : Fin k → ℝ)
    (Y : Fin n → ℝ) :
    let D := panelDummies unit
    let Zr := D * Z
    let uhat := (Dᵀ * D)⁻¹ *ᵥ (Dᵀ *ᵥ (Y - X *ᵥ b))
    Ch03.olsCoef Zr (Y - X *ᵥ b) = Ch03.olsCoef Zr (D *ᵥ uhat) ∧
      Zrᵀ * Zr = Zᵀ * diagonal (panelCount unit) * Z ∧
      Zrᵀ *ᵥ (D *ᵥ uhat) = Zᵀ *ᵥ (fun j => panelCount unit j * uhat j) := by
  intro D Zr uhat
  have hG : Dᵀ * D = diagonal (panelCount unit) := panelDummies_gram unit
  have hD : IsUnit (Dᵀ * D).det := by
    rw [hG, det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (hCount j).ne')
  have hProj : Zrᵀ *ᵥ (D *ᵥ uhat) = Zrᵀ *ᵥ (Y - X *ᵥ b) := by
    dsimp only [uhat, Zr]
    rw [transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_assoc Zᵀ Dᵀ D, Matrix.mul_assoc Zᵀ (Dᵀ * D), Matrix.mul_nonsing_inv _ hD,
      Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold Ch03.olsCoef
    rw [hProj]
  · dsimp only [Zr]
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᵀ D Z, hG]
  · have h1 : Dᵀ *ᵥ (D *ᵥ uhat) = fun j => panelCount unit j * uhat j := by
      rw [Matrix.mulVec_mulVec, hG]
      ext j
      exact mulVec_diagonal _ _ _
    dsimp only [Zr]
    rw [transpose_mul, ← Matrix.mulVec_mulVec, h1]

end Hansen_METRICS.Ch17
