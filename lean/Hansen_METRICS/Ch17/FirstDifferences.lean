import Hansen_METRICS.Ch17.Within
import Mathlib.Tactic

noncomputable section

open Matrix

namespace Hansen_METRICS.Ch17

/-- ECON Result (17.10 GLS on first-differenced equation equals fixed effects estimator).
The row at position t subtracts period t from period t plus one. -/
def firstDifference (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 2)) ℝ :=
  Matrix.of fun t s => (if s = t.succ then 1 else 0) - (if s = t.castSucc then 1 else 0)

private theorem firstDifference_apply {m : ℕ} (v : Fin (m + 2) → ℝ) (t : Fin (m + 1)) :
    (firstDifference m *ᵥ v) t = v t.succ - v t.castSucc := by
  simp only [Matrix.mulVec, dotProduct, firstDifference, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem firstDifference_surjective (m : ℕ) : Function.Surjective (firstDifference m).mulVec := by
  intro y
  let u := fun s : Fin (m + 2) => ∑ j : Fin (m + 1), if j.val < s.val then y j else 0
  refine ⟨u, ?_⟩
  ext t
  rw [firstDifference_apply]
  dsimp only [u, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
  · simp
  · intro i _ hi
    have hne : i.val ≠ t.val := fun h => hi (Fin.ext h)
    have hiff : i.val < t.val + 1 ↔ i.val < t.val := by omega
    simp only [hiff, sub_self]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem firstDifference_constant_of_mulVec_zero {m : ℕ} {v : Fin (m + 2) → ℝ}
    (hv : firstDifference m *ᵥ v = 0) : ∀ t, v t = v 0 := by
  intro t
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    have h := congrFun hv t
    rw [firstDifference_apply, Pi.zero_apply, sub_eq_zero] at h
    exact h.trans ih

private theorem firstDifference_gram_posDef (m : ℕ) :
    (firstDifference m * (firstDifference m)ᵀ).PosDef := by
  have h := firstDifference_surjective m
  let D := firstDifference m
  have hInj : Function.Injective Dᵀ.mulVec := by
    intro x y hxy
    obtain ⟨z, hz⟩ := h (x - y)
    have hzero : Dᵀ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hf : (x - y) ⬝ᵥ (x - y) = 0 := by
      change D *ᵥ z = x - y at hz
      have hRow : (x - y) ᵥ* D = Dᵀ *ᵥ (x - y) := by
        simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Dᵀ (x - y)
      calc
        _ = (x - y) ⬝ᵥ (D *ᵥ z) := congrArg ((x - y) ⬝ᵥ ·) hz.symm
        _ = 0 := by rw [Matrix.dotProduct_mulVec, hRow, hzero, zero_dotProduct]
    ext i
    have hsum : ∑ j : Fin (m + 1), (x j - y j) ^ 2 = 0 := by
      simpa only [dotProduct, Pi.sub_apply, pow_two] using hf
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)))
  change (D * Dᵀ).PosDef
  simpa only [transpose_transpose] using (Ch03.posDef_transpose_mul_self_iff Dᵀ).mpr hInj

private theorem meanProjection_mulVec {m : ℕ} (v : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    (meanProjection (m + 2) *ᵥ v) i = (∑ j, v j) / (m + 2 : ℝ) := by
  simp only [meanProjection, smul_mulVec, vecMulVec_mulVec, dotProduct, one_mul,
    Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
    div_eq_inv_mul, Nat.cast_add, Nat.cast_ofNat]

/-- ECON Result (17.10 GLS on first-differenced equation equals fixed effects estimator).
With at least two observed periods, the first-difference GLS projection is
the within projection. Therefore both normal-equation formulas give the same coefficient. -/
theorem result_17_10_gls_first_differenced_equation {m k : ℕ}
    (X : Matrix (Fin (m + 2)) (Fin k) ℝ) (Y : Fin (m + 2) → ℝ) :
    let D := firstDifference m
    let M := withinOp (m + 2)
    let A := (D * Dᵀ)⁻¹
    Dᵀ * A * D = M ∧
      ((D * X)ᵀ * A * (D * X))⁻¹ *ᵥ (((D * X)ᵀ * A) *ᵥ (D *ᵥ Y)) =
        Ch03.olsCoef (M * X) (M *ᵥ Y) := by
  intro D M A
  have hD := firstDifference_gram_posDef m
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  let P := Dᵀ * A * D
  have hDP : D * P = D := by
    dsimp only [P]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show (D * Dᵀ) * A = 1 from
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hD1 : D *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    ext t
    exact sub_self (1 : ℝ) |> fun h => by simpa only [D, firstDifference_apply, Pi.zero_apply] using h
  have hMean (v : Fin (m + 2) → ℝ) : ∑ i, (P *ᵥ v) i = 0 := by
    have h : (fun _ : Fin (m + 2) => (1 : ℝ)) ᵥ* Dᵀ = 0 := by
      rw [Matrix.vecMul_transpose]
      exact hD1
    have h' : (fun _ : Fin (m + 2) => (1 : ℝ)) ᵥ* P = 0 := by
      dsimp [P]
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul, Matrix.zero_vecMul]
    have h'' : (fun _ : Fin (m + 2) => (1 : ℝ)) ⬝ᵥ (P *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, h', zero_dotProduct]
    simpa only [dotProduct, one_mul] using h''
  have hP : P = M := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let v : Fin (m + 2) → ℝ := Pi.single j 1
    have hv : D *ᵥ (v - P *ᵥ v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hDP, sub_self]
    let c := (v - P *ᵥ v) 0
    have hConst : ∀ i, (v - P *ᵥ v) i = c := firstDifference_constant_of_mulVec_zero hv
    have hSum : (∑ i, v i) = (m + 2 : ℝ) * c := by
      have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (m + 2)))) rfl
        (fun i _ => hConst i)
      simpa only [Pi.sub_apply, Finset.sum_sub_distrib, hMean, sub_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] using h
    have hc : c = (∑ i, v i) / (m + 2 : ℝ) := by
      rw [hSum]
      field_simp
    ext i
    have hi := hConst i
    rw [Pi.sub_apply, hc] at hi
    change (P *ᵥ v) i = (M *ᵥ v) i
    dsimp only [M, withinOp]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, meanProjection_mulVec]
    linarith
  refine ⟨hP, ?_⟩
  have hMsm : Mᵀ = M := (withinOp_projection (m + 2)).1
  have hMidem : M * M = M := (withinOp_projection (m + 2)).2
  have hg : (D * X)ᵀ * A * (D * X) = (M * X)ᵀ * (M * X) := by
    rw [transpose_mul, transpose_mul, hMsm]
    calc
      Xᵀ * Dᵀ * A * (D * X) = Xᵀ * P * X := by dsimp [P]; simp only [Matrix.mul_assoc]
      _ = Xᵀ * M * (M * X) := by rw [hP, Matrix.mul_assoc Xᵀ M (M * X), ← Matrix.mul_assoc M, hMidem, Matrix.mul_assoc]
  have hr : ((D * X)ᵀ * A) *ᵥ (D *ᵥ Y) = (M * X)ᵀ *ᵥ (M *ᵥ Y) := by
    simp only [Matrix.mulVec_mulVec, transpose_mul, hMsm]
    have h₁ : Xᵀ * Dᵀ * A * D = Xᵀ * P := by dsimp [P]; simp only [Matrix.mul_assoc]
    rw [h₁, hP, Matrix.mul_assoc, hMidem]
  rw [hg, hr]
  rfl

/-- ECON Result (17.10 GLS on first-differenced equation equals fixed effects estimator).
Summed over units with possibly different numbers of periods, each at least two,
GLS on the first-differenced equations equals the fixed effects estimator. -/
theorem result_17_10_gls_first_differenced_equation_panel {N k : ℕ} (m : Fin N → ℕ)
    (X : ∀ i, Matrix (Fin (m i + 2)) (Fin k) ℝ) (Y : ∀ i, Fin (m i + 2) → ℝ) :
    (∑ i, (firstDifference (m i) * X i)ᵀ *
        (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹ *
          (firstDifference (m i) * X i))⁻¹ *ᵥ
      (∑ i, ((firstDifference (m i) * X i)ᵀ *
        (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹) *ᵥ
          (firstDifference (m i) *ᵥ Y i)) =
    (∑ i, (withinOp (m i + 2) * X i)ᵀ * (withinOp (m i + 2) * X i))⁻¹ *ᵥ
      (∑ i, (withinOp (m i + 2) * X i)ᵀ *ᵥ (withinOp (m i + 2) *ᵥ Y i)) := by
  have hg : ∀ i, (firstDifference (m i) * X i)ᵀ *
      (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹ *
        (firstDifference (m i) * X i) =
      (withinOp (m i + 2) * X i)ᵀ * (withinOp (m i + 2) * X i) := by
    intro i
    have hP := (result_17_10_gls_first_differenced_equation (X i) (Y i)).1
    have hMs := (withinOp_projection (m i + 2)).1
    have hMi := (withinOp_projection (m i + 2)).2
    rw [transpose_mul, transpose_mul, hMs]
    calc (X i)ᵀ * (firstDifference (m i))ᵀ *
          (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹ *
            (firstDifference (m i) * X i)
        = (X i)ᵀ * ((firstDifference (m i))ᵀ *
            (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹ *
              firstDifference (m i)) * X i := by simp only [Matrix.mul_assoc]
      _ = (X i)ᵀ * withinOp (m i + 2) * (withinOp (m i + 2) * X i) := by
        rw [hP, Matrix.mul_assoc (X i)ᵀ (withinOp (m i + 2)) (withinOp (m i + 2) * X i),
          ← Matrix.mul_assoc (withinOp (m i + 2)), hMi, Matrix.mul_assoc]
  have hr : ∀ i, ((firstDifference (m i) * X i)ᵀ *
      (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹) *ᵥ
        (firstDifference (m i) *ᵥ Y i) =
      (withinOp (m i + 2) * X i)ᵀ *ᵥ (withinOp (m i + 2) *ᵥ Y i) := by
    intro i
    have hP := (result_17_10_gls_first_differenced_equation (X i) (Y i)).1
    have hMs := (withinOp_projection (m i + 2)).1
    have hMi := (withinOp_projection (m i + 2)).2
    simp only [Matrix.mulVec_mulVec, transpose_mul, hMs]
    have h₁ : (X i)ᵀ * (firstDifference (m i))ᵀ *
        (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹ * firstDifference (m i) =
        (X i)ᵀ * ((firstDifference (m i))ᵀ *
          (firstDifference (m i) * (firstDifference (m i))ᵀ)⁻¹ *
            firstDifference (m i)) := by simp only [Matrix.mul_assoc]
    rw [h₁, hP, Matrix.mul_assoc, hMi]
  simp only [hg, hr]

end Hansen_METRICS.Ch17
