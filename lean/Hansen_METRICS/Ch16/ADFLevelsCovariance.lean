import Hansen_METRICS.Ch16.DickeyFuller
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
namespace Hansen_METRICS.Ch16

open MeasureTheory Matrix
open scoped Matrix

private theorem arLevelDifference_transpose_apply {q : ℕ}
    (v : Fin (q+1) → ℝ) (j : Fin q) :
    ((ARLevelDifferenceMatrix q)ᵀ *ᵥ v) j = v j.castSucc - v j.succ := by
  rw [Matrix.mulVec, dotProduct]
  change (∑ i : Fin (q+1), (if i.val = j.val then (1 : ℝ)
    else if i.val = j.val+1 then -1 else 0) * v i) = _
  have hcs : j.castSucc ≠ j.succ := by
    intro hj
    have h := congrArg Fin.val hj
    simp at h
  have h (i : Fin (q+1)) : (if i.val = j.val then (1 : ℝ)
      else if i.val = j.val+1 then -1 else 0) * v i =
      (if i = j.castSucc then v i else 0) - (if i = j.succ then v i else 0) := by
    by_cases hh : i.val = j.val
    · have hh' : i = j.castSucc := Fin.ext hh
      subst i
      simp [hcs]
    · have hh' : i ≠ j.castSucc := fun he => hh (congrArg Fin.val he)
      by_cases hk : i.val = j.val+1
      · have hk' : i = j.succ := Fin.ext hk
        subst i
        simp [hcs.symm]
      · have hk' : i ≠ j.succ := fun he => hk (congrArg Fin.val he)
        simp [hh, hh', hk, hk']
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem arLevelDifference_transpose_ker {q : ℕ} (v : Fin (q+1) → ℝ) :
    (ARLevelDifferenceMatrix q)ᵀ *ᵥ v = 0 ↔
      ∃ a : ℝ, a • (fun _ : Fin (q+1) => (1 : ℝ)) = v := by
  constructor
  · intro h
    have ha (j : Fin q) : v j.castSucc = v j.succ := by
      have hj := congrFun h j
      rw [arLevelDifference_transpose_apply, Pi.zero_apply] at hj
      exact sub_eq_zero.mp hj
    have hb (i : Fin (q+1)) : v i = v 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact (ha i).symm.trans ih
    exact ⟨v 0, funext fun i => by simpa using (hb i).symm⟩
  · rintro ⟨a,rfl⟩
    ext j
    simp [arLevelDifference_transpose_apply]

private theorem dotProduct_transpose_sandwich {m n : Type*} [Fintype m] [Fintype n]
    (V : Matrix n n ℝ) (G : Matrix m n ℝ) (v : m → ℝ) :
    v ⬝ᵥ ((G * V * Gᵀ) *ᵥ v) =
      (Gᵀ *ᵥ v) ⬝ᵥ (V *ᵥ (Gᵀ *ᵥ v)) := by
  have hT : v ᵥ* G = Gᵀ *ᵥ v := by
    rw [← vecMul_transpose, transpose_transpose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hT]

private theorem arLevelCovariance_kernel {q : ℕ} {V : Matrix (Fin q) (Fin q) ℝ}
    (hV : V.PosDef) (v : Fin (q+1) → ℝ) :
    (ARLevelDifferenceMatrix q * V * (ARLevelDifferenceMatrix q)ᵀ) *ᵥ v = 0 ↔
      (ARLevelDifferenceMatrix q)ᵀ *ᵥ v = 0 := by
  constructor
  · intro hv
    by_contra! h
    have hh := hV.dotProduct_mulVec_pos h
    rw [star_trivial, ← dotProduct_transpose_sandwich, hv, dotProduct_zero] at hh
    exact (lt_irrefl _ hh)
  · intro hv
    rw [← mulVec_mulVec, hv, mulVec_zero]

set_option maxHeartbeats 600000 in
/-- ECON Result (16.12 asymptotic normality of levels AR(p) estimator). The
levels covariance has rank q, and restricted positive definiteness fails
exactly when the row space contains the all-ones vector. -/
theorem arLevelCovariance_rank_restrictions {q : ℕ}
    {V : Matrix (Fin q) (Fin q) ℝ} (hV : V.PosDef) :
    let G := ARLevelDifferenceMatrix q
    let C := G * V * Gᵀ
    C.rank = q ∧
    (∀ {s : ℕ} (R : Matrix (Fin s) (Fin (q+1)) ℝ), R.rank = s →
      ((R * C * Rᵀ).PosDef ↔ (fun _ : Fin (q+1) => (1 : ℝ)) ∉ Set.range (Rᵀ).mulVec)) := by
  intro G C
  let v₁ : Fin (q+1) → ℝ := fun _ => 1
  have h1 : v₁ ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin (q+1))
    norm_num [v₁] at hh
  constructor
  · have hK : LinearMap.ker C.mulVecLin = Submodule.span ℝ ({v₁} : Set _) := by
      ext v
      rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton,
        arLevelCovariance_kernel hV, arLevelDifference_transpose_ker]
    have h := C.mulVecLin.finrank_range_add_finrank_ker
    rw [hK, finrank_span_singleton h1] at h
    change C.rank + 1 = _ at h
    simp only [Module.finrank_fin_fun] at h
    omega
  · intro s R hR
    let B := Gᵀ * Rᵀ
    have hB : R * C * Rᵀ = Bᵀ * V * B := by
      simp only [C, B, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hT : LinearMap.ker Rᵀ.mulVecLin = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      have h := Rᵀ.mulVecLin.finrank_range_add_finrank_ker
      change Rᵀ.rank + Module.finrank ℝ (LinearMap.ker Rᵀ.mulVecLin) = _ at h
      rw [Matrix.rank_transpose, hR, Module.finrank_fin_fun] at h
      omega
    have hRinj : Function.Injective Rᵀ.mulVec :=
      LinearMap.ker_eq_bot.mp hT
    constructor
    · intro hpos hmem
      obtain ⟨u,hu⟩ := hmem
      have hu0 : u ≠ 0 := by
        intro he
        rw [he, mulVec_zero] at hu
        exact h1 hu.symm
      have hb : B *ᵥ u = 0 := by
        change (Gᵀ * Rᵀ) *ᵥ u = 0
        rw [← mulVec_mulVec, hu, arLevelDifference_transpose_ker]
        exact ⟨1, one_smul _ _⟩
      have hp := hpos.dotProduct_mulVec_pos hu0
      rw [hB, ← mulVec_mulVec, hb, mulVec_zero, dotProduct_zero] at hp
      exact lt_irrefl _ hp
    · intro hnot
      rw [hB, ← conjTranspose_eq_transpose_of_trivial]
      apply hV.conjTranspose_mul_mul_same
      show Function.Injective ⇑B.mulVecLin
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, mulVecLin_apply] at hu
      have hg : Gᵀ *ᵥ (Rᵀ *ᵥ u) = 0 := by
        rw [mulVec_mulVec]
        exact hu
      obtain ⟨a,ha⟩ := (arLevelDifference_transpose_ker _).mp hg
      by_cases h0 : a = 0
      · apply hRinj
        rw [← ha, h0, zero_smul, mulVec_zero]
      · exfalso
        apply hnot
        refine ⟨a⁻¹ • u, ?_⟩
        rw [mulVec_smul, ← ha, smul_smul, inv_mul_cancel₀ h0, one_smul]

end Hansen_METRICS.Ch16







