import Hansen_METRICS.Ch14.ARMAStability

/-! # ECON Chapter 14: General Autoregressive Stability -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open StatLean.TimeSeries
open scoped Matrix
noncomputable section
namespace Hansen_METRICS.Ch14

/-- The scalar autoregression companion matrix over the complex numbers.
The first row contains the regression coefficients and successive rows
shift the lagged coordinates. -/
def arCompanion {p : ℕ} (b : Fin (p + 1) → ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (b j : ℂ) (fun k => if j = k.castSucc then 1 else 0) i

/-- A companion eigenvalue has a nonzero eigenvector over the complex numbers. -/
def IsCompanionEigenvalue {p : ℕ} (b : Fin (p + 1) → ℝ) (lam : ℂ) : Prop :=
  ∃ v : Fin (p + 1) → ℂ, v ≠ 0 ∧ arCompanion b *ᵥ v = lam • v

private lemma companion_head {p : ℕ} (b : Fin (p + 1) → ℝ) (v : Fin (p + 1) → ℂ) :
    (arCompanion b *ᵥ v) 0 = ∑ j, (b j : ℂ) * v j := by
  simp [arCompanion, Matrix.mulVec, dotProduct]

private lemma companion_tail {p : ℕ} (b : Fin (p + 1) → ℝ) (v : Fin (p + 1) → ℂ) (i : Fin p) :
    (arCompanion b *ᵥ v) i.succ = v i.castSucc := by
  simp [arCompanion, Matrix.mulVec, dotProduct, ite_mul]

private lemma ar_aeval {p : ℕ} (b : Fin p → ℝ) (z : ℂ) :
    Polynomial.aeval z (arPoly b) = 1 - ∑ i, (b i : ℂ) * z ^ ((i : ℕ) + 1) := by
  simp [arPoly]

private lemma ar_aeval_inv {p : ℕ} (b : Fin (p + 1) → ℝ) {lam : ℂ} (hlam : lam ≠ 0) :
    Polynomial.aeval lam⁻¹ (arPoly b) = 0 ↔
      (∑ i, (b i : ℂ) * (lam⁻¹) ^ (i : ℕ)) = lam := by
  rw [ar_aeval, sub_eq_zero]
  simp_rw [pow_succ, ← mul_assoc]
  rw [← Finset.sum_mul]
  constructor
  · intro h
    calc
      (∑ i, (b i : ℂ) * lam⁻¹ ^ (i : ℕ)) = ((∑ i, (b i : ℂ) * lam⁻¹ ^ (i : ℕ)) * lam⁻¹) * lam := by
        rw [mul_assoc, inv_mul_cancel₀ hlam, mul_one]
      _ = lam := by rw [← h, one_mul]
  · intro h
    rw [h, mul_inv_cancel₀ hlam]

private lemma companion_nonzero_eigenvalue {p : ℕ} (b : Fin (p + 1) → ℝ) {lam : ℂ} (hlam : lam ≠ 0) :
    IsCompanionEigenvalue b lam ↔ Polynomial.aeval lam⁻¹ (arPoly b) = 0 := by
  rw [ar_aeval_inv b hlam]
  constructor
  · rintro ⟨v, hV, hEq⟩
    have hHead : (∑ j, (b j : ℂ) * v j) = lam * v 0 := by
      simpa only [companion_head, Pi.smul_apply, smul_eq_mul] using congrFun hEq 0
    have hTail (i : Fin p) : v i.castSucc = lam * v i.succ := by
      simpa only [companion_tail, Pi.smul_apply, smul_eq_mul] using congrFun hEq i.succ
    have hCoord (i : Fin (p + 1)) : v i = (lam⁻¹) ^ (i : ℕ) * v 0 := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hi : v i.castSucc = lam⁻¹ ^ (i : ℕ) * v 0 := ih
        calc
          v i.succ = lam⁻¹ * v i.castSucc := by
            rw [hTail i, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
          _ = _ := by rw [hi, Fin.val_succ, pow_succ]; ring
    have hV₀ : v 0 ≠ 0 := by
      intro h
      apply hV
      funext i
      rw [hCoord i, h, mul_zero]
      rfl
    have hSum : (∑ j, (b j : ℂ) * v j) =
        (∑ j, (b j : ℂ) * lam⁻¹ ^ (j : ℕ)) * v 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hCoord j, mul_assoc]
    rw [hSum] at hHead
    exact mul_right_cancel₀ hV₀ hHead
  · intro h
    let v : Fin (p + 1) → ℂ := fun i => (lam⁻¹) ^ (i : ℕ)
    refine ⟨v, ?_, ?_⟩
    · intro hv
      simpa [v] using congrFun hv (0 : Fin (p + 1))
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [v, companion_head, Pi.smul_apply, smul_eq_mul, Fin.val_zero, pow_zero, mul_one] using h
      · simp only [companion_tail, Pi.smul_apply, smul_eq_mul, v, Fin.val_castSucc, Fin.val_succ, pow_succ]
        rw [mul_comm ((lam⁻¹) ^ (j : ℕ)), ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]

private lemma companion_stability {p : ℕ} (b : Fin (p + 1) → ℝ) :
    NoRootClosedDisc b ↔ ∀ lam : ℂ, IsCompanionEigenvalue b lam → ‖lam‖ < 1 := by
  constructor
  · intro h lam hE
    by_cases hlam : lam = 0
    · simp [hlam]
    · by_contra! hNorm
      have hNormInv : ‖lam⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hNorm
      exact h lam⁻¹ hNormInv ((companion_nonzero_eigenvalue b hlam).mp hE)
  · intro h z hz hZero
    have hz0 : z ≠ 0 := by
      intro h'
      simp [h', ar_aeval] at hZero
    have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hE := (companion_nonzero_eigenvalue b hzi).mpr (by simpa using hZero)
    have hn := h z⁻¹ hE
    rw [norm_inv] at hn
    exact (not_lt_of_ge hz) ((inv_lt_one₀ (norm_pos_iff.mpr hz0)).mp hn)

/-- ECON Theorem 14.23.
For a general AR companion matrix the closed-unit-disc lag-polynomial
condition is equivalent to eigenvalues strictly inside the unit disc. The
condition gives an absolutely convergent, strictly stationary and ergodic
causal autoregression. -/
theorem theorem_14_23 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {e : ℤ → Ω → ℝ} (hMeas : ∀ t, Measurable (e t)) (hErg : ErgodicProcess P e)
    (hInt : Integrable (e 0) P) (b : Fin (p + 1) → ℝ) (c : ℝ) :
    (NoRootClosedDisc b ↔ ∀ lam : ℂ, IsCompanionEigenvalue b lam → ‖lam‖ < 1) ∧
    (NoRootClosedDisc b →
      let w := armaPsi b (Fin.elim0 : Fin 0 → ℝ)
      let Y := fun t ω => c / (1 - ∑ i, b i) + linearFilter w e t ω
      (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => w j * e (t - j) ω)) ∧
      StrictlyStationary P Y ∧ ErgodicProcess P Y ∧ SatisfiesARMA P b Fin.elim0 c Y e) := by
  refine ⟨companion_stability b, fun h => ?_⟩
  obtain ⟨hS, hStat, hE, hR, _⟩ := theorem_14_25 hMeas hErg hInt h (Fin.elim0 : Fin 0 → ℝ) c
  exact ⟨hS, hStat, hE, hR⟩

end Hansen_METRICS.Ch14
