import Hansen_METRICS.Ch16.EngleGrangerNormalInputs
import Mathlib.Probability.Distributions.Geometric

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A squared diagonal sample-Gram error cannot have finite mean if one
observation in its column lacks a fourth moment. No independence is needed. -/
theorem engleGranger_gram_diagonal_square_not_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n q : ℕ}
    (X : Ω → Matrix (Fin n) (Fin q) ℝ) (i : Fin n) (j : Fin q) (a : ℝ)
    (hX : Measurable (fun ω => X ω i j))
    (h₄ : ¬ Integrable (fun ω => (X ω i j)^4) P) :
    ¬ Integrable (fun ω => ((n : ℝ)⁻¹ * ((X ω)ᵀ * X ω) j j - a)^2) P := by
  intro h
  let G (ω : Ω) := ((X ω)ᵀ * X ω) j j
  let E (ω : Ω) := (n : ℝ)⁻¹ * G ω - a
  have hE : Integrable (fun ω => (E ω)^2) P := h
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hDom : Integrable (fun ω => (2*(n : ℝ)^2)*((E ω)^2+a^2)) P :=
    (hE.add (integrable_const (a^2))).const_mul _
  apply h₄
  apply hDom.mono' (hX.pow_const 4).aestronglyMeasurable
  filter_upwards with ω
  have hG (ω : Ω) : G ω = ∑ k : Fin n, (X ω k j)^2 := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have hLe : (X ω i j)^2 ≤ G ω := by
    rw [hG]
    exact Finset.single_le_sum (f := fun k : Fin n => (X ω k j)^2)
      (fun k _ => sq_nonneg (X ω k j)) (Finset.mem_univ i)
  have hPos : 0 ≤ G ω := (sq_nonneg _).trans hLe
  have hEq : G ω = (n : ℝ)*(E ω+a) := by
    simp only [E, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (X ω i j)^4)]
  calc
    _ = ((X ω i j)^2)^2 := by ring
    _ ≤ (G ω)^2 := pow_le_pow_left₀ (sq_nonneg _) hLe 2
    _ = (n : ℝ)^2*(E ω+a)^2 := by rw [hEq,mul_pow]
    _ ≤ _ := by
      have h₂ : (E ω+a)^2 ≤ 2*((E ω)^2+a^2) := by nlinarith [sq_nonneg (E ω-a)]
      calc _ ≤ (n : ℝ)^2 * (2*((E ω)^2+a^2)) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
           _ = _ := by ring

/-- ECON Theorem 16.20. A geometric heavy-tail marginal has a finite moment of order 5/2
and an infinite fourth moment. The marginal can be centered for an iid law. -/
theorem engleGranger_exists_subfourth_marginal :
    ∃ (P : Measure ℕ) (u : ℕ → ℝ), IsProbabilityMeasure P ∧
      Integrable (fun k => |u k| ^ (5/2 : ℝ)) P ∧ ¬ Integrable (fun k => (u k)^4) P := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨63/64, by norm_num⟩
  let P := geometricMeasure p
  let u (k : ℕ) : ℝ := 4^k
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val h
    norm_num [p] at hh
  have hPow : (4 : ℝ) ^ (5/2 : ℝ) = 32 := by
    calc
      _ = ((2 : ℝ)^((2 : ℕ) : ℝ))^(5/2 : ℝ) := by norm_num [Real.rpow_natCast]
      _ = (2 : ℝ)^(2*(5/2) : ℝ) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ)^((5 : ℕ) : ℝ) := by norm_num
      _ = _ := by norm_num [Real.rpow_natCast]
  refine ⟨P, u, inferInstance, (integrable_geometricMeasure_iff hp).2 ?_, ?_⟩
  · have hGeom : Summable fun k : ℕ => (1/2 : ℝ)^k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (hGeom.mul_right (63/64 : ℝ)).congr fun k => ?_
    have hu : 0 ≤ u k := by dsimp [u]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg (Real.rpow_nonneg hu _)]
    have hExp : (u k) ^ (5/2 : ℝ) = (32 : ℝ)^k := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), hPow, Real.rpow_natCast]
    rw [hExp]
    change (1/2 : ℝ)^k*(63/64) = (1-63/64 : ℝ)^k*(63/64)*32^k
    rw [mul_right_comm, ← mul_pow]
    norm_num
  · intro h
    have hs := (integrable_geometricMeasure_iff hp).1 h
    have heq (k : ℕ) : (1 - (p : ℝ)) ^ k * (p : ℝ) * ‖(u k)^4‖ = (4 : ℝ)^k*(63/64) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (u k)^4)]
      change (1-63/64 : ℝ)^k*(63/64)*((4:ℝ)^k)^4 = _
      rw [← pow_mul, mul_comm k 4, pow_mul, mul_right_comm, ← mul_pow]
      norm_num
    have hBad := (hs.congr heq).tendsto_atTop_zero
    have hLarge : ∀ k : ℕ, (63/64 : ℝ) ≤ (4 : ℝ)^k*(63/64) := fun k => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
        (by norm_num : (0 : ℝ) ≤ 63/64)
    have h : (63/64 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hBad hLarge
    norm_num at h

end Hansen_METRICS.Ch16
