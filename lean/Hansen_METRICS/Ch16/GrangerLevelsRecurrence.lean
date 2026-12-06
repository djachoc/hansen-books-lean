import Hansen_METRICS.Ch16.GrangerStationary
import Hansen_METRICS.Ch16.GrangerSeries
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

/-- ECON Theorem 16.17. Radial summability bounds coefficients geometrically. -/
theorem granger_radial_coeff_bound {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ}
    (hρ : 1 < ρ) (hA : Summable (fun j => ρ^j * ‖A j‖)) :
    ∃ C : ℝ, ∀ n, ‖A n‖ ≤ C * (ρ⁻¹)^n := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  refine ⟨∑' j, ρ^j * ‖A j‖, fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ₀ _), mul_comm]
  exact hA.le_tsum n (fun j _ => mul_nonneg (pow_nonneg hρ₀.le _) (norm_nonneg _))

/-- ECON Theorem 16.17. Radial summability controls the unweighted series. -/
theorem granger_radial_unweighted {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ}
    (hρ : 1 < ρ) (hA : Summable (fun j => ρ^j * ‖A j‖)) :
    Summable (fun n => ‖A n‖) :=
  hA.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hρ.le))

/-- ECON Theorem 16.17. The coefficient first moment is summable under a
geometric bound at a radius greater than one. -/
theorem granger_radial_first_moment {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ}
    (hρ : 1 < ρ) (hA : Summable (fun j => ρ^j * ‖A j‖)) :
    Summable (fun n : ℕ => (n : ℝ) * ‖A n‖) := by
  obtain ⟨C,hC⟩ := granger_radial_coeff_bound hρ hA
  have hs' : ‖ρ⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_lt_one.trans hρ).le)]
    exact inv_lt_one_of_one_lt₀ hρ
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hs').mul_left C
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  simpa only [pow_one, mul_left_comm C] using
    (mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg n))

/-- ECON Theorem 16.17. Delaying the coefficient sequence preserves radial
summability. -/
theorem granger_radial_delay {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ}
    (hA : Summable (fun j => ρ^j * ‖A j‖)) :
    Summable (fun j => ρ^j * ‖grangerDelay A j‖) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [grangerDelay, pow_succ', mul_assoc] using hA.mul_left ρ

/-- ECON Theorem 16.17. Fixed-date levels grow at most linearly in the lag
under stationary differences with a constant drift. -/
theorem granger_lag_level_growth [IsProbabilityMeasure P]
    (Y D : ℤ → TimeSeriesL2 P m) (d : EuclideanSpace ℝ (Fin m)) (hD : StrictStationaryL2 D)
    (hDiff : ∀ t, Y t-Y (t-1) = constantTimeSeriesL2 P d + D t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℤ, ∀ n : ℕ, ‖Y (t-n)‖ ≤ ‖Y t‖ + (n : ℝ)*C := by
  let c := constantTimeSeriesL2 P d
  let C := ‖c‖ + ‖D 0‖
  refine ⟨C, add_nonneg (norm_nonneg _) (norm_nonneg _), fun t n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hDiff (t-n)
    have heq : Y (t-(n+1 : ℕ)) = Y (t-n) - (c+D (t-n)) := by
      rw [show t - ((n+1 : ℕ) : ℤ) = t-(n : ℤ)-1 by omega]
      rw [← hstep]
      abel
    rw [heq, Nat.cast_succ]
    calc
      _ ≤ ‖Y (t-n)‖ + ‖c+D (t-n)‖ := norm_sub_le _ _
      _ ≤ (‖Y t‖+(n : ℝ)*C) + C := by
        refine add_le_add ih ((norm_add_le _ _).trans ?_)
        dsimp [C]
        rw [granger_stationary_norm D hD (t-n)]
      _ = _ := by ring

/-- ECON Theorem 16.17. A coefficient first moment controls convolution
against a process with at most linearly growing lag norms. -/
theorem granger_filter_growth_summable (Y : ℤ → TimeSeriesL2 P m)
    {C : ℝ} (hY : ∀ t : ℤ, ∀ n : ℕ, ‖Y (t-n)‖ ≤ ‖Y t‖ + (n : ℝ)*C)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : Summable (fun n => ‖A n‖)) (hA' : Summable (fun n : ℕ => (n : ℝ)*‖A n‖)) (t : ℤ) :
    Summable (fun n : ℕ => ‖woldApply (A n) (Y (t-n))‖) := by
  have hs := (hA.mul_right ‖Y t‖).add (hA'.mul_right C)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  exact (granger_wold_norm (A n) _).trans
    ((mul_le_mul_of_nonneg_left (hY t n) (norm_nonneg _)).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 16.17. The coefficient identity converts the levels regression to its
error-correction form when the requisite L² sums exist. -/
theorem granger_levels_to_vecm [IsFiniteMeasure P] {r : ℕ}
    (Y e : ℤ → TimeSeriesL2 P m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (Alev : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hA : Summable (fun j => Alev (j+1)))
    (hVal : 1 - ∑' j : ℕ, Alev (j+1) = -(A*Bᵀ))
    (hL : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (Alev (j+1)) (Y (t-j-1)))
      (Y t - constantTimeSeriesL2 P a - e t))
    (hG : ∀ t : ℤ, Summable (fun j : ℕ => woldApply (vecmGammaFromLevels Alev j) (Y (t-j)))) :
    satisfiesVECM P Y e A B (vecmGammaFromLevels Alev) a := by
  let g := vecmGammaFromLevels Alev
  let L := A*Bᵀ
  intro t
  have hC := vecm_signed_coefficient_identity Alev hA
  have hC₀ : -(Alev 1) = -L - 1 - g 0 := by
    rw [hVal] at hC
    exact hC.1.symm
  have hC' (n : ℕ) : -(Alev (n+2)) = g n - g (n+1) := (hC.2 n).symm
  have hs₁ := (hG (t-1)).hasSum
  have hs₂ := (hG (t-2)).hasSum
  have hDiff : HasSum (fun j : ℕ => woldApply (g j) (Y (t-j-1) - Y (t-j-2)))
      ((∑' j : ℕ, woldApply (g j) (Y (t-1-j))) -
        (∑' j : ℕ, woldApply (g j) (Y (t-2-j)))) := by
    refine (hs₁.sub hs₂).congr_fun fun n => ?_
    simp only [g, granger_wold_map_sub, show t - (n:ℤ) - 1 = t-1-(n:ℤ) by omega,
      show t-(n:ℤ)-2=t-2-(n:ℤ) by omega]
  have hF : HasSum
    (fun j : ℕ => woldApply (g j - grangerDelay g j) (Y (t-1-j)))
    ((∑' j : ℕ, woldApply (g j) (Y (t-1-j))) -
      (∑' j : ℕ, woldApply (g j) (Y (t-2-j)))) := by
    have hs₂' := granger_sum_filter_delay (t := t-1)
      (hs₂.congr_fun fun n => by rw [show t-1-1-(n:ℤ)=t-2-(n:ℤ) by omega])
    simpa only [woldApply_sub] using hs₁.sub hs₂'
  have hAform : HasSum (fun j : ℕ => woldApply (Alev (j+1)) (Y (t-1-j)))
      (Y t - constantTimeSeriesL2 P a - e t) := by
    refine (hL t).congr_fun fun n => ?_
    rw [show t-1-(n:ℤ)=t-(n:ℤ)-1 by omega]
  have hEq (j : ℕ) : g j - grangerDelay g j = Alev (j+1) - grangerCurrent (L+1) j := by
    cases j with
    | zero =>
      simp only [grangerDelay, sub_zero, grangerCurrent, ↓reduceIte, zero_add]
      rw [← neg_neg (Alev 1), hC₀]
      abel
    | succ n =>
      simp only [grangerDelay, grangerCurrent, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      rw [show Alev (n+1+1) = -(g n - g (n+1)) from neg_eq_iff_eq_neg.mp (hC' n)]
      abel
  have hF' := (hAform.sub (granger_sum_filter_current (L+1) Y (t-1)))
  have hLast : ((∑' j : ℕ, woldApply (g j) (Y (t-1-j))) -
      ∑' j : ℕ, woldApply (g j) (Y (t-2-j))) =
      Y t - Y (t-1) - woldApply L (Y (t-1)) - constantTimeSeriesL2 P a - e t := by
    have he : (fun j : ℕ => woldApply (g j - grangerDelay g j) (Y (t-1-j))) =
        (fun j : ℕ => woldApply (Alev (j+1)) (Y (t-1-j)) -
          woldApply (grangerCurrent (L+1) j) (Y (t-1-j))) := by
      funext j
      rw [hEq, woldApply_sub]
    rw [← hF.tsum_eq, he, hF'.tsum_eq, woldApply_add, granger_wold_one]
    abel
  exact hLast ▸ hDiff

end Hansen_METRICS.Ch16
