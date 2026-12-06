import Hansen_METRICS.Ch16.DickeyFuller
import Hansen_METRICS.Ch16.PathIntegralExtension
import Hansen_METRICS.Ch16.MartingalePathAverages
import Mathlib.MeasureTheory.Function.Floor

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Interval

namespace Hansen_METRICS.Ch16

/-- Step paths on the finite sample grid have Borel-measurable time coordinates. -/
theorem seriesStepPath_mem_measurableUnitPaths {m : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin m)) :
    seriesStepPath n x ∈ measurableUnitPaths m := by
  intro j
  change Measurable (fun t : UnitTime => (x (min n ⌊(n : ℝ) * (t : ℝ)⌋₊)).ofLp j)
  exact (measurable_of_countable (fun i : ℕ => (x (min n i)).ofLp j)).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_subtype_coe))

/-- ECON Theorem 16.15. A function of a scalar step path has interval
integral equal to the average of its transformed left-endpoint samples. -/
theorem scalarStepPath_integral (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ) (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1,
      g (unitPathCoordinate (seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i))) 0 t)) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (x i) := by
  let p : UnitPath 1 := seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i))
  let a (i : ℕ) : ℝ := (i : ℝ) / n
  let f (t : ℝ) := g (unitPathCoordinate p 0 t)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : Monotone a := by
    intro i j hij
    exact (div_le_div_iff_of_pos_right hnR).2 (by exact_mod_cast hij)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a n = 1 := div_self hnR.ne'
  have hcell (i : ℕ) (hi : i < n) : f =ᵐ[volume.restrict (Ι (a i) (a (i+1)))]
      (fun _ => g (x i)) := by
    rw [uIoc_of_le (ha (Nat.le_succ i))]
    change ∀ᵐ t ∂volume.restrict (Ioc (a i) (a (i+1))), f t = g (x i)
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hN : ∀ᵐ t : ℝ ∂volume, t ≠ a (i+1) := by
      rw [ae_iff]
      simp
    filter_upwards [hN] with t hne ht
    have hl := ht.1.le
    have hh := lt_of_le_of_ne ht.2 hne
    have hI : t ∈ UnitTime := ⟨ha0 ▸ (ha (Nat.zero_le i)).trans hl,
      haN ▸ ht.2.trans (ha (Nat.succ_le_of_lt hi))⟩
    have hfloor : ⌊(n : ℝ) * t⌋₊ = i := by
      apply (Nat.floor_eq_iff (by have := hI.1; positivity)).2
      constructor
      · exact (div_le_iff₀ hnR).1 hl |>.trans_eq (mul_comm t (n : ℝ))
      · simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using (lt_div_iff₀ hnR).1 hh
    change g (unitPathCoordinate p 0 t) = _
    unfold unitPathCoordinate
    rw [dite_eq_left hI]
    change g (x (min n ⌊(n : ℝ) * t⌋₊)) = _
    rw [hfloor, min_eq_right hi.le]
  have hInt (i : ℕ) (hi : i < n) :
      IntervalIntegrable f volume (a i) (a (i+1)) :=
    (intervalIntegrable_congr_ae (hcell i hi)).mpr intervalIntegrable_const
  change (∫ t in (0 : ℝ)..1, f t) = _
  rw [← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals hInt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_congr_ae_restrict (hcell i (Finset.mem_range.mp hi)),
    intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  simp only [a, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- On a scalar step path the square integral is the exact average of
the squared left-endpoint samples. -/
theorem scalarPathSquareIntegral_seriesStepPath (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ) :
    scalarPathSquareIntegral (seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i))) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (x i)^2 :=
  scalarStepPath_integral n hn x (· ^ 2)

end Hansen_METRICS.Ch16


