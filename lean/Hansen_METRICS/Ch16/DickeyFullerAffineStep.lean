import Hansen_METRICS.Ch16.DickeyFullerStepIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Scalar moment identities for the Dickey-Fuller step path. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Interval

namespace Hansen_METRICS.Ch16

/-- A weighted integral against the scalar sample step path is the sum
of the integrated weights times the corresponding lagged levels. -/
theorem scalarPathIntegral_seriesStepPath (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) :
    (unitPathIntegral w 0 1 (seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i)))).ofLp 0 =
      ∑ i ∈ Finset.range n, (∫ t in ((i : ℝ)/n)..((i+1 : ℝ)/n), w t) * x i := by
  let p : UnitPath 1 := seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i))
  let a (i : ℕ) : ℝ := (i : ℝ) / n
  let f (t : ℝ) := w t * unitPathCoordinate p 0 t
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : Monotone a := by
    intro i j hij
    exact (div_le_div_iff_of_pos_right hnR).2 (by exact_mod_cast hij)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a n = 1 := div_self hnR.ne'
  have hcell (i : ℕ) (hi : i < n) : f =ᵐ[volume.restrict (Ι (a i) (a (i+1)))] fun t => w t * x i := by
    rw [uIoc_of_le (ha (Nat.le_succ i))]
    change ∀ᵐ t ∂volume.restrict (Ioc (a i) (a (i+1))), f t = w t * x i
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
    change w t * unitPathCoordinate p 0 t = _
    unfold unitPathCoordinate
    rw [dite_eq_left hI]
    change w t * x (min n ⌊(n : ℝ) * t⌋₊) = _
    rw [hfloor, min_eq_right hi.le]
  have hInt (i : ℕ) (hi : i < n) :
      IntervalIntegrable f volume (a i) (a (i+1)) :=
    (intervalIntegrable_congr_ae (hcell i hi)).mpr
      ((hw.mul (continuous_const : Continuous fun _ : ℝ => x i)).intervalIntegrable (a i) (a (i+1)))
  change (∫ t in (0 : ℝ)..1, f t) = _
  calc
    _ = ∫ t in a 0..a n, f t := by rw [ha0, haN]
    _ = _ := by
      rw [← intervalIntegral.sum_integral_adjacent_intervals hInt]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [intervalIntegral.integral_congr_ae_restrict (hcell i (Finset.mem_range.mp hi)),
        intervalIntegral.integral_mul_const]
      simp only [a, Nat.cast_add, Nat.cast_one]

/-- The constant-weight step-path integral is the average of the lagged levels. -/
theorem scalarPathMean_seriesStepPath (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ) :
    (unitPathIntegral (fun _ => 1) 0 1 (seriesStepPath n
      (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i)))).ofLp 0 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
  rw [scalarPathIntegral_seriesStepPath n hn x continuous_const, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  congr 1
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- A step reading at each right endpoint against a level held constant on
the cell equals the time-weighted integral plus half a cell times the mean. -/
theorem scalarPathTime_seriesStepPath (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ) :
    let p := seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i))
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((i.val+1 : ℝ)/n) * x i =
      (unitPathIntegral id 0 1 p).ofLp 0 + ((n : ℝ)⁻¹/2) * (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0 := by
  dsimp only
  rw [scalarPathIntegral_seriesStepPath n hn x continuous_id, scalarPathMean_seriesStepPath n hn x]
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [show (n : ℝ)⁻¹ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) =
     ((n : ℝ)⁻¹ / 2 * (n : ℝ)⁻¹) * ∑ i : Fin n, x i by ring,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [id_eq, integral_id]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

end Hansen_METRICS.Ch16

