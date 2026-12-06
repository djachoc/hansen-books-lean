import Hansen_METRICS.Ch16.GridRiemannSums
import Hansen_METRICS.Ch16.PathIntegralExtension
import Hansen_METRICS.Ch16.VaryingPathReadout
import Mathlib.Topology.Order.ProjIcc

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace Hansen_METRICS.Ch16

/-- A grid point in the unit interval, clipping indices beyond the final cell. -/
def levelGridTime (n i : ℕ) : UnitTime :=
  ⟨((min n i : ℕ) : ℝ)/n, by
    constructor
    · positivity
    · by_cases hn : n = 0
      · simp [hn]
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
          (by exact_mod_cast min_le_left n i)⟩

/-- Evaluating the sample step path at a grid endpoint recovers its sample index. -/
theorem seriesGridIndex_levelGridTime (n i : ℕ) :
    (seriesGridIndex n (levelGridTime n i)).val = min n i := by
  by_cases hn : n = 0
  · simp [hn, seriesGridIndex]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [seriesGridIndex, levelGridTime]
  rw [show (n : ℝ) * (((min n i : ℕ) : ℝ)/n) = ((min n i : ℕ) : ℝ) from by field_simp,
    Nat.floor_natCast]
  exact min_eq_right (min_le_left n i)

/-- A normalized consecutive block of weighted right-endpoint path evaluations. -/
def weightedLevelGridReadout {m : ℕ} (w : ℝ → ℝ) (n start count divisor : ℕ)
    (p : UnitPath m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j => (divisor : ℝ)⁻¹ * ∑ i : Fin count,
    w (levelGridTime n (start+i.val+1)).val * p (levelGridTime n (start+i.val+1),j))

/-- All normalized right-endpoint readouts have a common Lipschitz bound
when the divisor is at least the count and the weight is bounded. -/
theorem weightedLevelGridReadout_lipschitz {m : ℕ} {w : ℝ → ℝ} {W : ℝ≥0}
    (hw : ∀ t ∈ UnitTime, ‖w t‖ ≤ W) :
    ∃ L : ℝ≥0, ∀ n start count divisor : ℕ, count ≤ divisor →
      LipschitzWith L (weightedLevelGridReadout (m := m) w n start count divisor) := by
  let pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap
  refine ⟨‖pack‖₊ * W, fun n start count divisor hcount => ?_⟩
  let g := fun (p : UnitPath m) (j : Fin m) => (divisor : ℝ)⁻¹ * ∑ i : Fin count,
    w (levelGridTime n (start+i.val+1)).val * p (levelGridTime n (start+i.val+1),j)
  change LipschitzWith _ (pack ∘ g)
  apply pack.lipschitzWith.comp
  apply LipschitzWith.of_dist_le_mul
  intro p q
  apply (dist_pi_le_iff (mul_nonneg W.property dist_nonneg)).2
  intro j
  by_cases hd : divisor = 0
  · simpa [g, hd] using mul_nonneg W.property (dist_nonneg (x := p) (y := q))
  have hdR : 0 < (divisor : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  change ‖(divisor : ℝ)⁻¹ * (∑ i : Fin count, _) -
    (divisor : ℝ)⁻¹ * (∑ i : Fin count, _)‖ ≤ (W : ℝ) * dist p q
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hdR.le)]
  have hTerm (i : Fin count) :
      ‖w (levelGridTime n (start+i.val+1)).val * p (levelGridTime n (start+i.val+1),j) -
        w (levelGridTime n (start+i.val+1)).val * q (levelGridTime n (start+i.val+1),j)‖ ≤
        (W : ℝ) * dist p q := by
    rw [← mul_sub, norm_mul, dist_eq_norm]
    exact mul_le_mul (hw _ (levelGridTime n _).property)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (p-q) _) (norm_nonneg _) W.property
  calc
    _ ≤ (divisor : ℝ)⁻¹ * ∑ i : Fin count, ‖_‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hdR.le)
    _ ≤ (divisor : ℝ)⁻¹ * ∑ _ : Fin count, (W : ℝ) * dist p q :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hTerm i)) (inv_nonneg.mpr hdR.le)
    _ = ((divisor : ℝ)⁻¹ * count) * ((W : ℝ) * dist p q) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      apply mul_le_of_le_one_left (mul_nonneg W.property dist_nonneg)
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_le_one hdR).2 (by exact_mod_cast hcount)

/-- Each weighted sample readout converges on a continuous path when both
grid endpoints and the divisor relative to the sample size converge. -/
theorem weightedLevelGridReadout_tendsto {m : ℕ} {w : ℝ → ℝ} (hw : Continuous w)
    (start count divisor : ℕ → ℕ) (hgrid : ∀ n, start n + count n ≤ n)
    {a b γ : ℝ} (haI : a ∈ UnitTime) (hbI : b ∈ UnitTime) (hab : a ≤ b) (hγ : γ ≠ 0)
    (ha : Tendsto (fun n : ℕ => (start n : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => ((start n + count n : ℕ) : ℝ) / n) atTop (𝓝 b))
    (hD : Tendsto (fun n : ℕ => (divisor n : ℝ) / n) atTop (𝓝 γ))
    (p : UnitPath m) (hp : ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))) :
    Tendsto (fun n => weightedLevelGridReadout w n (start n) (count n) (divisor n) p) atTop
      (𝓝 (γ⁻¹ • unitPathIntegral w a b p)) := by
  let clamp := projIcc (0 : ℝ) 1 zero_le_one
  let g (j : Fin m) (t : ℝ) := w t * p (clamp t,j)
  have hg (j : Fin m) : Continuous (g j) := hw.mul ((hp j).comp continuous_projIcc)
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toHomeomorph.isEmbedding.tendsto_nhds_iff).2
  apply tendsto_pi_nhds.mpr
  intro j
  have hR := tendsto_right_grid_sum (hg j) start count hgrid ha hb
  have hInt : (∫ t in a..b, g j t) = ∫ t in a..b, w t * unitPathCoordinate p j t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have htI : t ∈ UnitTime := ⟨haI.1.trans ht.1, ht.2.trans hbI.2⟩
    simp only [g, clamp, projIcc_of_mem zero_le_one htI, unitPathCoordinate, dite_eq_left htI]
  rw [hInt] at hR
  have hh := (hD.inv₀ hγ).mul hR
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change ((divisor n : ℝ) / n)⁻¹ * ((n : ℝ)⁻¹ *
    ∑ j' ∈ Finset.range (count n), g j (((start n + j' + 1 : ℕ) : ℝ) / n)) =
    (divisor n : ℝ)⁻¹ * ∑ i : Fin (count n), w (levelGridTime n (start n+i.val+1)).val *
      p (levelGridTime n (start n+i.val+1),j)
  have hFactor : ((divisor n : ℝ) / n)⁻¹ * (n : ℝ)⁻¹ = (divisor n : ℝ)⁻¹ := by
    by_cases hd : (divisor n : ℝ) = 0
    · simp [hd]
    · field_simp
  rw [← Fin.sum_univ_eq_sum_range (fun j' : ℕ => g j (((start n + j' + 1 : ℕ) : ℝ) / n)),
    ← mul_assoc, hFactor]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : start n + i.val + 1 ≤ n := by have := hgrid n; have := i.isLt; omega
  have htime : (levelGridTime n (start n+i.val+1)).val =
      ((start n+i.val+1 : ℕ) : ℝ)/n := by simp [levelGridTime, min_eq_right hi]
  have hc : clamp (levelGridTime n (start n+i.val+1)).val = levelGridTime n (start n+i.val+1) :=
    projIcc_of_mem _ (levelGridTime n (start n+i.val+1)).property
  rw [← htime]
  simp only [g, hc]

end Hansen_METRICS.Ch16

