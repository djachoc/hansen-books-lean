import Mathlib.Probability.Process.HittingTime
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace Hansen_METRICS.Ch23

/-- A regular time grid of width `1 / (n + 1)`. The horizon is an
integer, so its final cell ends exactly at the horizon. -/
def thresholdTimeGrid (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (n+1 : ℕ)

theorem thresholdTimeGrid_mono (n : ℕ) : Monotone (thresholdTimeGrid n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem thresholdTimeGrid_final (n T : ℕ) :
    thresholdTimeGrid n (T * (n+1)) = T := by
  unfold thresholdTimeGrid
  push_cast
  exact mul_div_cancel_right₀ _ (by positivity)

private theorem thresholdTimeGrid_step (n i : ℕ) :
    dist (thresholdTimeGrid n (i+1)) (thresholdTimeGrid n i) = 1 / ((n : ℝ)+1) := by
  have hi := thresholdTimeGrid_mono n (Nat.le_succ i)
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi))]
  simp only [thresholdTimeGrid, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_succ,
    NNReal.coe_add, NNReal.coe_one]
  ring

private theorem thresholdTimeGrid_floor {T : ℕ} {t : ℝ≥0} (ht : t ≤ T) (n : ℕ) :
    ∃ i ≤ T * (n+1), dist (thresholdTimeGrid n i) t ≤ 1 / ((n : ℝ) + 1) := by
  let d := (n : ℝ) + 1
  let i := ⌊d * (t : ℝ)⌋₊
  have hd : 0 < d := by dsimp [d]; positivity
  have hi : (i : ℝ) ≤ d * (t : ℝ) := Nat.floor_le (mul_nonneg hd.le t.property)
  have hi' : d * (t : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hT : (t : ℝ) ≤ T := by exact_mod_cast ht
  refine ⟨i, ?_, ?_⟩
  · have h := hi.trans (mul_le_mul_of_nonneg_left hT hd.le)
    exact_mod_cast (show (i : ℝ) ≤ (T : ℝ) * ((n : ℝ) + 1) by
      simpa only [d, mul_comm] using h)
  · rw [dist_comm, NNReal.dist_eq]
    have hgrid : (thresholdTimeGrid n i : ℝ) = (i : ℝ) / d := by simp [thresholdTimeGrid, d]
    rw [hgrid, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa only [mul_comm] using hi)))]
    apply (le_div_iff₀ hd).mpr
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith

private theorem thresholdTimeGrid_width_tendsto :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simp only [one_div, ← Nat.cast_succ]
  exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
    (tendsto_add_atTop_nat 1)

/-- The bounded-horizon stopped payoff for the path with a given barrier. -/
def thresholdCrossingPayoff {Ω : Type*} (u : ℝ≥0 → Ω → ℝ) (T : ℕ) (barrier : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if ∃ t : ℝ≥0, t ≤ T ∧ barrier < u t ω then barrier else u T ω

/-- For a continuous path starting below the barrier, the stopped values
on increasingly fine regular grids tend to the barrier if a crossing
occurs on the bounded interval, and to the terminal value otherwise. -/
theorem threshold_grid_stop_tendsto {Ω : Type*} (u : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hu : Continuous (fun t => u t ω)) (barrier : ℝ) (hstart : u 0 ω ≤ barrier) (T : ℕ) :
    let stopped (n : ℕ) := u (thresholdTimeGrid n
      (hittingBtwn (fun i => u (thresholdTimeGrid n i)) (Ioi barrier) 0 (T * (n+1)) ω)) ω
    Tendsto stopped atTop (𝓝 (thresholdCrossingPayoff u T barrier ω)) := by
  classical
  intro stopped
  unfold thresholdCrossingPayoff
  by_cases hCross : ∃ t : ℝ≥0, t ≤ T ∧ barrier < u t ω
  · rw [ite_eq_left hCross]
    obtain ⟨t, ht, htu⟩ := hCross
    let N (n : ℕ) := T * (n+1)
    let X (n i : ℕ) := u (thresholdTimeGrid n i)
    let k (n : ℕ) := hittingBtwn (X n) (Ioi barrier) 0 (N n) ω
    have hMesh (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ)+1) < δ :=
      thresholdTimeGrid_width_tendsto.eventually (Iio_mem_nhds hδ)
    have hEventually : ∀ᶠ n in atTop, ∃ i ∈ Icc 0 (N n), X n i ω ∈ Ioi barrier := by
      have hOpen : IsOpen {s : ℝ≥0 | barrier < u s ω} := isOpen_lt continuous_const hu
      obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen t htu
      filter_upwards [hMesh δ hδ] with n hn
      obtain ⟨i, hi, hd⟩ := thresholdTimeGrid_floor ht n
      exact ⟨i, ⟨Nat.zero_le _, hi⟩, hBall (hd.trans_lt hn)⟩
    have hUC : UniformContinuousOn (fun t => u t ω) (Icc (0 : ℝ≥0) T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hu.continuousOn
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hControl⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    filter_upwards [hEventually, hMesh δ hδ] with n hHit hn
    have hCrossed : barrier < X n (k n) ω := hittingBtwn_mem_set hHit
    have hk₀ : 0 < k n := by
      by_contra! h0
      have hz : k n = 0 := Nat.le_zero.mp h0
      rw [hz] at hCrossed
      exact hstart.not_gt (by simpa [X, thresholdTimeGrid] using hCrossed)
    have hk : k n ≤ N n := hittingBtwn_le ω
    have hPrev : X n (k n-1) ω ≤ barrier := by
      exact not_lt.mp (notMem_of_lt_hittingBtwn (by omega : k n-1 < k n) (Nat.zero_le _))
    have hIn (i : ℕ) (hi : i ≤ N n) : thresholdTimeGrid n i ∈ Icc (0 : ℝ≥0) T := by
      refine ⟨by positivity, ?_⟩
      exact ((thresholdTimeGrid_mono n) hi).trans_eq (thresholdTimeGrid_final n T)
    have hD := hControl _ (hIn (k n) hk) _ (hIn (k n-1) (Nat.sub_le _ _ |>.trans hk)) (by
      have hs := thresholdTimeGrid_step n (k n-1)
      rw [show k n - 1 + 1 = k n by omega] at hs
      rwa [hs])
    change dist (X n (k n) ω) barrier < ε
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hCrossed.le)]
    exact (sub_le_sub_left hPrev _).trans_lt (by
      change dist (X n (k n) ω) (X n (k n-1) ω) < ε at hD
      rw [Real.dist_eq, abs_of_nonneg (hPrev.trans hCrossed.le |> sub_nonneg.mpr)] at hD
      exact hD)
  · rw [ite_eq_right hCross]
    apply tendsto_const_nhds.congr
    intro n
    have hNone : ¬ ∃ i ∈ Icc 0 (T * (n+1)), u (thresholdTimeGrid n i) ω ∈ Ioi barrier := by
      rintro ⟨i, hi, h⟩
      exact hCross ⟨thresholdTimeGrid n i,
        ((thresholdTimeGrid_mono n) hi.2).trans_eq (thresholdTimeGrid_final n T), h⟩
    simp only [stopped, hittingBtwn_def, ite_eq_right hNone, thresholdTimeGrid_final]

end Hansen_METRICS.Ch23
