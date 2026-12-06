import Hansen_METRICS.Ch29.HonestForestCubeOccupancy
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29

private theorem forest_measurableSet_estimateSet_eq {J Seed : Type*}
    [Fintype J] [MeasurableSpace Seed] (I : Seed → Finset J)
    (hI : ∀ j, MeasurableSet {seed | j ∈ I seed}) (u : Finset J) :
    MeasurableSet {seed | I seed = u} := by
  rw [show {seed | I seed = u} =
      ⋂ j : J, {seed | j ∈ I seed ↔ j ∈ u} by
    ext seed
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff]]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j ∈ u
  · simpa [hj] using hI j
  · have hnot : MeasurableSet {seed | j ∉ I seed} := (hI j).compl
    simpa only [hj, iff_false] using hnot

/-- ECON Result (29.17). The grid exception event is jointly measurable when the
estimation subset is determined by the seed. -/
theorem forest_measurableSet_seed_gridBad {Ω Seed J : Type*}
    [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Seed] {d m : ℕ}
    (X : J → Ω → Fin d → ℝ) (hXm : ∀ j, Measurable (X j))
    (I : Seed → Finset J) (hI : ∀ j, MeasurableSet {seed | j ∈ I seed})
    (p₀ ε : ℝ) :
    MeasurableSet {z : Ω × Seed | ForestGridBad (m := m) (I z.2) (fun j => X j z.1) p₀ ε} := by
  let B (u : Finset J) := {ω | ForestGridBad (m := m) u (fun j => X j ω) p₀ ε}
  let T (u : Finset J) := {seed | I seed = u}
  rw [show {z : Ω × Seed | ForestGridBad (m := m) (I z.2) (fun j => X j z.1) p₀ ε} =
      ⋃ u : Finset J, (B u) ×ˢ (T u) by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨I z.2, hz, rfl⟩
    · intro hz
      obtain ⟨u, hBu, hTu⟩ := mem_iUnion.mp hz
      change I z.2 = u at hTu
      change ForestGridBad (m := m) u (fun j => X j z.1) p₀ ε at hBu
      change ForestGridBad (m := m) (I z.2) (fun j => X j z.1) p₀ ε
      rw [hTu]
      exact hBu]
  exact MeasurableSet.iUnion fun u =>
    (forest_measurableSet_gridBad X hXm u p₀ ε).prod (forest_measurableSet_estimateSet_eq I hI u)

/-- ECON Result (29.17). Conditioning on the seed preserves independent uniform
cube observations in its selected estimation subset. The grid bound is uniform
over all such subsets whose size is bounded below. -/
theorem forest_cube_seed_grid_bad_probability {Ω Seed J : Type*}
    [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d m : ℕ} (hm : 0 < m)
    (X : J → Ω → Fin d → ℝ) (hX : iIndepFun X μ) (hXm : ∀ j, Measurable (X j))
    (hLaw : ∀ j, Measure.map (X j) μ = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (I : Seed → Finset J) (hI : ∀ j, MeasurableSet {seed | j ∈ I seed})
    {N p₀ ε : ℝ} (hN : ∀ seed, N ≤ (I seed).card) (hp₀ : 0 ≤ p₀)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let rate (c : ℝ) := c * log c - c + 1
    (μ.prod ν).real {z : Ω × Seed | ForestGridBad (m := m) (I z.2) (fun j => X j z.1) p₀ ε} ≤
      (Fintype.card (ForestGridIndex d m) : ℝ) *
        (exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε))) := by
  intro rate
  let bad := {z : Ω × Seed | ForestGridBad (m := m) (I z.2) (fun j => X j z.1) p₀ ε}
  let f := bad.indicator (fun _ => (1 : ℝ))
  let D := (Fintype.card (ForestGridIndex d m) : ℝ) *
      (exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε)))
  have hBad : MeasurableSet bad := forest_measurableSet_seed_gridBad X hXm I hI p₀ ε
  have hInt : Integrable f (μ.prod ν) := (integrable_const (1 : ℝ)).indicator hBad
  have hSec (seed : Seed) : (∫ ω, f (ω,seed) ∂μ)
      = μ.real {ω | ForestGridBad (m := m) (I seed) (fun j => X j ω) p₀ ε} := by
    let B := {ω | ForestGridBad (m := m) (I seed) (fun j => X j ω) p₀ ε}
    change (∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real B
    rw [integral_indicator (forest_measurableSet_gridBad X hXm (I seed) p₀ ε),
      setIntegral_one_eq_measureReal]
  have hR₁ : 0 < rate (1-ε) := forest_relative_occupancy_rate_pos (sub_pos.mpr hε.2)
    (by linarith only [hε.1])
  have hR₂ : 0 < rate (1+ε) := forest_relative_occupancy_rate_pos (by linarith only [hε.1])
    (by linarith only [hε.1])
  have hBound (seed : Seed) : (∫ ω, f (ω,seed) ∂μ) ≤ D := by
    rw [hSec]
    refine (forest_cube_grid_bad_probability hm X hX hXm hLaw (I seed) hε).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hNP := neg_le_neg (mul_le_mul_of_nonneg_right (hN seed) hp₀)
    exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hNP hR₁.le))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hNP hR₂.le))
  change (μ.prod ν).real bad ≤ D
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator hBad]
  change (∫ z, f z ∂μ.prod ν) ≤ D
  rw [integral_prod_symm _ hInt]
  calc
    _ ≤ ∫ _seed : Seed, D ∂ν := integral_mono hInt.swap.integral_prod_left (integrable_const _) hBound
    _ = _ := by simp

end Hansen_METRICS.Ch29
