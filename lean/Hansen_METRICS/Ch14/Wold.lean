import Hansen_METRICS.Ch14.InnovationShift

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology ENNReal

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.16. The norm of the prediction error is independent of
the date for a covariance-stationary process. -/
theorem linearInnovation_norm_date {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y) (t : ℤ) :
    let Y₂ := fun s => (hY.memLp s).toLp (Y s)
    ‖linearInnovation Y₂ t‖ = ‖linearInnovation Y₂ 0‖ := by
  intro Y₂
  have h := inner_observation_innovation_shift hY 0 0 t
  change ⟪Y₂ (0 + t), linearInnovation Y₂ (0 + t)⟫ = ⟪Y₂ 0, linearInnovation Y₂ 0⟫ at h
  rw [zero_add, inner_observation_linearInnovation, inner_observation_linearInnovation] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 14.17. The Wold decomposition of a scalar covariance-stationary
process with positive innovation variance. -/
theorem theorem_14_17 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hσ : 0 < ‖linearInnovation (fun t => (hY.memLp t).toLp (Y t)) 0‖ ^ 2) :
    let Y₂ := fun t => (hY.memLp t).toLp (Y t)
    let e := linearInnovation Y₂
    ∃ (b : ℕ → ℝ) (μ : ℤ → Lp ℝ 2 P), b 0 = 1 ∧ Summable (fun j => b j ^ 2) ∧
      ∀ t : ℤ,
        Tendsto (fun m : ℕ => (closedLinearPast Y₂ (t - m)).toSubmodule.starProjection (Y₂ t))
          atTop (𝓝 (μ t)) ∧
        HasSum (fun j : ℕ => b j • e (t - j)) (Y₂ t - μ t) := by
  intro Y₂ e
  let σ := ‖e 0‖
  have hσ' : 0 < σ := by
    have h := norm_nonneg (e 0)
    change 0 < ‖e 0‖ ^ 2 at hσ
    by_contra hn
    exact hσ.ne' (by have hz : ‖e 0‖ = 0 := le_antisymm (le_of_not_gt hn) h; rw [hz, zero_pow (by decide)])
  let b := fun j : ℕ => ⟪Y₂ 0, e (-(j : ℤ))⟫ / σ ^ 2
  have hNorm (t : ℤ) : ‖e t‖ = σ := linearInnovation_norm_date hY t
  have hDate (t : ℤ) (j : ℕ) : ⟪Y₂ t, e (t - j)⟫ / σ ^ 2 = b j := by
    have h := inner_observation_innovation_shift hY 0 (-(j : ℤ)) t
    change ⟪Y₂ (0 + t), e (-(j : ℤ) + t)⟫ = ⟪Y₂ 0, e (-(j : ℤ))⟫ at h
    rw [zero_add, neg_add_eq_sub] at h
    exact congrArg (fun v : ℝ => v / σ ^ 2) h
  have hAt (t : ℤ) : b 0 = 1 ∧ Summable (fun j => b j ^ 2) ∧
      ∃ μ : Lp ℝ 2 P,
        Tendsto (fun m : ℕ => (closedLinearPast Y₂ (t - m)).toSubmodule.starProjection (Y₂ t))
          atTop (𝓝 μ) ∧
        HasSum (fun j : ℕ => b j • e (t - j)) (Y₂ t - μ) := by
    have h := linearInnovation_wold_at Y₂ hσ' hNorm t
    dsimp only at h
    have hDate' (j : ℕ) : ⟪Y₂ t, linearInnovation Y₂ (t - j)⟫ / σ ^ 2 = b j := hDate t j
    simpa only [hDate'] using h
  choose μ hμ hSum using fun t => (hAt t).2.2
  exact ⟨b, μ, (hAt 0).1, (hAt 0).2.1, fun t => ⟨hμ t, hSum t⟩⟩

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 14.18. A purely nondeterministic scalar process is an infinite
moving average with square-summable coefficients and a constant mean. -/
theorem theorem_14_18 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hRemote : ∀ t : ℤ,
      Tendsto (fun m : ℕ =>
        (closedLinearPast (fun s => (hY.memLp s).toLp (Y s)) (t - m)).toSubmodule.starProjection
          ((hY.memLp t).toLp (Y t))) atTop
        (𝓝 ((∫ ω, Y 0 ω ∂P) • constantOneL2 P))) :
    let Y₂ := fun t => (hY.memLp t).toLp (Y t)
    let e := linearInnovation Y₂
    let μ := (∫ ω, Y 0 ω ∂P) • constantOneL2 P
    ∃ b : ℕ → ℝ, b 0 = 1 ∧ Summable (fun j => b j ^ 2) ∧
      ∀ t : ℤ, HasSum (fun j : ℕ => b j • e (t - j)) (Y₂ t - μ) := by
  intro Y₂ e μ
  by_cases h₀ : e 0 = 0
  · have he (t : ℤ) : e t = 0 := by
      apply norm_eq_zero.mp
      change ‖linearInnovation Y₂ t‖ = 0
      rw [linearInnovation_norm_date hY t, show linearInnovation Y₂ 0 = 0 from h₀, norm_zero]
    let b := fun j : ℕ => if j = 0 then (1 : ℝ) else 0
    have hb : Summable (fun j => b j ^ 2) := summable_of_ne_finset_zero
      (s := {0}) (fun j hj => by
        have hj' : j ≠ 0 := by simpa only [Finset.mem_singleton] using hj
        simp [b, hj'])
    refine ⟨b, by simp [b], hb, fun t => ?_⟩
    have hSame (m : ℕ) :
        (closedLinearPast Y₂ (t - m)).toSubmodule.starProjection (Y₂ t) = Y₂ t := by
      induction m with
      | zero =>
        simp only [Nat.cast_zero, sub_zero]
        exact Submodule.starProjection_eq_self_iff.mpr (mem_closedLinearPast_obs Y₂ le_rfl)
      | succ m ih =>
        have hStep := closedLinearPast_projection_succ Y₂ (t - (m : ℤ)) (Y₂ t)
        have hStep' : (closedLinearPast Y₂ (t - m)).toSubmodule.starProjection (Y₂ t) =
            (closedLinearPast Y₂ (t - (m + 1 : ℕ))).toSubmodule.starProjection (Y₂ t) := by
          have hZero : linearInnovation Y₂ (t - m) = 0 := he _
          simpa only [hZero, smul_zero, add_zero, Nat.cast_succ, sub_sub] using hStep
        exact hStep'.symm.trans ih
    have hConst : Tendsto (fun _ : ℕ => Y₂ t) atTop (𝓝 μ) := (hRemote t).congr hSame
    have hEq := tendsto_nhds_unique hConst tendsto_const_nhds
    simpa only [he, smul_zero, hEq, sub_self] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : Lp ℝ 2 P)) 0)
  · have hσ : 0 < ‖e 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr h₀) _
    obtain ⟨b, D, hB, hb, hW⟩ := theorem_14_17 hY hσ
    refine ⟨b, hB, hb, fun t => ?_⟩
    have heq : D t = μ := tendsto_nhds_unique (hW t).1 (hRemote t)
    simpa only [heq] using (hW t).2

end Hansen_METRICS.Ch14
