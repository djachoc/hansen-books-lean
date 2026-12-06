import Hansen_METRICS.Ch16.TimeSeriesModels

/-! Measurability of finite-grid path statistics. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Topology ENNReal NNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A path on a finite grid is a continuous function of its finitely many
coordinate vector values. -/
theorem measurable_seriesStepPath {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (n : ℕ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (hX : ∀ t, Measurable (X t)) :
    Measurable (fun ω => seriesStepPath n (fun t => X t ω)) := by
  let L (x : Fin (n+1) → Fin m → ℝ) : UnitPath m := seriesStepPath n (fun t =>
    WithLp.toLp 2 (x ⟨min n t,Nat.lt_succ_of_le (min_le_left _ _)⟩))
  have hL : LipschitzWith 1 L := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro j
    let i := seriesGridIndex n j.1
    have hi : (⟨min n (i : ℕ),Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)) = i :=
      Fin.ext (min_eq_right (Nat.le_of_lt_succ i.isLt))
    change ‖x ⟨min n (i:ℕ),_⟩ j.2-y ⟨min n (i:ℕ),_⟩ j.2‖ ≤ ‖x-y‖
    rw [hi]
    exact (norm_le_pi_norm ((x-y) i) j.2).trans (norm_le_pi_norm (x-y) i)
  let Z (ω : Ω) (i : Fin (n+1)) := (X i.val ω).ofLp
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    (PiLp.continuous_ofLp 2 _).measurable.comp (hX i.val)
  have hEq : (fun ω => seriesStepPath n (fun t => X t ω)) = L ∘ Z := by
    funext ω
    apply lp.ext
    funext t
    let i := seriesGridIndex n t.1
    have hi : min n (i:ℕ) = i := min_eq_right (Nat.le_of_lt_succ i.isLt)
    change (X (i:ℕ) ω).ofLp t.2 = (X (min n (i:ℕ)) ω).ofLp t.2
    rw [hi]
  rw [hEq]
  exact hL.continuous.measurable.comp hZ

/-- ECON Theorem 16.22. A normalized martingale partial-sum path is a measurable sample statistic. -/
theorem measurable_normalizedPartialSumPath {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (e : VectorSeries Ω m) (he : ∀ t, Measurable (e t)) (n : ℕ) :
    Measurable (normalizedPartialSumPath e n) := by
  apply measurable_seriesStepPath
  intro t
  exact (Finset.measurable_fun_sum (Finset.univ : Finset (Fin t))
    fun i _ => he ((i:ℕ)+1)).const_smul ((Real.sqrt (n:ℝ))⁻¹ : ℝ)

end Hansen_METRICS.Ch16
