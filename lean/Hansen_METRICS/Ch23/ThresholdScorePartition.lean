import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassCore

/-!
Fine finite partitions for the threshold score.

Refining a projection partition by a finite metric net preserves its
approximation guarantee and makes its representative cutoffs close.
-/

noncomputable section

open Filter MeasureTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

private theorem threshold_finite_net_projection
    {T : Type*} [PseudoMetricSpace T] (hT : TotallyBounded (univ : Set T))
    {d : ℝ} (hd : 0 < d) :
    ∃ a : FiniteApproximation T, ∀ t, dist t (a.rep (a.cell t)) < d := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := Metric.finite_approx_of_totallyBounded hT d hd
  let : Fintype s := hs.fintype
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  have hnear (t : T) : ∃ u : s, dist t u.1 < d := by
    have ht := hcover (Set.mem_univ t)
    simp only [Set.mem_iUnion, Metric.mem_ball] at ht
    obtain ⟨u, hu, htu⟩ := ht
    exact ⟨⟨u, hu⟩, htu⟩
  let center (t : T) := Classical.choose (hnear t)
  let a : FiniteApproximation T :=
    { k := Fintype.card s
      cell := fun t => e (center t)
      rep := fun i => (e.symm i).1 }
  refine ⟨a, fun t => ?_⟩
  change dist t ((e.symm (e (center t))).1) < d
  simpa only [Equiv.symm_apply_apply] using Classical.choose_spec (hnear t)


/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Refine a finite projection by a nearby finite net while preserving
membership in each original projection cell. -/
theorem threshold_finite_approximation_refine {T : Type*} [PseudoMetricSpace T]
    (hT : TotallyBounded (univ : Set T)) (a : FiniteApproximation T)
    {d : ℝ} (hd : 0 < d) :
    ∃ b : FiniteApproximation T,
      (∀ t, a.cell (b.rep (b.cell t)) = a.cell t) ∧
      (∀ t, dist t (b.rep (b.cell t)) < d) := by
  classical
  obtain ⟨net, hnet⟩ := threshold_finite_net_projection hT (half_pos hd)
  let Index := Fin a.k × Fin net.k
  let coords (t : T) : Index := (a.cell t, net.cell t)
  let e := Fintype.equivFin Index
  let center (u : Index) : T :=
    if h : ∃ t, coords t = u then Classical.choose h else a.rep u.1
  have hCenter (t : T) : coords (center (coords t)) = coords t := by
    have h : ∃ u, coords u = coords t := ⟨t, rfl⟩
    rw [show center (coords t) = Classical.choose h by simp only [center, dite_eq_left h]]
    exact Classical.choose_spec h
  let b : FiniteApproximation T :=
    { k := Fintype.card Index
      cell := e ∘ coords
      rep := center ∘ e.symm }
  have hRep (t : T) : b.rep (b.cell t) = center (coords t) := by
    simp only [b, Function.comp_apply, Equiv.symm_apply_apply]
  refine ⟨b, fun t => ?_, fun t => ?_⟩
  · rw [hRep]
    exact congrArg Prod.fst (hCenter t)
  · rw [hRep]
    have hEq : net.cell (center (coords t)) = net.cell t := congrArg Prod.snd (hCenter t)
    have h1 := hnet t
    have h2 := hnet (center (coords t))
    rw [hEq] at h2
    have h2' : dist (net.rep (net.cell t)) (center (coords t)) < d/2 := by
      rw [dist_comm]
      exact h2
    linarith only [dist_triangle t (net.rep (net.cell t)) (center (coords t)), h1, h2']

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Partition equicontinuity of threshold scores can be witnessed by finite
projections whose representatives are arbitrarily close in cutoff distance. -/
theorem threshold_partitionAEC_fine {T Ξ : Type*} [PseudoMetricSpace T] [MeasurableSpace Ξ]
    (hT : TotallyBounded (univ : Set T)) {μ : ℕ → Measure Ξ}
    {Y : ℕ → Ξ → LinfT T} (hAEC : PartitionAEC μ Y)
    {ε η d : ℝ} (hε : 0 < ε) (hη : 0 < η) (hd : 0 < d) :
    ∃ a : FiniteApproximation T, (∀ t, dist t (a.rep (a.cell t)) < d) ∧
      ∀ᶠ n in atTop, (μ n).outerMeasureStar {ξ | η < ‖Y n ξ - a.project (Y n ξ)‖} <
        ENNReal.ofReal ε := by
  obtain ⟨a, ha⟩ := hAEC ε (η/2) hε (half_pos hη)
  obtain ⟨b, hbCell, hbDist⟩ := threshold_finite_approximation_refine hT a hd
  refine ⟨b, hbDist, ?_⟩
  filter_upwards [ha] with n hn
  have hSub : {ξ | η < ‖Y n ξ - b.project (Y n ξ)‖} ⊆
      {ξ | η / 2 < ‖Y n ξ - a.project (Y n ξ)‖} := by
    intro ξ hξ
    by_contra hNot
    let Z := Y n ξ
    have hSmall : ‖Z - a.project Z‖ ≤ η/2 := le_of_not_gt hNot
    have hNorm : ‖Z - b.project Z‖ ≤ η := by
      apply lp.norm_le_of_forall_le hη.le
      intro t
      let u := b.rep (b.cell t)
      have hSame : a.rep (a.cell u) = a.rep (a.cell t) := congrArg a.rep (hbCell t)
      have hAt (v : T) : |Z v - Z (a.rep (a.cell v))| ≤ η/2 := by
        have h := (lp.norm_apply_le_norm ENNReal.top_ne_zero (Z - a.project Z) v).trans hSmall
        simpa only [lp.coeFn_sub, Pi.sub_apply, FiniteApproximation.project_apply,
          Real.norm_eq_abs] using h
      have hu := hAt u
      rw [hSame] at hu
      simp only [lp.coeFn_sub, Pi.sub_apply, FiniteApproximation.project_apply, Real.norm_eq_abs]
      change |Z t - Z u| ≤ η
      have ht := abs_sub (Z t - Z (a.rep (a.cell t))) (Z u - Z (a.rep (a.cell t)))
      rw [sub_sub_sub_cancel_right] at ht
      linarith [hAt t, hu]
    exact (not_lt_of_ge hNorm) hξ
  refine lt_of_le_of_lt ?_ hn
  rw [Measure.outerMeasureStar, Measure.outerMeasureStar]
  exact outerExpectation_mono (Set.indicator_le_indicator_of_subset hSub fun _ => zero_le)

end Hansen_METRICS.Ch23
