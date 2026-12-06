import Hansen_PSE.Ch18.FCLTCharacterization

noncomputable section

open Set Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess Hansen_PSE.Ch18
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Result (16.2 Functional Central Limit Theorem). The unit time interval. -/
abbrev UnitTime := Icc (0 : ℝ) 1

/-- ECON Result (16.2 Functional Central Limit Theorem). Bounded vector-valued
paths encoded by their time and coordinate, with the maximum coordinate norm. -/
abbrev UnitPath (m : ℕ) := LinfT (UnitTime × Fin m)

/-- ECON Result (16.2 Functional Central Limit Theorem). Finite-dimensional
marginal convergence and stochastic time equicontinuity imply weak convergence
in the uniform path norm for a tight Borel limit law. -/
theorem result_16_2_functional_central_limit_theorem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (S : ℕ → Ω → UnitPath m)
    (ν : Measure (UnitPath m)) [IsProbabilityMeasure ν]
    (hν : IsTightMeasureSet ({ν} : Set (Measure (UnitPath m))))
    (hFDD : FDDConvergesOuter (fun _ => P) S ν)
    (hAEC : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun n => P.outerMeasureStar
        {ω | ∃ s t : UnitTime, dist s t < δ ∧
          ∃ j : Fin m, ε < |S n ω (s,j) - S n ω (t,j)|}) atTop ≤ ENNReal.ofReal η) :
    WeakConvergesOuter (fun _ => P) S ν := by
  classical
  apply (theorem_18_3 (fun _ => P) S ν hν).2
  refine ⟨hFDD, ?_⟩
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := hAEC ε η hε hη
  have : CompactSpace UnitTime := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨T, hTf, hT⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ.totallyBounded : TotallyBounded (univ : Set UnitTime)) (δ/2) (by positivity)
  let M := hTf.toFinset
  let c (j : Fin M.card) : UnitTime := (M.equivFin.symm j).1
  let B (j : Fin M.card) := Metric.ball (c j) (δ/2)
  let A := disjointed B
  let e := Fintype.equivFin (Fin M.card × Fin m)
  let Q (k : Fin (Fintype.card (Fin M.card × Fin m))) : Set (UnitTime × Fin m) :=
    A (e.symm k).1 ×ˢ {(e.symm k).2}
  have hCover : (⋃ j, A j) = univ := by
    rw [show A = disjointed B from rfl, iUnion_disjointed]
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hT (mem_univ t))
    exact mem_iUnion.mpr ⟨M.equivFin ⟨u,hTf.mem_toFinset.mpr hu⟩,
      by simpa only [B,c,Equiv.symm_apply_apply] using htu⟩
  refine ⟨_, Q, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun t => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show t.1 ∈ ⋃ j, A j from hCover ▸ mem_univ t.1)
    refine mem_iUnion.mpr ⟨e (j,t.2), ?_⟩
    change t ∈ A (e.symm (e (j,t.2))).1 ×ˢ {(e.symm (e (j,t.2))).2}
    simp only [Equiv.symm_apply_apply]
    exact ⟨hj, rfl⟩
  · intro p q hpq
    change Disjoint (Q p) (Q q)
    rw [Set.disjoint_left]
    intro t ht ht'
    have ht1 : t.1 ∈ A (e.symm p).1 := ht.1
    have ht2 : t.2 = (e.symm p).2 := ht.2
    have ht1' : t.1 ∈ A (e.symm q).1 := ht'.1
    have ht2' : t.2 = (e.symm q).2 := ht'.2
    have hEq : (e.symm p).1 = (e.symm q).1 := by
      by_contra hneq
      exact (Set.disjoint_left.mp (disjoint_disjointed B hneq)) ht1 ht1'
    exact hpq (e.symm.injective (Prod.ext hEq (ht2.symm.trans ht2')))
  · refine (limsup_le_limsup (Eventually.of_forall (fun n => ?_))).trans hlim
    rw [partitionOscillation_event_eq Q (S n) hε]
    apply outerExpectation_mono
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le)
    rintro ω ⟨j,s,hs,t,ht,hst⟩
    have hs0 : dist s.1 (c (e.symm j).1) < δ/2 :=
      disjointed_subset B _ hs.1
    have ht0 : dist t.1 (c (e.symm j).1) < δ/2 :=
      disjointed_subset B _ ht.1
    have hdist : dist s.1 t.1 < δ := by
      have h := dist_triangle_right s.1 t.1 (c (e.symm j).1)
      linarith only [h,hs0,ht0]
    have hcoord : s.2 = t.2 := (show s.2 = (e.symm j).2 from hs.2).trans
      (show t.2 = (e.symm j).2 from ht.2).symm
    rcases s with ⟨s,a⟩
    rcases t with ⟨t,b⟩
    dsimp at hcoord
    subst b
    exact ⟨s,t,hdist,a,hst⟩

end Hansen_METRICS.Ch16
