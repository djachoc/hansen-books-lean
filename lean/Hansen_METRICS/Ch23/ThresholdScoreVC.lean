import Hansen_METRICS.Ch23.ThresholdLocalMoments
import Mathlib.Topology.Instances.Real.Lemmas
import StatLean.AsymptoticStatistics.EmpiricalProcess.PointwiseDense
import StatLean.AsymptoticStatistics.EmpiricalProcess.VCClass

/-!
Combinatorial complexity of the marked threshold score.

Each strict-subgraph point can change membership only once as the scalar
cutoff increases. That property is independent of the sign of its mark.
-/

noncomputable section

open Filter MeasureTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped Topology

namespace Hansen_METRICS.Ch23

/-- A class in which each observation has a single parameter breakpoint has
VC subgraph index at most two, even when different observations switch in
opposite directions. -/
theorem threshold_single_breakpoint_vc {Ω T : Type*} (r : T → ℝ)
    (key low high : Ω → ℝ) :
    HasVCSubgraphIndexLE
      (range (fun t : T => fun ω => if key ω < r t then high ω else low ω)) 2 := by
  classical
  intro s hs hShatter
  let sub (t : T) (p : Ω × ℝ) : Prop := p.2 < if key p.1 < r t then high p.1 else low p.1
  have hRealize (v : Finset (Ω × ℝ)) (hv : v ⊆ s) :
      ∃ t : T, ∀ p ∈ s, p ∈ v ↔ sub t p := by
    obtain ⟨A, ⟨_, ⟨t, rfl⟩, rfl⟩, hA⟩ := hShatter v hv
    exact ⟨t, hA⟩
  have hVaries (p : Ω × ℝ) (hp : p ∈ s) :
      ¬ (p.2 < low p.1 ↔ p.2 < high p.1) := by
    intro hSame
    have hConst (t : T) : sub t p ↔ p.2 < low p.1 := by
      by_cases h : key p.1 < r t <;> simp [sub, h, hSame]
    obtain ⟨t, ht⟩ := hRealize {p} (Finset.singleton_subset_iff.2 hp)
    obtain ⟨u, hu⟩ := hRealize ∅ (Finset.empty_subset _)
    have hTrue := (hConst t).1 ((ht p hp).1 (Finset.mem_singleton_self _))
    exact Finset.notMem_empty p ((hu p hp).2 ((hConst u).2 hTrue))
  have hOrdered (p q : Ω × ℝ) (hp : p ∈ s) (hq : q ∈ s)
      (hpq : p ≠ q) (hKey : key p.1 ≤ key q.1) : False := by
    let v := s.filter fun x => if x = p then p.2 < low p.1 else q.2 < high q.1
    obtain ⟨t, ht⟩ := hRealize v (Finset.filter_subset _ _)
    have hFirst : (p.2 < low p.1) ↔ sub t p := by simpa [v, hp] using ht p hp
    have hSecond : (q.2 < high q.1) ↔ sub t q := by simpa [v, hq, hpq.symm] using ht q hq
    have hNot : ¬ key p.1 < r t := by
      intro h
      exact hVaries p hp (by simpa [sub, h] using hFirst)
    have hYes : key q.1 < r t := by
      by_contra h
      exact hVaries q hq (by simpa [sub, h] using hSecond.symm)
    exact hNot (hKey.trans_lt hYes)
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
  rcases le_total (key p.1) (key q.1) with hKey | hKey
  · exact hOrdered p q hp hq hpq hKey
  · exact hOrdered q p hq hp hpq.symm hKey

/-- The class of weighted bin scores with fixed lower endpoint has the same
uniform VC bound for every row bandwidth. -/
theorem threshold_weighted_bin_vc {Ω T : Type*} [MeasurableSpace Ω]
    {q z : Ω → ℝ} (hq : Measurable q) (hz : Measurable z)
    (γ h lo : ℝ) (upper : T → ℝ) :
    IsVCSubgraphClass (range (fun t : T => (thresholdLocalBin q γ h lo (upper t)).indicator z)) 2 := by
  let key (ω : Ω) := (q ω-γ)/h
  let high (ω : Ω) := if lo ≤ key ω then z ω else 0
  have hEq (t : T) : (thresholdLocalBin q γ h lo (upper t)).indicator z =
      (fun ω => if key ω < upper t then high ω else 0) := by
    funext ω
    by_cases h₁ : key ω < upper t <;> by_cases h₂ : lo ≤ key ω <;>
      simp [thresholdLocalBin, key, high, indicator, h₁, h₂] at *
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hz.indicator (thresholdLocalBin_measurableSet hq _ _ _ _)
  · rw [show (fun t : T => (thresholdLocalBin q γ h lo (upper t)).indicator z) =
      (fun t : T => fun ω => if key ω < upper t then high ω else 0) from funext hEq]
    exact threshold_single_breakpoint_vc upper key (fun _ => 0) high

/-- Clipped rational cutoffs approximate each bin score pointwise from
below, which preserves the convention that the upper endpoint is excluded. -/
theorem threshold_weighted_bin_pointwiseDense {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q z : Ω → ℝ} (hz : Integrable z P)
    (γ h : ℝ) {lo hi : ℝ} (hRange : lo ≤ hi) :
    EmpProcPointwiseDense
      (range (fun t : Icc lo hi => (thresholdLocalBin q γ h lo t.val).indicator z)) P := by
  let clip (u : ℚ) : Icc lo hi :=
    ⟨max lo (min hi (u : ℝ)), le_max_left _ _, max_le hRange (min_le_left _ _)⟩
  let f (t : Icc lo hi) := (thresholdLocalBin q γ h lo t.val).indicator z
  refine ⟨range (f ∘ clip), ?_, countable_range _, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact mem_range_self (clip u)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu, hConv⟩ := Real.exists_seq_rat_strictMono_tendsto t.val
    refine ⟨fun n => f (clip (u n)), fun n => mem_range_self (u n), fun ω => ?_⟩
    have hclip (n : ℕ) : (clip (u n)).val ≤ t.val :=
      max_le t.property.1 ((min_le_right hi ((u n : ℚ) : ℝ)).trans (hu n).le)
    refine (tendsto_const_nhds (x := f t ω)).congr' ?_
    by_cases hw : ω ∈ thresholdLocalBin q γ h lo t.val
    · have hq : (q ω-γ)/h < t.val := hw.2
      filter_upwards [hConv.eventually (Ioi_mem_nhds hq)] with n hn
      have hs : ω ∈ thresholdLocalBin q γ h lo (clip (u n)).val :=
        ⟨hw.1, (lt_min (hq.trans_le t.property.2) (show (q ω-γ)/h < (u n : ℝ) from hn)).trans_le
          (le_max_right _ _)⟩
      simp only [f, indicator_of_mem hw, indicator_of_mem hs]
    · refine Eventually.of_forall fun n => ?_
      have hs : ω ∉ thresholdLocalBin q γ h lo (clip (u n)).val := fun hn =>
        hw ⟨hn.1, hn.2.trans_le (hclip n)⟩
      simp only [f, indicator_of_notMem hw, indicator_of_notMem hs]
  · refine ⟨fun ω => |z ω|, hz.abs, ?_⟩
    rintro _ ⟨t, rfl⟩ ω
    by_cases h : ω ∈ thresholdLocalBin q γ h lo t.val <;> simp [h]

end Hansen_METRICS.Ch23
