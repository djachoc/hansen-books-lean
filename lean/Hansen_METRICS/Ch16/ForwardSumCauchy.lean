import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A complete-metric probability limit for an approximating sequence of forward sums. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 2200000 in
/-- Cauchy convergence in measure on a finite measure space yields a limit in measure. -/
theorem exists_limit_of_cauchy_in_measure {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [Nonempty E] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → Ω → E} (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hC : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      P {ω | ε ≤ dist (f n ω) (f m ω)} ≤ ENNReal.ofReal η) :
    ∃ g : Ω → E, AEStronglyMeasurable g P ∧ TendstoInMeasure P f atTop g := by
  classical
  let ε (n : ℕ) := ((1 : ℝ)/2)^n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose N hN using fun n : ℕ => hC (ε n) (ε n) (hε n) (hε n)
  let k (n : ℕ) := n + ∑ i ∈ Finset.range (n+1), N i
  have hk (n : ℕ) : n ≤ k n := Nat.le_add_right _ _
  have hNk (n m : ℕ) (hnm : n ≤ m) : N n ≤ k m := by
    have hsum : N n ≤ ∑ i ∈ Finset.range (m+1), N i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (Finset.mem_range.2 (Nat.lt_succ_of_le hnm))
    exact hsum.trans (Nat.le_add_left _ _)
  let A (n : ℕ) := {ω | ε n ≤ dist (f (k n) ω) (f (k (n+1)) ω)}
  have hA (n : ℕ) : P (A n) ≤ ENNReal.ofReal (ε n) :=
    hN n (k n) (k (n+1)) (hNk n n le_rfl) (hNk n (n+1) (Nat.le_succ _))
  have hsum : (∑' n, P (A n)) ≠ ∞ :=
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum hA) summable_geometric_two.tsum_ofReal_lt_top).ne
  have hAlmost : ∀ᵐ ω ∂P, CauchySeq (fun n => f (k n) ω) := by
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨m, hm⟩ := eventually_atTop.1 hω
    apply (cauchySeq_shift m).1
    apply cauchySeq_of_dist_le_of_summable ε _ summable_geometric_two
    intro n
    have h : dist (f (k (n+m)) ω) (f (k ((n+m)+1)) ω) < ε (n+m) :=
      not_le.mp (hm (n+m) (Nat.le_add_left _ _))
    have hle : ε (n+m) ≤ ε n := by
      dsimp [ε]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    rw [show n.succ + m = n+m+1 by omega]
    exact h.le.trans hle
  let g (ω : Ω) := limUnder atTop (fun n => f (k n) ω)
  have hAE : ∀ᵐ ω ∂P, Tendsto (fun n => f (k n) ω) atTop (𝓝 (g ω)) :=
    hAlmost.mono fun _ h => h.tendsto_limUnder
  have hSub : TendstoInMeasure P (fun n => f (k n)) atTop g :=
    tendstoInMeasure_of_tendsto_ae (fun n => hf (k n)) hAE
  refine ⟨g, aestronglyMeasurable_of_tendsto_ae atTop (fun n => hf (k n)) hAE, ?_⟩
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  apply ENNReal.tendsto_nhds_zero.2
  intro η hη
  by_cases htop : η = ∞
  · exact Eventually.of_forall fun _ => htop.symm ▸ le_top
  let γ := η.toReal / 3
  have hγ : 0 < γ := div_pos (ENNReal.toReal_pos hη.ne' htop) (by norm_num)
  have hδ₂ : 0 < δ/2 := by positivity
  obtain ⟨M,hM⟩ := hC (δ/2) γ hδ₂ hγ
  have hBig : ∀ᶠ n in atTop, M ≤ k n :=
    (eventually_ge_atTop M).mono fun n h => h.trans (hk n)
  have hSmall := ((tendstoInMeasure_iff_dist.1 hSub (δ/2) hδ₂).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hγ)))
  obtain ⟨i, hi, hi'⟩ := (hBig.and hSmall).exists
  filter_upwards [eventually_ge_atTop M] with n hn
  apply le_of_lt
  have hCover : {ω | δ ≤ dist (f n ω) (g ω)} ⊆
      {ω | δ/2 ≤ dist (f n ω) (f (k i) ω)} ∪ {ω | δ/2 ≤ dist (f (k i) ω) (g ω)} := by
    intro ω hω
    by_contra hnot
    have h₁ : dist (f n ω) (f (k i) ω) < δ/2 := not_le.mp fun h => hnot (Or.inl h)
    have h₂ : dist (f (k i) ω) (g ω) < δ/2 := not_le.mp fun h => hnot (Or.inr h)
    have h := dist_triangle (f n ω) (f (k i) ω) (g ω)
    change δ ≤ dist (f n ω) (g ω) at hω
    linarith only [h₁,h₂,h,hω]
  calc
    _ ≤ P ({ω | δ/2 ≤ dist (f n ω) (f (k i) ω)} ∪ {ω | δ/2 ≤ dist (f (k i) ω) (g ω)}) :=
      measure_mono hCover
    _ ≤ P {ω | δ/2 ≤ dist (f n ω) (f (k i) ω)} + P {ω | δ/2 ≤ dist (f (k i) ω) (g ω)} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal γ + ENNReal.ofReal γ := add_le_add (hM n (k i) hn hi) hi'.le
    _ < η := by
      rw [← ENNReal.ofReal_add hγ.le hγ.le, ← ENNReal.ofReal_toReal htop]
      apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hη.ne' htop)).2
      dsimp [γ]
      linarith only [ENNReal.toReal_pos hη.ne' htop]

end Hansen_METRICS.Ch16
