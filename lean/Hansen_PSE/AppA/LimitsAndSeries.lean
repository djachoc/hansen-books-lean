import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
PSE Appendix A, Part 1: Limits, Series, and Factorials (Sections A.1-A.3).
-/

noncomputable section

open Set Function Filter MeasureTheory Finset Nat
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.AppA

/-! ### Section A.1: Limits -/

/-- PSE Theorem A.1.
If a sequence `u` converges to `a`, then both its `liminf` and `limsup` equal `a`
(covers both finite limits in `ℝ` and extended-real limits in `EReal`). -/
theorem theorem_A_1 {α : Type*} [TopologicalSpace α] [CompleteLinearOrder α] [OrderTopology α]
    {u : ℕ → α} {a : α} (h : Tendsto u atTop (𝓝 a)) :
    liminf u atTop = a ∧ limsup u atTop = a :=
  ⟨h.liminf_eq, h.limsup_eq⟩

/-- PSE Theorem A.1.
Specialization of `theorem_A_1` to real-valued sequences (`u : ℕ → ℝ`) with finite limit `a : ℝ`. -/
theorem theorem_A_1_real {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    liminf u atTop = a ∧ limsup u atTop = a :=
  ⟨h.liminf_eq, h.limsup_eq⟩

/-- PSE Theorem A.2.
Cauchy Criterion: if for every `ε > 0` there exists an index `m` such that `|u j - u m| ≤ ε` for
all `j > m`, then the real sequence `u` converges to a finite limit `a`. -/
theorem theorem_A_2 {u : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ m : ℕ, ∀ j > m, |u j - u m| ≤ ε) :
    ∃ a : ℝ, Tendsto u atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨m, hm⟩ := h (ε / 2) (half_pos hε)
  refine ⟨m, fun n hn => ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp [hε]
  · rw [Real.dist_eq]
    exact (hm n hlt).trans_lt (half_lt_self hε)

/-- PSE Theorem A.2.
Extended-real inf-sup formulation of the Cauchy Criterion matching the displayed inequality
`⨅ m, ⨆ j > m, |u j - u m| ≤ ε` for all `ε > 0`. -/
theorem theorem_A_2_inf_sup {u : ℕ → ℝ}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → (⨅ m : ℕ, ⨆ j > m, ENNReal.ofReal |u j - u m|) ≤ ε) :
    ∃ a : ℝ, Tendsto u atTop (𝓝 a) := by
  apply theorem_A_2
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε)
  have hinf : (⨅ m : ℕ, ⨆ j > m, ENNReal.ofReal |u j - u m|) < ENNReal.ofReal ε :=
    (h _ hε2).trans_lt hlt
  rw [iInf_lt_iff] at hinf
  obtain ⟨m, hm⟩ := hinf
  refine ⟨m, fun j hj => ?_⟩
  have hle : ENNReal.ofReal |u j - u m| ≤ ENNReal.ofReal ε := by
    refine le_trans ?_ hm.le
    exact le_iSup₂ (f := fun j (_ : j > m) => ENNReal.ofReal |u j - u m|) j hj
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle

/-! ### Section A.2: Series -/

/-- PSE Theorem A.3.
Part 1 (Comparison Test): if `0 ≤ a i ≤ b i` for all `i` and `∑ b i` converges, then `∑ a i`
converges (absolutely). -/
theorem theorem_A_3_part1 {a b : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hb : Summable b) :
    Summable a :=
  Summable.of_nonneg_of_le ha0 hab hb

/-- PSE Theorem A.3.
Part 2 (Ratio Test): if `a n ≠ 0` eventually and `‖a (n + 1)‖ / ‖a n‖ → l < 1`, then `∑ a n`
is absolutely convergent (`Summable (fun n => |a n|)` and `Summable a`). -/
theorem theorem_A_3_part2 {a : ℕ → ℝ} {l : ℝ} (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hratio : Tendsto (fun n => ‖a (n + 1)‖ / ‖a n‖) atTop (𝓝 l)) (hl : l < 1) :
    Summable (fun n => |a n|) ∧ Summable a := by
  have h_abs : Summable (fun n => |a n|) := by
    apply summable_of_ratio_test_tendsto_lt_one hl
    · exact ha.mono fun n hn => abs_ne_zero.mpr hn
    · simpa only [Real.norm_eq_abs, abs_abs] using hratio
  exact ⟨h_abs, h_abs.of_abs⟩

/-- PSE Theorem A.3.
Part 3 (Integral Test): if `f` is positive and antitone on `[1, ∞)`, integrable on `(1, ∞)`, and
`a i = f i` for `i ≥ 1`, then `∑ a i` converges. -/
theorem theorem_A_3_part3 {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf_anti : AntitoneOn f (Ici 1)) (hf_pos : ∀ x ∈ Ici (1 : ℝ), 0 < f x)
    (hf_int : IntegrableOn f (Ioi 1)) (ha : ∀ i : ℕ, 1 ≤ i → a i = f i) :
    Summable a := by
  suffices hshift : Summable (fun k : ℕ => a (k + 2)) from (summable_nat_add_iff 2).mp hshift
  refine summable_of_sum_range_le (c := ∫ x in Ioi (1 : ℝ), f x) (fun k => ?_) (fun n => ?_)
  · rw [ha (k + 2) (by omega)]
    have hk1 : (1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    exact (hf_pos (k + 2 : ℕ) (Set.mem_Ici.mpr hk1)).le
  · have h_eq : ∑ k ∈ range n, a (k + 2) = ∑ k ∈ range n, f (1 + ↑(k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha (k + 2) (by omega)]
      congr 1
      push_cast
      ring
    rw [h_eq]
    have h_anti_sub : AntitoneOn f (Icc (1 : ℝ) (1 + n)) :=
      hf_anti.mono Icc_subset_Ici_self
    have h_le_int : ∑ k ∈ range n, f (1 + ↑(k + 1)) ≤ ∫ x in (1 : ℝ)..(1 + n), f x :=
      h_anti_sub.sum_le_integral
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h_int_eq : ∫ x in (1 : ℝ)..(1 + n), f x = ∫ x in Ioc (1 : ℝ) (1 + n), f x :=
      intervalIntegral.integral_of_le h1n
    rw [h_int_eq] at h_le_int
    refine h_le_int.trans (setIntegral_mono_set hf_int ?_ ?_)
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        (hf_pos x (Set.mem_Ici.mpr (le_of_lt hx))).le
    · exact Eventually.of_forall fun x hx => hx.1

/-- PSE Theorem A.3.
Part 3 (Integral Test) under the weaker hypothesis `0 ≤ f` on `[1, ∞)`
(the book's `0 < f` is not needed). -/
theorem theorem_A_3_part3_nonneg {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf_anti : AntitoneOn f (Ici 1)) (hf_nonneg : ∀ x ∈ Ici (1 : ℝ), 0 ≤ f x)
    (hf_int : IntegrableOn f (Ioi 1)) (ha : ∀ i : ℕ, 1 ≤ i → a i = f i) :
    Summable a := by
  suffices hshift : Summable (fun k : ℕ => a (k + 2)) from (summable_nat_add_iff 2).mp hshift
  refine summable_of_sum_range_le (c := ∫ x in Ioi (1 : ℝ), f x) (fun k => ?_) (fun n => ?_)
  · rw [ha (k + 2) (by omega)]
    have hk1 : (1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    exact hf_nonneg (k + 2 : ℕ) (Set.mem_Ici.mpr hk1)
  · have h_eq : ∑ k ∈ range n, a (k + 2) = ∑ k ∈ range n, f (1 + ↑(k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha (k + 2) (by omega)]
      congr 1
      push_cast
      ring
    rw [h_eq]
    have h_anti_sub : AntitoneOn f (Icc (1 : ℝ) (1 + n)) :=
      hf_anti.mono Icc_subset_Ici_self
    have h_le_int : ∑ k ∈ range n, f (1 + ↑(k + 1)) ≤ ∫ x in (1 : ℝ)..(1 + n), f x :=
      h_anti_sub.sum_le_integral
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h_int_eq : ∫ x in (1 : ℝ)..(1 + n), f x = ∫ x in Ioc (1 : ℝ) (1 + n), f x :=
      intervalIntegral.integral_of_le h1n
    rw [h_int_eq] at h_le_int
    refine h_le_int.trans (setIntegral_mono_set hf_int ?_ ?_)
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        hf_nonneg x (Set.mem_Ici.mpr (le_of_lt hx))
    · exact Eventually.of_forall fun x hx => hx.1

/-- PSE Theorem A.3.
Combined Tests for Convergence (Comparison Test, Ratio Test, and Integral Test). -/
theorem theorem_A_3 :
    (∀ {a b : ℕ → ℝ}, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → Summable b → Summable a) ∧
    (∀ {a : ℕ → ℝ} {l : ℝ}, (∀ᶠ n in atTop, a n ≠ 0) →
      Tendsto (fun n => ‖a (n + 1)‖ / ‖a n‖) atTop (𝓝 l) → l < 1 →
      Summable (fun n => |a n|) ∧ Summable a) ∧
    (∀ {f : ℝ → ℝ} {a : ℕ → ℝ}, AntitoneOn f (Ici 1) → (∀ x ∈ Ici (1 : ℝ), 0 < f x) →
      IntegrableOn f (Ioi 1) → (∀ i : ℕ, 1 ≤ i → a i = f i) → Summable a) :=
  ⟨fun ha0 hab hb => theorem_A_3_part1 ha0 hab hb,
   fun ha hr hl => theorem_A_3_part2 ha hr hl,
   fun hfa hfp hfi ha => theorem_A_3_part3 hfa hfp hfi ha⟩

private lemma sum_range_succ_shift {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range n, g (i + 1) = ∑ i ∈ Finset.Icc 1 n, g i := by
  refine Finset.sum_bij (fun i _ => i + 1) (fun i hi => ?_) (fun i₁ _ i₂ _ h => by omega)
    (fun j hj => ?_) (fun _ _ => rfl)
  · simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma prod_range_succ_shift {M : Type*} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∏ i ∈ Finset.range n, g (i + 1) = ∏ i ∈ Finset.Icc 1 n, g i := by
  refine Finset.prod_bij (fun i _ => i + 1) (fun i hi => ?_) (fun i₁ _ i₂ _ h => by omega)
    (fun j hj => ?_) (fun _ _ => rfl)
  · simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- PSE Theorem A.4.
Theorem of Cesàro Means: if `a i → l` as `i → ∞`, then `n⁻¹ * ∑ i ∈ range n, a i → l` as
`n → ∞`. -/
theorem theorem_A_4 {a : ℕ → ℝ} {l : ℝ} (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, a i) atTop (𝓝 l) :=
  h.cesaro

/-- PSE Theorem A.4.
1-based indexing variant of Cesàro Means (`n⁻¹ * ∑ i ∈ Icc 1 n, a i → l`). -/
theorem theorem_A_4_Icc {a : ℕ → ℝ} {l : ℝ} (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, a i) atTop (𝓝 l) := by
  have h1 : Tendsto (fun i => a (i + 1)) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr h
  refine h1.cesaro.congr fun n => ?_
  rw [sum_range_succ_shift]

/-- PSE Theorem A.5.
Toeplitz Lemma (eventual row-normalization version): if `w n i → 0` as `n → ∞` for each `i`,
`∑ i ∈ range n, w n i = 1` eventually in `n`, `∑ i ∈ range n, |w n i| ≤ C` uniformly in `n`,
and `a n → α`, then `∑ i ∈ range n, w n i * a i → α` as `n → ∞`. -/
theorem theorem_A_5_eventually {w : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {α : ℝ}
    (hw_zero : ∀ i : ℕ, Tendsto (fun n => w n i) atTop (𝓝 0))
    (hw_sum : ∀ᶠ n in atTop, ∑ i ∈ range n, w n i = 1)
    (hw_bdd : ∃ C : ℝ, ∀ n : ℕ, ∑ i ∈ range n, |w n i| ≤ C)
    (ha : Tendsto a atTop (𝓝 α)) :
    Tendsto (fun n => ∑ i ∈ range n, w n i * a i) atTop (𝓝 α) := by
  obtain ⟨C, hC⟩ := hw_bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCM : C ≤ M := le_max_left C 1
  have hε_tail : 0 < ε / (2 * M) := div_pos hε (mul_pos two_pos hM_pos)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ha) (ε / (2 * M)) hε_tail
  have h_pref : Tendsto (fun n => ∑ i ∈ range N₀, |w n i| * |a i - α|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range N₀) fun i _ =>
      ((hw_zero i).abs.mul_const |a i - α|)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp h_pref) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hw_sum
  refine ⟨max (max N₀ N₁) N₂, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ N₁) (le_trans (le_max_left _ N₂) hn)
  have hn1 : N₁ ≤ n := le_trans (le_max_right N₀ N₁) (le_trans (le_max_left _ N₂) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ N₂) hn
  rw [Real.dist_eq]
  have h_rewrite : (∑ i ∈ range n, w n i * a i) - α = ∑ i ∈ range n, w n i * (a i - α) := by
    calc (∑ i ∈ range n, w n i * a i) - α
      _ = (∑ i ∈ range n, w n i * a i) - (∑ i ∈ range n, w n i) * α := by rw [hN₂ n hn2, one_mul]
      _ = (∑ i ∈ range n, w n i * a i) - ∑ i ∈ range n, w n i * α := by rw [Finset.sum_mul]
      _ = ∑ i ∈ range n, (w n i * a i - w n i * α) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i ∈ range n, w n i * (a i - α) := by
        refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [h_rewrite]
  calc |∑ i ∈ range n, w n i * (a i - α)|
    _ ≤ ∑ i ∈ range n, |w n i * (a i - α)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range n, |w n i| * |a i - α| := by simp_rw [abs_mul]
    _ = (∑ i ∈ range N₀, |w n i| * |a i - α|) +
        (∑ i ∈ Finset.Ico N₀ n, |w n i| * |a i - α|) :=
      (Finset.sum_range_add_sum_Ico _ hn0).symm
    _ < ε / 2 + ε / 2 := by
      have h1 : ∑ i ∈ range N₀, |w n i| * |a i - α| < ε / 2 := by
        have h1' := hN₁ n hn1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)] at h1'
        exact h1'
      have h2 : ∑ i ∈ Finset.Ico N₀ n, |w n i| * |a i - α| ≤ ε / 2 := by
        calc ∑ i ∈ Finset.Ico N₀ n, |w n i| * |a i - α|
          _ ≤ ∑ i ∈ Finset.Ico N₀ n, |w n i| * (ε / (2 * M)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi0 : N₀ ≤ i := (Finset.mem_Ico.mp hi).1
            exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.dist_eq] using hN₀ i hi0))
              (abs_nonneg _)
          _ = (∑ i ∈ Finset.Ico N₀ n, |w n i|) * (ε / (2 * M)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ i ∈ range n, |w n i|) * (ε / (2 * M)) := by
            refine mul_le_mul_of_nonneg_right ?_ hε_tail.le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => abs_nonneg _)
            intro i hi
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
          _ ≤ C * (ε / (2 * M)) := mul_le_mul_of_nonneg_right (hC n) hε_tail.le
          _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hCM hε_tail.le
          _ = ε / 2 := by field_simp [hM_pos.ne']
      linarith
    _ = ε := add_halves ε

/-- PSE Theorem A.5.
Toeplitz Lemma (corrected with uniform absolute row-sum bound `C` and `1 ≤ n` guard on
0-based `range n` row normalization so `n = 0` is non-vacuous): if `w n i → 0` as `n → ∞`
for each `i`, `∑ i ∈ range n, w n i = 1` for all `n ≥ 1`, `∑ i ∈ range n, |w n i| ≤ C`
for all `n`, and `a n → α`, then `∑ i ∈ range n, w n i * a i → α` as `n → ∞`. -/
theorem theorem_A_5 {w : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {α : ℝ}
    (hw_zero : ∀ i : ℕ, Tendsto (fun n => w n i) atTop (𝓝 0))
    (hw_sum : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ range n, w n i = 1)
    (hw_bdd : ∃ C : ℝ, ∀ n : ℕ, ∑ i ∈ range n, |w n i| ≤ C)
    (ha : Tendsto a atTop (𝓝 α)) :
    Tendsto (fun n => ∑ i ∈ range n, w n i * a i) atTop (𝓝 α) := by
  refine theorem_A_5_eventually hw_zero ?_ hw_bdd ha
  filter_upwards [Ici_mem_atTop 1] with n hn using hw_sum n hn

-- Non-vacuity check: uniform Cesàro weights `w n i = n⁻¹` satisfy all hypotheses of `theorem_A_5`.
example {a : ℕ → ℝ} {α : ℝ} (ha : Tendsto a atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, (n : ℝ)⁻¹ * a i) atTop (𝓝 α) := by
  refine theorem_A_5 (fun _ => tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    (fun n hn => ?_) ⟨1, fun n => ?_⟩ ha
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn0]
  · by_cases hn : n = 0
    · simp [hn]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)
      simp [abs_of_nonneg hinv, hn0]

/-- PSE Theorem A.6.
Kronecker's Lemma: if `∑ i ∈ range n, a i / (i + 1)` converges to a finite limit `s`, then
`n⁻¹ * ∑ i ∈ range n, a i → 0` as `n → ∞`. -/
theorem theorem_A_6 {a : ℕ → ℝ} {s : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ range n, a i / (i + 1 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, a i) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n => ∑ i ∈ range n, a i / (i + 1 : ℝ)
  have hS : Tendsto S atTop (𝓝 s) := h
  have ha_eq : ∀ i : ℕ, a i = (i + 1 : ℝ) * (S (i + 1) - S i) := by
    intro i
    have hi : (i + 1 : ℝ) ≠ 0 := by positivity
    have hdiff : S (i + 1) - S i = a i / (i + 1 : ℝ) := by
      simp [S, Finset.sum_range_succ]
    rw [hdiff]
    field_simp [hi]
  have h_abel : ∀ n : ℕ, ∑ i ∈ range n, a i = (n : ℝ) * S n - ∑ i ∈ range n, S i := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ha_eq n, Finset.sum_range_succ]
      push_cast
      ring
  have h_lim : Tendsto (fun n : ℕ => S n - (n : ℝ)⁻¹ * ∑ i ∈ range n, S i) atTop (𝓝 (s - s)) :=
    hS.sub hS.cesaro
  rw [sub_self] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [h_abel n]
  field_simp [hn0]

/-! ### Section A.3: Factorials -/

/-- PSE Result (A.3 factorial recurrence).
For every nonzero natural number `n`, `n! = n * (n - 1)!`. -/
theorem result_A_3_factorial_recurrence {n : ℕ} (hn : n ≠ 0) :
    n ! = n * (n - 1)! :=
  (Nat.mul_factorial_pred hn).symm

/-- PSE Result (A.3 double factorial identities).
Book Definition A.9 of the double factorial:
`n!! = ∏ i ∈ range ⌈n / 2⌉, (n - 2 * i)`, with `0!! = 1` (since `⌈0 / 2⌉ = 0`). -/
def bookDoubleFactorial (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range ((n + 1) / 2), (n - 2 * i)

/-- PSE Result (A.3 double factorial identities).
Equivalence between Definition A.9's product formula `bookDoubleFactorial` and Mathlib's
recursive `Nat.doubleFactorial` (`n‼`). -/
theorem bookDoubleFactorial_eq_doubleFactorial : ∀ n : ℕ, bookDoubleFactorial n = n‼
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold bookDoubleFactorial
    have hlen : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    rw [hlen, Finset.prod_range_succ', Nat.doubleFactorial_add_two]
    have hsub : ∀ i, n + 2 - 2 * (i + 1) = n - 2 * i := fun i => by omega
    simp_rw [hsub, mul_zero, Nat.sub_zero]
    rw [mul_comm, ← bookDoubleFactorial_eq_doubleFactorial n]
    rfl

/-- PSE Result (A.3 double factorial identities).
Part 1: for even `n`, `n!! = ∏ i ∈ Icc 1 (n / 2), (2 * i)`. -/
theorem result_A_3_double_factorial_identities_even {n : ℕ} (hn : Even n) :
    bookDoubleFactorial n = ∏ i ∈ Finset.Icc 1 (n / 2), (2 * i) := by
  rcases even_iff_two_dvd.mp hn with ⟨m, rfl⟩
  rw [bookDoubleFactorial_eq_doubleFactorial, Nat.mul_div_cancel_left m two_pos,
    Nat.doubleFactorial_eq_prod_even]
  exact prod_range_succ_shift (fun i => 2 * i) m

/-- PSE Result (A.3 double factorial identities).
Part 2: for odd `n`, `n!! = ∏ i ∈ Icc 1 ((n + 1) / 2), (2 * i - 1)`. -/
theorem result_A_3_double_factorial_identities_odd {n : ℕ} (hn : Odd n) :
    bookDoubleFactorial n = ∏ i ∈ Finset.Icc 1 ((n + 1) / 2), (2 * i - 1) := by
  rcases hn with ⟨m, rfl⟩
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [bookDoubleFactorial_eq_doubleFactorial, hdiv,
    ← prod_range_succ_shift (fun i => 2 * i - 1) (m + 1),
    Finset.prod_range_succ', Nat.doubleFactorial_eq_prod_odd]
  simp only [zero_add, mul_one, Nat.reduceSub]
  refine Finset.prod_congr rfl fun i _ => ?_
  omega

/-- PSE Result (A.3 double factorial identities).
Part 3: recurrence `n!! = n * (n - 2)!!` for `n ≥ 2`. -/
theorem result_A_3_double_factorial_identities_recurrence {n : ℕ} (hn : 2 ≤ n) :
    bookDoubleFactorial n = n * bookDoubleFactorial (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [bookDoubleFactorial_eq_doubleFactorial, Nat.add_sub_cancel,
    Nat.doubleFactorial_add_two]

/-- PSE Result (A.3 double factorial identities).
Part 4: even factorial representation `(2 * m)!! = 2 ^ m * m!`. -/
theorem result_A_3_double_factorial_identities_two_mul (m : ℕ) :
    bookDoubleFactorial (2 * m) = 2 ^ m * m ! := by
  rw [bookDoubleFactorial_eq_doubleFactorial, Nat.doubleFactorial_two_mul]

/-- PSE Result (A.3 double factorial identities).
Part 5: odd factorial representation `(2 * m - 1)!! * (2 ^ m * m!) = (2 * m)!` and
`(2 * m - 1)!! = (2 * m)! / (2 ^ m * m!)` for `m ≥ 1`. -/
theorem result_A_3_double_factorial_identities_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    bookDoubleFactorial (2 * m - 1) * (2 ^ m * m !) = (2 * m)! ∧
      bookDoubleFactorial (2 * m - 1) = (2 * m)! / (2 ^ m * m !) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [bookDoubleFactorial_eq_doubleFactorial, h1]
  have hmul : (2 * k + 1)‼ * (2 ^ (k + 1) * (k + 1)!) = (2 * (k + 1))! := by
    rw [← Nat.doubleFactorial_two_mul (k + 1), mul_comm, h2, ← Nat.factorial_eq_mul_doubleFactorial]
  refine ⟨hmul, ?_⟩
  rw [← hmul, Nat.mul_div_cancel _ (by positivity)]

/-- PSE Result (A.3 double factorial identities).
Combined product, recurrence, and factorial identities for double factorials. -/
theorem result_A_3_double_factorial_identities :
    (∀ {n : ℕ}, Even n → bookDoubleFactorial n = ∏ i ∈ Finset.Icc 1 (n / 2), (2 * i)) ∧
    (∀ {n : ℕ}, Odd n → bookDoubleFactorial n = ∏ i ∈ Finset.Icc 1 ((n + 1) / 2), (2 * i - 1)) ∧
    (∀ {n : ℕ}, 2 ≤ n → bookDoubleFactorial n = n * bookDoubleFactorial (n - 2)) ∧
    (∀ m : ℕ, bookDoubleFactorial (2 * m) = 2 ^ m * m !) ∧
    (∀ {m : ℕ}, 1 ≤ m → bookDoubleFactorial (2 * m - 1) * (2 ^ m * m !) = (2 * m)! ∧
      bookDoubleFactorial (2 * m - 1) = (2 * m)! / (2 ^ m * m !)) :=
  ⟨fun hn => result_A_3_double_factorial_identities_even hn,
   fun hn => result_A_3_double_factorial_identities_odd hn,
   fun hn => result_A_3_double_factorial_identities_recurrence hn,
   result_A_3_double_factorial_identities_two_mul,
   fun hm => result_A_3_double_factorial_identities_two_mul_sub_one hm⟩

end Hansen_PSE.AppA
