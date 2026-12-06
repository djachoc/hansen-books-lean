import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
PSE Chapter 6, Part 3: Order Statistics (Section 6.16).

Defines `orderStatFin` (`0`-based) and `orderStat` (`1`-based `X_{(j)}`, `1 ≤ j ≤ n`) using
`Tuple.sort`, proves measurability and the empirical-count switching identity, and proves
`Result (6.16 distribution of the sample maximum)`, `Result (6.16 second-largest order statistic)`,
and `Theorem 6.10` (both the universal binomial-tail CDF formula and the exact Lebesgue density
formula for absolutely continuous marginal distributions).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology Nat Finset

namespace Hansen_PSE.Ch06

/-! ### Order Statistic Definitions and Measurability -/

/-- PSE Theorem 6.10.
Zero-based `j₀`-th ascending order statistic (`j₀ : Fin n`) of a real sample `X : Fin n → Ω → ℝ`,
built via `Tuple.sort`. -/
def orderStatFin {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (j₀ : Fin n) (ω : Ω) : ℝ :=
  X (Tuple.sort (fun i => X i ω) j₀) ω

/-- PSE Theorem 6.10.
One-based `j`-th ascending order statistic `X_{(j)}` (`1 ≤ j ≤ n`) of a real sample
`X : Fin n → Ω → ℝ` (Definition 6.12). Defaults to `0` outside `1 ≤ j ≤ n`. -/
def orderStat {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ n then orderStatFin X ⟨j - 1, by omega⟩ ω else 0

private lemma card_filter_sort_le {n : ℕ} (y : Fin n → ℝ) (x : ℝ) :
    #{k : Fin n | y (Tuple.sort y k) ≤ x} = #{i : Fin n | y i ≤ x} := by
  classical
  refine Finset.card_bij (fun k _ => Tuple.sort y k) ?_ ?_ ?_
  · intro k hk
    simpa using hk
  · intro k₁ _ k₂ _ h
    exact (Tuple.sort y).injective h
  · intro i hi
    refine ⟨(Tuple.sort y).symm i, ?_, (Tuple.sort y).apply_symm_apply i⟩
    simpa using hi

/-- PSE Theorem 6.10.
Empirical-count switching equivalence for `0`-based order statistics:
`orderStatFin X j₀ ω ≤ x ↔ (j₀ : ℕ) < #{i : Fin n | X i ω ≤ x}`. -/
theorem orderStatFin_le_iff_lt_card {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (j₀ : Fin n) (ω : Ω) (x : ℝ) :
    orderStatFin X j₀ ω ≤ x ↔ (j₀ : ℕ) < #{i : Fin n | X i ω ≤ x} := by
  classical
  let y : Fin n → ℝ := fun i => X i ω
  have hmono : Monotone (y ∘ Tuple.sort y) := Tuple.monotone_sort y
  have hiff := Tuple.lt_card_le_iff_apply_le_of_monotone (j := j₀) (a := x) hmono
  change (y ∘ Tuple.sort y) j₀ ≤ x ↔ (j₀ : ℕ) < #{i : Fin n | y i ≤ x}
  rw [← hiff]
  change (j₀ : ℕ) < #{k : Fin n | y (Tuple.sort y k) ≤ x} ↔ _
  rw [card_filter_sort_le]

/-- PSE Theorem 6.10.
Empirical-count switching equivalence for `1`-based order statistics (`1 ≤ j ≤ n`):
`orderStat X j ω ≤ x ↔ j ≤ #{i : Fin n | X i ω ≤ x}`. -/
theorem orderStat_le_iff_card_ge {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (ω : Ω) (x : ℝ) :
    orderStat X j ω ≤ x ↔ j ≤ #{i : Fin n | X i ω ≤ x} := by
  classical
  have hj : 1 ≤ j ∧ j ≤ n := ⟨hj1, hjn⟩
  rw [orderStat, dite_eq_left hj, orderStatFin_le_iff_lt_card]
  dsimp only
  omega

/-- PSE Theorem 6.10.
Measurability of `orderStatFin X j₀` when each `X i` is measurable. -/
@[fun_prop]
theorem measurable_orderStatFin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (j₀ : Fin n) :
    Measurable (orderStatFin X j₀) := by
  classical
  refine measurable_of_Iic fun x => ?_
  have heq :
      orderStatFin X j₀ ⁻¹' Iic x =
        ⋃ (s : Finset (Fin n)) (_ : (j₀ : ℕ) < #s), ⋂ i ∈ s, X i ⁻¹' Iic x := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, orderStatFin_le_iff_lt_card, Set.mem_iUnion]
    constructor
    · intro hlt
      refine ⟨Finset.univ.filter (fun i : Fin n => X i ω ≤ x), hlt, ?_⟩
      simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i hi => hi
    · rintro ⟨s, hs_card, hs_le⟩
      simp only [Set.mem_iInter] at hs_le
      have hsub : s ⊆ Finset.univ.filter (fun i : Fin n => X i ω ≤ x) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs_le i hi⟩
      exact lt_of_lt_of_le hs_card (Finset.card_le_card hsub)
  rw [heq]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    MeasurableSet.biInter s.countable_toSet fun i _ => hm i measurableSet_Iic

/-- PSE Theorem 6.10.
Measurability of `orderStat X j` when each `X i` is measurable. -/
@[fun_prop]
theorem measurable_orderStat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (j : ℕ) :
    Measurable (orderStat X j) := by
  unfold orderStat
  split_ifs with h
  · exact measurable_orderStatFin hm ⟨j - 1, by omega⟩
  · exact measurable_const

/-! ### Section 6.16: Sample Maximum, Second-Largest Order Statistic, and Theorem 6.10 -/

/-- PSE Result (6.16 distribution of the sample maximum).
For an i.i.d. sample `X : Fin n → Ω → ℝ` with common marginal distribution function
`F = cdf (P.map (X i))`, `P.real {ω | ∀ k, X k ω ≤ x} = F x ^ n`. -/
theorem result_6_16_distribution_sample_maximum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ k : Fin n, Measurable (X k))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (x : ℝ) :
    P.real {ω | ∀ k : Fin n, X k ω ≤ x} = cdf (P.map (X i)) x ^ n := by
  have : IsProbabilityMeasure (P.map (X i)) :=
    ⟨by rw [Measure.map_apply (hm i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hev : {ω | ∀ k : Fin n, X k ω ≤ x} = ⋂ k : Fin n, X k ⁻¹' Iic x := by
    ext ω; simp
  have hmeas_comap : ∀ k : Fin n,
      MeasurableSet[MeasurableSpace.comap (X k) inferInstance] (X k ⁻¹' Iic x) :=
    fun k => ⟨Iic x, measurableSet_Iic, rfl⟩
  have hprob : P {ω | ∀ k : Fin n, X k ω ≤ x} = ∏ k : Fin n, P (X k ⁻¹' Iic x) := by
    rw [hev]
    exact hind.meas_iInter hmeas_comap
  have hterm : ∀ k : Fin n, P.real (X k ⁻¹' Iic x) = cdf (P.map (X i)) x := by
    intro k
    have hk : P (X k ⁻¹' Iic x) = P (X i ⁻¹' Iic x) :=
      (hid k i).measure_mem_eq measurableSet_Iic
    rw [measureReal_def, hk, ← Measure.map_apply (hm i) measurableSet_Iic,
      ← measureReal_def, cdf_eq_real]
  rw [measureReal_def, hprob, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, hterm]
  simp

/-- PSE Result (6.16 distribution of the sample maximum).
Order-statistic form of Result 6.16 (`0 < n`): `P.real {ω | orderStat X n ω ≤ x} = F x ^ n`. -/
theorem result_6_16_distribution_sample_maximum_orderStat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ k : Fin n, Measurable (X k))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (x : ℝ) :
    P.real {ω | orderStat X n ω ≤ x} = cdf (P.map (X i)) x ^ n := by
  classical
  have heq : {ω | orderStat X n ω ≤ x} = {ω | ∀ k : Fin n, X k ω ≤ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderStat_le_iff_card_ge X hn le_rfl]
    constructor
    · intro hcard k
      have hfull : Finset.univ.filter (fun m : Fin n => X m ω ≤ x) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard)
      have hk : k ∈ Finset.univ.filter (fun m : Fin n => X m ω ≤ x) := by
        rw [hfull]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp hk).2
    · intro hall
      have hfull : Finset.univ.filter (fun m : Fin n => X m ω ≤ x) = Finset.univ := by
        ext m; simp [hall m]
      simp [hfull]
  rw [heq]
  exact result_6_16_distribution_sample_maximum P hm hind hid i x

/-- PSE Theorem 6.10.
Part 1 (Universal Binomial-Tail CDF Formula): for any i.i.d. sample `X : Fin n → Ω → ℝ` with
arbitrary marginal CDF `F = cdf (P.map (X i))` (not requiring continuity) and `1 ≤ j ≤ n`,
`P.real {ω | orderStat X j ω ≤ x} = ∑ k ∈ Finset.Icc j n, (n.choose k : ℝ) * F x ^ k * (1 - F x) ^ (n - k)`. -/
theorem theorem_6_10_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ k : Fin n, Measurable (X k))
    (hind : iIndepFun X P) (hid : ∀ a b : Fin n, IdentDistrib (X a) (X b) P P)
    (i : Fin n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (x : ℝ) :
    P.real {ω | orderStat X j ω ≤ x} =
      ∑ k ∈ Finset.Icc j n,
        (n.choose k : ℝ) * cdf (P.map (X i)) x ^ k * (1 - cdf (P.map (X i)) x) ^ (n - k) := by
  classical
  have : IsProbabilityMeasure (P.map (X i)) :=
    ⟨by rw [Measure.map_apply (hm i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set F : ℝ := cdf (P.map (X i)) x
  let E : Finset (Fin n) → Set Ω :=
    fun s => ⋂ m : Fin n, (if m ∈ s then X m ⁻¹' Iic x else (X m ⁻¹' Iic x)ᶜ)
  have hE_meas : ∀ s : Finset (Fin n), MeasurableSet (E s) := by
    intro s
    refine MeasurableSet.iInter fun m => ?_
    split_ifs
    · exact hm m measurableSet_Iic
    · exact (hm m measurableSet_Iic).compl
  have hE_mem : ∀ (s : Finset (Fin n)) (ω : Ω),
      ω ∈ E s ↔ Finset.univ.filter (fun m : Fin n => X m ω ≤ x) = s := by
    intro s ω
    simp only [E, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h m
      specialize h m
      by_cases hms : m ∈ s
      · simp only [hms, ↓reduceIte, Set.mem_preimage, Set.mem_Iic, iff_true] at h ⊢
        exact h
      · simp only [hms, ↓reduceIte, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic,
          iff_false] at h ⊢
        exact h
    · intro h m
      by_cases hms : m ∈ s
      · simp only [hms, ↓reduceIte, Set.mem_preimage, Set.mem_Iic]
        exact (h m).mpr hms
      · simp only [hms, ↓reduceIte, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic]
        exact fun hle => hms ((h m).mp hle)
  have hE_disj : Pairwise fun s₁ s₂ : Finset (Fin n) => Disjoint (E s₁) (E s₂) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (((hE_mem s₁ ω).mp h₁).symm.trans ((hE_mem s₂ ω).mp h₂))
  let 𝒮 : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun s => j ≤ #s)
  have hunion : {ω | orderStat X j ω ≤ x} = ⋃ s ∈ 𝒮, E s := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderStat_le_iff_card_ge X hj1 hjn, Set.mem_iUnion, 𝒮,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcard
      exact ⟨Finset.univ.filter (fun m : Fin n => X m ω ≤ x), hcard, (hE_mem _ ω).mpr rfl⟩
    · rintro ⟨s, hs, hωs⟩
      rwa [(hE_mem s ω).mp hωs]
  have hE_prob : ∀ s : Finset (Fin n), P.real (E s) = F ^ #s * (1 - F) ^ (n - #s) := by
    intro s
    have hcomap : ∀ m : Fin n,
        MeasurableSet[MeasurableSpace.comap (X m) inferInstance]
          (if m ∈ s then X m ⁻¹' Iic x else (X m ⁻¹' Iic x)ᶜ) := by
      intro m
      split_ifs
      · exact ⟨Iic x, measurableSet_Iic, rfl⟩
      · exact ⟨(Iic x)ᶜ, measurableSet_Iic.compl, rfl⟩
    have hp := hind.meas_iInter hcomap
    have hreal : P.real (E s) =
        ∏ m : Fin n, P.real (if m ∈ s then X m ⁻¹' Iic x else (X m ⁻¹' Iic x)ᶜ) := by
      rw [measureReal_def, hp, ENNReal.toReal_prod]
      rfl
    have hF_m : ∀ m : Fin n, P.real (X m ⁻¹' Iic x) = F := by
      intro m
      have hm_eq : P (X m ⁻¹' Iic x) = P (X i ⁻¹' Iic x) :=
        (hid m i).measure_mem_eq measurableSet_Iic
      rw [measureReal_def, hm_eq, ← Measure.map_apply (hm i) measurableSet_Iic,
        ← measureReal_def, ← cdf_eq_real]
    have hfactor : ∀ m : Fin n,
        P.real (if m ∈ s then X m ⁻¹' Iic x else (X m ⁻¹' Iic x)ᶜ) =
          if m ∈ s then F else 1 - F := by
      intro m
      split_ifs with hms
      · exact hF_m m
      · rw [probReal_compl_eq_one_sub (hm m measurableSet_Iic), hF_m m]
    rw [hreal]
    simp_rw [hfactor]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m : Fin n => m ∈ s)]
    have hs1 : Finset.univ.filter (fun m : Fin n => m ∈ s) = s := by ext m; simp
    have hs2 : #(Finset.univ.filter (fun m : Fin n => m ∉ s)) = n - #s := by
      have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun m : Fin n => m ∈ s)
      rw [hs1, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    congr 1
    · have hyes : ∀ m ∈ Finset.univ.filter (fun m : Fin n => m ∈ s),
          (if m ∈ s then F else 1 - F) = F :=
        fun m hm_mem => ite_eq_left (Finset.mem_filter.mp hm_mem).2
      rw [Finset.prod_congr rfl hyes, Finset.prod_const, hs1]
    · have hnot : ∀ m ∈ Finset.univ.filter (fun m : Fin n => m ∉ s),
          (if m ∈ s then F else 1 - F) = 1 - F :=
        fun m hm_mem => ite_eq_right (Finset.mem_filter.mp hm_mem).2
      rw [Finset.prod_congr rfl hnot, Finset.prod_const, hs2]
  have hsum_prob : P.real (⋃ s ∈ 𝒮, E s) = ∑ s ∈ 𝒮, P.real (E s) := by
    rw [measureReal_biUnion_finset (fun s₁ _ s₂ _ hne => hE_disj hne) (fun s _ => hE_meas s)]
  rw [hunion, hsum_prob]
  simp_rw [hE_prob]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun s : Finset (Fin n) => #s) (t := Finset.Icc j n)
    (fun s hs => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2,
      le_trans (Finset.card_le_univ s) (by simp)⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfib : 𝒮.filter (fun s : Finset (Fin n) => #s = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hjk, h⟩⟩
  have hcongr_k : ∀ s ∈ 𝒮.filter (fun s : Finset (Fin n) => #s = k),
      F ^ #s * (1 - F) ^ (n - #s) = F ^ k * (1 - F) ^ (n - k) := by
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hcongr_k, hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- PSE Result (6.16 second-largest order statistic).
Corrected distribution function of the second-largest order statistic `X_{(n - 1)}` (`2 ≤ n`):
`P.real {ω | orderStat X (n - 1) ω ≤ x} = F x ^ n + n * F x ^ (n - 1) * (1 - F x)`. -/
theorem result_6_16_second_largest_order_statistic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} (hm : ∀ k : Fin n, Measurable (X k))
    (hind : iIndepFun X P) (hid : ∀ a b : Fin n, IdentDistrib (X a) (X b) P P)
    (i : Fin n) (x : ℝ) :
    P.real {ω | orderStat X (n - 1) ω ≤ x} =
      cdf (P.map (X i)) x ^ n +
        (n : ℝ) * cdf (P.map (X i)) x ^ (n - 1) * (1 - cdf (P.map (X i)) x) := by
  rw [theorem_6_10_cdf P hm hind hid i (by omega : 1 ≤ n - 1) (by omega : n - 1 ≤ n) x]
  have hIcc : Finset.Icc (n - 1) n = {n - 1, n} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc, Finset.sum_pair (by omega : n - 1 ≠ n)]
  have hsub1 : n - (n - 1) = 1 := by omega
  have hchoose1 : n.choose (n - 1) = n := by
    have h1 : n - 1 ≤ n := by omega
    rw [← Nat.choose_symm h1, hsub1, Nat.choose_one_right]
  rw [hsub1, hchoose1, Nat.sub_self, Nat.choose_self]
  simp [pow_one]
  ring

/-! ### Density of `X_{(j)}` via 2D Triangle Fubini + Polynomial Antiderivative -/

private lemma setIntegral_Iic_cdf_pow_mul {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_int : Integrable f volume) :
    ∀ (m : ℕ) (x : ℝ),
      (∫ t in Iic x, (∫ s in Iic t, f s) ^ m * f t) =
        (∫ s in Iic x, f s) ^ (m + 1) / (m + 1 : ℝ) := by
  set F : ℝ → ℝ := fun t => ∫ s in Iic t, f s
  have hF_nn : ∀ t, 0 ≤ F t := fun t => setIntegral_nonneg measurableSet_Iic fun s _ => hf_nn s
  have hF_le : ∀ t, F t ≤ ∫ s, f s := by
    intro t
    rw [← setIntegral_univ]
    exact setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
      (ae_of_all _ fun s _ => Set.mem_univ s)
  have hF_meas : Measurable F := by
    refine Monotone.measurable fun t₁ t₂ hle =>
      setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
        (ae_of_all _ fun s hs => le_trans hs hle)
  have hFm_int : ∀ (m : ℕ), Integrable (fun t => F t ^ m * f t) volume := by
    intro m
    set M : ℝ := ∫ s, f s
    refine (hf_int.const_mul (M ^ m)).mono'
      ((hF_meas.pow_const m).mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hF_nn t) m) (hf_nn t))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hF_nn t) (hF_le t) m) (hf_nn t)
  intro m
  induction m with
  | zero =>
    intro x
    simp only [pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero, div_one]
  | succ m ih =>
    intro x
    let μx : Measure ℝ := volume.restrict (Iic x)
    let g : ℝ × ℝ → ℝ :=
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => F p.2 ^ m * f p.2 * f p.1)
    have htri_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hg_meas : Measurable g :=
      (((hF_meas.comp measurable_snd).pow_const m).mul
        (hf_meas.comp measurable_snd) |>.mul (hf_meas.comp measurable_fst)).indicator htri_meas
    have hprod_int : Integrable (fun p : ℝ × ℝ => (F p.2 ^ m * f p.2) * f p.1) (μx.prod μx) := by
      simpa [mul_comm] using
        (Integrable.mul_prod (f := f) (g := fun u => F u ^ m * f u)
          hf_int.integrableOn (hFm_int m).integrableOn)
    have hg_int : Integrable g (μx.prod μx) := by
      refine hprod_int.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      by_cases hp : p.2 ≤ p.1
      · simp [g, hp, abs_of_nonneg (hF_nn p.2), abs_of_nonneg (hf_nn p.2),
          abs_of_nonneg (hf_nn p.1)]
      · have hp' : p ∉ {q : ℝ × ℝ | q.2 ≤ q.1} := hp
        rw [show g p = 0 from indicator_of_notMem hp' _, norm_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg (hF_nn p.2) m) (hf_nn p.2)) (hf_nn p.1)
    have hiter1 :
        (∫ p, g p ∂μx.prod μx) =
          (1 / (m + 1 : ℝ)) * ∫ t in Iic x, F t ^ (m + 1) * f t := by
      rw [integral_prod g hg_int]
      have hslice1 : ∀ t ∈ Iic x,
          (∫ u, g (t, u) ∂μx) = (F t ^ (m + 1) / (m + 1 : ℝ)) * f t := by
        intro t ht
        have hind_u : ∀ u : ℝ,
            g (t, u) = (Iic t).indicator (fun u => (F u ^ m * f u) * f t) u := by
          intro u
          by_cases hut : u ≤ t <;> simp [g, hut]
        simp_rw [hind_u]
        rw [integral_indicator measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic,
          Iic_inter_Iic, inf_of_le_left ht, integral_mul_const, ih t]
      rw [setIntegral_congr_fun measurableSet_Iic hslice1]
      have hrew : (fun t => F t ^ (m + 1) / (m + 1 : ℝ) * f t) =
          fun t => (1 / (m + 1 : ℝ)) * (F t ^ (m + 1) * f t) := by
        ext t; ring
      rw [hrew, integral_const_mul]
    have hiter2 :
        (∫ p, g p ∂μx.prod μx) =
          F x * (∫ u in Iic x, F u ^ m * f u) - ∫ u in Iic x, F u ^ (m + 1) * f u := by
      rw [integral_prod_symm g hg_int]
      have hslice2 : ∀ u ∈ Iic x,
          (∫ t, g (t, u) ∂μx) = F u ^ m * f u * (F x - F u) := by
        intro u hu
        have hind_t : ∀ t : ℝ,
            g (t, u) = (Ici u).indicator (fun t => (F u ^ m * f u) * f t) t := by
          intro t
          by_cases hut : u ≤ t <;> simp [g, hut]
        simp_rw [hind_t]
        rw [integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici, Ici_inter_Iic,
          integral_const_mul]
        congr 1
        have hIoc_eq : (∫ t in Icc u x, f t) = ∫ t in Ioc u x, f t :=
          setIntegral_congr_set Ioc_ae_eq_Icc.symm
        have hunion : Iic u ∪ Ioc u x = Iic x := Iic_union_Ioc_eq_Iic hu
        have hdisj : Disjoint (Iic u) (Ioc u x) := Iic_disjoint_Ioc le_rfl
        have hsplit : F x = F u + ∫ t in Ioc u x, f t := by
          dsimp [F]
          rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
            hf_int.integrableOn hf_int.integrableOn]
        linarith [hIoc_eq, hsplit]
      rw [setIntegral_congr_fun measurableSet_Iic hslice2]
      have hsub_fn : (fun u => F u ^ m * f u * (F x - F u)) =
          fun u => F x * (F u ^ m * f u) - F u ^ (m + 1) * f u := by
        ext u; ring
      rw [hsub_fn,
        integral_sub ((hFm_int m).integrableOn.const_mul (F x)) (hFm_int (m + 1)).integrableOn,
        integral_const_mul]
    have hih_x : (∫ u in Iic x, F u ^ m * f u) = F x ^ (m + 1) / ((m : ℝ) + 1) := ih x
    rw [hih_x] at hiter2
    change (∫ t in Iic x, F t ^ (m + 1) * f t) = F x ^ (m + 1 + 1) / ((m + 1 : ℕ) + 1 : ℝ)
    rw [pow_succ' (F x) (m + 1)]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have heq := hiter1.symm.trans hiter2
    push_cast at heq ⊢
    field_simp [hm1_pos.ne', hm2_pos.ne'] at heq ⊢
    linarith

private lemma setIntegral_Iic_poly_deriv_cdf_mul {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_int : Integrable f volume)
    (Q : Polynomial ℝ) (x : ℝ) :
    (∫ t in Iic x, Q.derivative.eval (∫ s in Iic t, f s) * f t) =
      Q.eval (∫ s in Iic x, f s) - Q.eval 0 := by
  induction Q using Polynomial.induction_on' with
  | add P R ihP ihR =>
    set F : ℝ → ℝ := fun t => ∫ s in Iic t, f s
    have hF_meas : Measurable F := by
      refine Monotone.measurable fun t₁ t₂ hle =>
        setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
          (ae_of_all _ fun s hs => le_trans hs hle)
    have hpoly_int : ∀ S : Polynomial ℝ,
        IntegrableOn (fun t => S.eval (F t) * f t) (Iic x) volume := by
      intro S
      set M : ℝ := ∫ s, f s
      have hcomp : IsCompact (Icc (0 : ℝ) M) := isCompact_Icc
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn S.continuous.continuousOn
      refine (hf_int.integrableOn.const_mul B).mono'
        ((S.continuous.measurable.comp hF_meas).mul hf_meas).aestronglyMeasurable.restrict
        (ae_of_all _ fun t => ?_)
      have hFt_nn : 0 ≤ F t := setIntegral_nonneg measurableSet_Iic fun s _ => hf_nn s
      have hFt_le : F t ≤ M := by
        rw [show M = ∫ s in univ, f s from setIntegral_univ.symm]
        exact setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
          (ae_of_all _ fun s _ => Set.mem_univ s)
      have hSB : ‖S.eval (F t)‖ ≤ B := hB (F t) ⟨hFt_nn, hFt_le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t)]
      rw [Real.norm_eq_abs] at hSB
      exact mul_le_mul_of_nonneg_right hSB (hf_nn t)
    simp only [Polynomial.derivative_add, Polynomial.eval_add, add_mul]
    rw [integral_add (hpoly_int P.derivative) (hpoly_int R.derivative), ihP, ihR]
    ring
  | monomial k a =>
    rcases k with _ | k
    · simp
    · simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial, Nat.add_sub_cancel]
      have hrew : (fun t : ℝ => a * (k + 1 : ℝ) * (∫ s in Iic t, f s) ^ k * f t) =
          fun t : ℝ => (a * (k + 1 : ℝ)) * ((∫ s in Iic t, f s) ^ k * f t) := by
        ext t; ring
      push_cast
      rw [hrew, integral_const_mul, setIntegral_Iic_cdf_pow_mul hf_meas hf_nn hf_int k x,
        zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]

private lemma orderStat_poly_deriv {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (u : ℝ) :
    (∑ k ∈ Finset.Icc j n,
      Polynomial.C (n.choose k : ℝ) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (n - k)).derivative.eval u =
      ((n ! : ℝ) / (((j - 1)! : ℝ) * ((n - j)! : ℝ))) * u ^ (j - 1) * (1 - u) ^ (n - j) := by
  set Q : Polynomial ℝ :=
    ∑ k ∈ Finset.Icc j n,
      Polynomial.C (n.choose k : ℝ) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (n - k)
  let g : ℝ → ℝ := fun v => ∑ k ∈ Finset.Icc j n, (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k)
  have hQ_eval : ∀ v : ℝ, Q.eval v = g v := by
    intro v
    simp [Q, g, Polynomial.eval_finsetSum]
  have hQ_deriv : Q.derivative.eval u = deriv g u := by
    have h1 : HasDerivAt (fun v => Q.eval v) (Q.derivative.eval u) u := Q.hasDerivAt u
    simp_rw [hQ_eval] at h1
    exact h1.deriv.symm
  rw [hQ_deriv]
  let c : ℕ → ℝ := fun m => (n ! : ℝ) / (((m - 1)! : ℝ) * ((n - m)! : ℝ))
  have hterm_deriv : ∀ k ∈ Finset.Icc j n,
      HasDerivAt (fun v : ℝ => (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k))
        (c k * u ^ (k - 1) * (1 - u) ^ (n - k) -
          (if k = n then 0 else c (k + 1) * u ^ k * (1 - u) ^ (n - (k + 1)))) u := by
    intro k hk
    obtain ⟨hjk, hkn⟩ := Finset.mem_Icc.mp hk
    have hd1 : HasDerivAt (fun v : ℝ => (n.choose k : ℝ) * v ^ k)
        ((n.choose k : ℝ) * ((k : ℝ) * u ^ (k - 1))) u := by
      simpa using (hasDerivAt_pow k u).const_mul (n.choose k : ℝ)
    have hc1 : (n.choose k : ℝ) * (k : ℝ) = c k := by
      dsimp [c]
      have hfac := Nat.choose_mul_factorial_mul_factorial hkn
      have hk_fac : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
        have hk0 : k ≠ 0 := by omega
        exact_mod_cast (Nat.mul_factorial_pred hk0).symm
      have hcast : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
        exact_mod_cast hfac
      rw [hk_fac] at hcast
      have hden1 : ((k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden2 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hden1, hden2]
      linarith
    by_cases hkeqn : k = n
    · subst hkeqn
      simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte, sub_zero]
      convert hd1 using 1
      rw [← hc1]; ring
    · have hd2 : HasDerivAt (fun v : ℝ => (1 - v) ^ (n - k))
          (-((n - k : ℕ) : ℝ) * (1 - u) ^ (n - k - 1)) u := by
        have hlin : HasDerivAt (fun v : ℝ => 1 - v) (0 - 1) u :=
          (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
        convert hlin.pow (n - k) using 1
        ring
      have hc2 : (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) = c (k + 1) := by
        dsimp [c]
        have hfac := Nat.choose_mul_factorial_mul_factorial hkn
        have hnk_fac : ((n - k)! : ℝ) = ((n - k : ℕ) : ℝ) * ((n - (k + 1))! : ℝ) := by
          have hsub : n - k - 1 = n - (k + 1) := by omega
          have hnk0 : n - k ≠ 0 := by omega
          rw [← hsub]
          exact_mod_cast (Nat.mul_factorial_pred hnk0).symm
        have hcast : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
          exact_mod_cast hfac
        rw [hnk_fac] at hcast
        have hden1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hden2 : ((n - (k + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hden1, hden2]
        linarith
      have hsub_idx : n - k - 1 = n - (k + 1) := by omega
      rw [ite_eq_right hkeqn]
      convert hd1.mul hd2 using 1
      rw [hsub_idx, ← hc1, ← hc2]
      ring
  have hg_deriv : HasDerivAt g
      (∑ k ∈ Finset.Icc j n,
        (c k * u ^ (k - 1) * (1 - u) ^ (n - k) -
          if k = n then 0 else c (k + 1) * u ^ k * (1 - u) ^ (n - (k + 1)))) u :=
    HasDerivAt.fun_sum hterm_deriv
  rw [hg_deriv.deriv]
  set term : ℕ → ℝ := fun k => c k * u ^ (k - 1) * (1 - u) ^ (n - k)
  have htel : ∀ m : ℕ, j + m ≤ n →
      (∑ k ∈ Finset.Icc j (j + m),
        (term k - if k = n then 0 else term (k + 1))) =
      term j - (if j + m = n then 0 else term (j + m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hsplit : Finset.Icc j (j + (m + 1)) = insert (j + m + 1) (Finset.Icc j (j + m)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : j + m + 1 ∉ Finset.Icc j (j + m) := by
        simp only [Finset.mem_Icc]; omega
      have hne_n : j + m ≠ n := by omega
      have hassoc : j + (m + 1) = j + m + 1 := by omega
      rw [hsplit, Finset.sum_insert hnotmem, ih (by omega), ite_eq_right hne_n]
      simp only [hassoc]
      ring
  have htel_n := htel (n - j) (by omega)
  have hj_add : j + (n - j) = n := by omega
  simp only [hj_add, ↓reduceIte, sub_zero] at htel_n
  have hmatch : ∀ k ∈ Finset.Icc j n,
      (c k * u ^ (k - 1) * (1 - u) ^ (n - k) -
        if k = n then 0 else c (k + 1) * u ^ k * (1 - u) ^ (n - (k + 1))) =
      (term k - if k = n then 0 else term (k + 1)) := by
    intro k _
    rfl
  rw [Finset.sum_congr rfl hmatch, htel_n]

/-- PSE Theorem 6.10.
Part 2 (Marginal Density Formula): if `P.map (X i) = volume.withDensity (fun x => ENNReal.ofReal (f x))`
with `f` measurable and nonnegative, then for `1 ≤ j ≤ n`, `orderStat X j` has Lebesgue density
`f_{(j)}(x) = n! / ((j - 1)! (n - j)!) * F(x)^{j - 1} * (1 - F(x))^{n - j} * f(x)`. -/
theorem theorem_6_10_pdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ k : Fin n, Measurable (X k))
    (hind : iIndepFun X P) (hid : ∀ a b : Fin n, IdentDistrib (X a) (X b) P P)
    (i : Fin n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hlaw : P.map (X i) = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    P.map (orderStat X j) =
      volume.withDensity fun x =>
        ENNReal.ofReal
          (((n ! : ℝ) / (((j - 1)! : ℝ) * ((n - j)! : ℝ))) *
            cdf (P.map (X i)) x ^ (j - 1) * (1 - cdf (P.map (X i)) x) ^ (n - j) * f x) := by
  have : IsProbabilityMeasure (P.map (X i)) :=
    ⟨by rw [Measure.map_apply (hm i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (orderStat X j)) :=
    ⟨by rw [Measure.map_apply (measurable_orderStat hm j) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have huniv : (volume.withDensity fun x => ENNReal.ofReal (f x)) univ = 1 := by
      rw [← hlaw, measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    have hcongr : (∫⁻ x, ‖f x‖ₑ) = ∫⁻ x, ENNReal.ofReal (f x) :=
      lintegral_congr fun x => Real.enorm_eq_ofReal (hf_nn x)
    rw [HasFiniteIntegral, hcongr, huniv]
    exact ENNReal.one_lt_top
  have hcdf_eq : ∀ t : ℝ, cdf (P.map (X i)) t = ∫ s in Iic t, f s := by
    intro t
    rw [cdf_eq_real, hlaw, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun s _ => hf_nn s)]
  set Q : Polynomial ℝ :=
    ∑ k ∈ Finset.Icc j n,
      Polynomial.C (n.choose k : ℝ) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (n - k)
  have hQ0 : Q.eval 0 = 0 := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk0 : k ≠ 0 := by linarith [(Finset.mem_Icc.mp hk).1]
    simp [zero_pow hk0]
  have hQ1 : Q.eval 1 = 1 := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      one_pow, mul_one, sub_self]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hsub0 : n - k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).2
        omega
      rw [zero_pow hsub0, mul_zero]
    · intro hn_mem
      exact False.elim (hn_mem (Finset.mem_Icc.mpr ⟨hjn, le_rfl⟩))
  let f_j : ℝ → ℝ := fun x =>
    ((n ! : ℝ) / (((j - 1)! : ℝ) * ((n - j)! : ℝ))) *
      cdf (P.map (X i)) x ^ (j - 1) * (1 - cdf (P.map (X i)) x) ^ (n - j) * f x
  have hfj_nn : ∀ x : ℝ, 0 ≤ f_j x := by
    intro x
    have hF0 : 0 ≤ cdf (P.map (X i)) x := cdf_nonneg _ x
    have hF1 : 0 ≤ 1 - cdf (P.map (X i)) x := sub_nonneg.mpr (cdf_le_one _ x)
    have hfx : 0 ≤ f x := hf_nn x
    dsimp [f_j]
    positivity
  have hfj_meas : Measurable f_j := by
    have hF_meas : Measurable (fun x : ℝ => cdf (P.map (X i)) x) :=
      (monotone_cdf (P.map (X i))).measurable
    dsimp [f_j]
    exact (((measurable_const.mul (hF_meas.pow_const _)).mul
      ((measurable_const.sub hF_meas).pow_const _)).mul hf_meas)
  have hfj_eq_Q : ∀ x : ℝ, f_j x = Q.derivative.eval (∫ s in Iic x, f s) * f x := by
    intro x
    rw [orderStat_poly_deriv hj1 hjn, ← hcdf_eq]
  have hfj_Iic : ∀ x : ℝ, (∫ t in Iic x, f_j t) = Q.eval (cdf (P.map (X i)) x) := by
    intro x
    simp_rw [hfj_eq_Q]
    rw [setIntegral_Iic_poly_deriv_cdf_mul hf_meas hf_nn hf_int Q x, hQ0, sub_zero, ← hcdf_eq]
  have hfj_lint : (∫⁻ x, ENNReal.ofReal (f_j x)) = 1 := by
    have hcov : (⋃ k : ℕ, Iic (k : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    have hmono_sets : Monotone (fun k : ℕ => Iic (k : ℝ)) :=
      fun a b hab t (ht : t ≤ (a : ℝ)) => le_trans ht (Nat.cast_le.mpr hab)
    have hlim_lint :
        Tendsto (fun k : ℕ => ∫⁻ t in Iic (k : ℝ), ENNReal.ofReal (f_j t))
          atTop (𝓝 (∫⁻ t, ENNReal.ofReal (f_j t))) := by
      have h := tendsto_measure_iUnion_atTop
        (μ := volume.withDensity fun t => ENNReal.ofReal (f_j t)) hmono_sets
      simpa [Function.comp_def, withDensity_apply _ measurableSet_Iic, hcov,
        withDensity_apply _ MeasurableSet.univ] using h
    have hfj_intOn : ∀ x : ℝ, IntegrableOn f_j (Iic x) volume := by
      intro x
      set B : ℝ := ((n ! : ℝ) / (((j - 1)! : ℝ) * ((n - j)! : ℝ)))
      refine (hf_int.integrableOn.const_mul B).mono' hfj_meas.aestronglyMeasurable.restrict
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hfj_nn t)]
      have hF0 : 0 ≤ cdf (P.map (X i)) t := cdf_nonneg _ t
      have hF1 : cdf (P.map (X i)) t ≤ 1 := cdf_le_one _ t
      have hp1 : cdf (P.map (X i)) t ^ (j - 1) ≤ 1 := pow_le_one₀ hF0 hF1
      have hp2 : (1 - cdf (P.map (X i)) t) ^ (n - j) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hF1) (by linarith)
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      have hft : 0 ≤ f t := hf_nn t
      dsimp [f_j]
      calc
        B * cdf (P.map (X i)) t ^ (j - 1) * (1 - cdf (P.map (X i)) t) ^ (n - j) * f t
          ≤ B * 1 * 1 * f t := by
            gcongr
        _ = B * f t := by ring
    have hstep_k : ∀ k : ℕ,
        (∫⁻ t in Iic (k : ℝ), ENNReal.ofReal (f_j t)) =
          ENNReal.ofReal (Q.eval (cdf (P.map (X i)) (k : ℝ))) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hfj_intOn k) (ae_of_all _ hfj_nn), hfj_Iic]
    simp_rw [hstep_k] at hlim_lint
    have hcdf_top : Tendsto (fun k : ℕ => cdf (P.map (X i)) (k : ℝ)) atTop (𝓝 1) :=
      (tendsto_cdf_atTop (P.map (X i))).comp tendsto_natCast_atTop_atTop
    have hQ_top : Tendsto (fun k : ℕ => Q.eval (cdf (P.map (X i)) (k : ℝ))) atTop (𝓝 1) := by
      rw [← hQ1]
      exact (Q.continuous.tendsto 1).comp hcdf_top
    have hofReal_top :
        Tendsto (fun k : ℕ => ENNReal.ofReal (Q.eval (cdf (P.map (X i)) (k : ℝ))))
          atTop (𝓝 1) := by
      have h := (ENNReal.continuous_ofReal.tendsto 1).comp hQ_top
      simpa [Function.comp_def] using h
    exact tendsto_nhds_unique hlim_lint hofReal_top
  let ν : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f_j x)
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simpa [ν, withDensity_apply _ MeasurableSet.univ] using hfj_lint
  have hfj_int_all : Integrable f_j volume := by
    refine ⟨hfj_meas.aestronglyMeasurable, ?_⟩
    have hcongr : (∫⁻ x, ‖f_j x‖ₑ) = ∫⁻ x, ENNReal.ofReal (f_j x) :=
      lintegral_congr fun x => Real.enorm_eq_ofReal (hfj_nn x)
    rw [HasFiniteIntegral, hcongr, hfj_lint]
    exact ENNReal.one_lt_top
  refine Measure.eq_of_cdf _ ν ?_
  ext x
  rw [cdf_eq_real, cdf_eq_real,
    map_measureReal_apply (measurable_orderStat hm j) measurableSet_Iic]
  change P.real {ω | orderStat X j ω ≤ x} = ν.real (Iic x)
  rw [theorem_6_10_cdf P hm hind hid i hj1 hjn x]
  have hν_real : ν.real (Iic x) = ∫ t in Iic x, f_j t := by
    rw [measureReal_def, show ν (Iic x) = ∫⁻ t in Iic x, ENNReal.ofReal (f_j t) from
        withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hfj_int_all.integrableOn (ae_of_all _ hfj_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ => hfj_nn t)]
  rw [hν_real, hfj_Iic x]
  simp [Q, Polynomial.eval_finsetSum]

/-- PSE Theorem 6.10.
Combined CDF and PDF theorem for the `j`-th order statistic `X_{(j)}` (`1 ≤ j ≤ n`). -/
theorem theorem_6_10 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hm : ∀ k : Fin n, Measurable (X k))
    (hind : iIndepFun X P) (hid : ∀ a b : Fin n, IdentDistrib (X a) (X b) P P)
    (i : Fin n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (∀ x : ℝ, P.real {ω | orderStat X j ω ≤ x} =
      ∑ k ∈ Finset.Icc j n,
        (n.choose k : ℝ) * cdf (P.map (X i)) x ^ k * (1 - cdf (P.map (X i)) x) ^ (n - k)) ∧
    (∀ {f : ℝ → ℝ}, Measurable f → (∀ x, 0 ≤ f x) →
      P.map (X i) = (volume.withDensity fun x => ENNReal.ofReal (f x)) →
      P.map (orderStat X j) =
        volume.withDensity fun x =>
          ENNReal.ofReal
            (((n ! : ℝ) / (((j - 1)! : ℝ) * ((n - j)! : ℝ))) *
              cdf (P.map (X i)) x ^ (j - 1) * (1 - cdf (P.map (X i)) x) ^ (n - j) * f x)) :=
  ⟨theorem_6_10_cdf P hm hind hid i hj1 hjn,
    fun hf_meas hf_nn hlaw => theorem_6_10_pdf P hm hind hid i hj1 hjn hf_meas hf_nn hlaw⟩

end Hansen_PSE.Ch06
