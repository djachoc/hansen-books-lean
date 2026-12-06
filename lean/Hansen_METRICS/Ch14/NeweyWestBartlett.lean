import Hansen_METRICS.Ch14.NeweyWestScores

/-! # ECON Theorem 14.34: Bartlett weights, pair counts and limit algebra -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Hansen_METRICS.Ch14.NeweyWestAux

/-- ECON Theorem 14.34. Sums over the symmetric lag window as two-sided series. -/
theorem sum_range_shift_eq_tsum (F : ℤ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M + 1), F ((j : ℤ) - M) =
      ∑' l : ℤ, if l.natAbs ≤ M then F l else 0 := by
  rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) M) (fun l hl => by
    split_ifs with h
    · exfalso
      apply hl
      rw [Finset.mem_Icc]
      omega
    · rfl)]
  have h2 : ∑ b ∈ Finset.Icc (-(M : ℤ)) M, (if b.natAbs ≤ M then F b else 0) =
      ∑ b ∈ Finset.Icc (-(M : ℤ)) M, F b :=
    Finset.sum_congr rfl fun l hl => by
      rw [Finset.mem_Icc] at hl
      split_ifs with h
      · rfl
      · exfalso
        omega
  rw [h2]
  refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ) - M) (fun l : ℤ => (l + M).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    omega
  · intro j _
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    omega
  · intro j _
    rfl

/-- ECON Theorem 14.34. Number of sample pairs at lag `l`. -/
def lagCount (n : ℕ) (l : ℤ) : ℕ :=
  ((Finset.range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n)).card

/-- ECON Theorem 14.34. There are at most `n` sample pairs. -/
theorem lagCount_le (n : ℕ) (l : ℤ) : lagCount n l ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- ECON Theorem 14.34. There are at least `n - |l|` sample pairs. -/
theorem le_lagCount (n : ℕ) (l : ℤ) : (n : ℝ) - l.natAbs ≤ lagCount n l := by
  unfold lagCount
  rcases le_total 0 l with hl | hl
  · have hsub : Finset.Ico l.toNat n ⊆
        (Finset.range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hab : l.natAbs = l.toNat := by omega
    rcases le_total l.toNat n with h | h
    · have : ((n - l.toNat : ℕ) : ℝ) = (n : ℝ) - l.toNat := by rw [Nat.cast_sub h]
      rw [hab]
      calc (n : ℝ) - l.toNat = ((n - l.toNat : ℕ) : ℝ) := this.symm
        _ ≤ _ := by exact_mod_cast hc
    · have : (n : ℝ) ≤ l.natAbs := by rw [hab]; exact_mod_cast h
      have h0 : (0 : ℝ) ≤ _ := Nat.cast_nonneg ((Finset.range n).filter
        (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n)).card
      linarith
  · have hsub : Finset.range (n - l.natAbs) ⊆
        (Finset.range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    rcases le_total l.natAbs n with h | h
    · have : ((n - l.natAbs : ℕ) : ℝ) = (n : ℝ) - l.natAbs := by rw [Nat.cast_sub h]
      calc (n : ℝ) - l.natAbs = ((n - l.natAbs : ℕ) : ℝ) := this.symm
        _ ≤ _ := by exact_mod_cast hc
    · have : (n : ℝ) ≤ l.natAbs := by exact_mod_cast h
      have h0 : (0 : ℝ) ≤ _ := Nat.cast_nonneg ((Finset.range n).filter
        (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n)).card
      linarith

/-- ECON Theorem 14.34. The bandwidth condition gives `(2M+1)^2/n → 0`. -/
theorem tendsto_bandwidth_sq_div {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hRate : ∃ C : ℝ, ∀ᶠ n in atTop, ((M n : ℝ) ^ 3) / (n : ℝ) ≤ C) :
    Tendsto (fun n : ℕ => (2 * (M n : ℝ) + 1) ^ 2 / n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hRate
  have hMr : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hlim : Tendsto (fun n => 9 * C * (M n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hMr).const_mul (9 * C)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [hC, hM.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hM1 hn1
  have hMpos : (1 : ℝ) ≤ M n := by exact_mod_cast hM1
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1 : (2 * (M n : ℝ) + 1) ^ 2 ≤ 9 * (M n : ℝ) ^ 2 := by nlinarith
  calc (2 * (M n : ℝ) + 1) ^ 2 / n ≤ 9 * (M n : ℝ) ^ 2 / n := by gcongr
    _ = 9 * ((M n : ℝ) ^ 3 / n) * (M n : ℝ)⁻¹ := by field_simp
    _ ≤ 9 * C * (M n : ℝ)⁻¹ := by gcongr

/-- ECON Theorem 14.34. Bartlett weights with exact pair counts converge to the
full two-sided series (dominated convergence for series). -/
theorem tendsto_bartlett_bias {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {G : ℤ → ℝ}
    (hG : Summable fun l => |G l|) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2 * M n + 1),
      (1 - (((j : ℤ) - M n).natAbs : ℝ) / ((M n : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * (lagCount n ((j : ℤ) - M n) : ℝ)) * G ((j : ℤ) - M n))
      atTop (𝓝 (∑' l, G l)) := by
  let f : ℕ → ℤ → ℝ := fun n l => if l.natAbs ≤ M n then
    (1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) * ((n : ℝ)⁻¹ * (lagCount n l : ℝ)) * G l else 0
  have hrw : ∀ n : ℕ, (∑ j ∈ Finset.range (2 * M n + 1),
      (1 - (((j : ℤ) - M n).natAbs : ℝ) / ((M n : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * (lagCount n ((j : ℤ) - M n) : ℝ)) * G ((j : ℤ) - M n)) =
      ∑' l, f n l := fun n =>
    sum_range_shift_eq_tsum (fun l => (1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) *
      ((n : ℝ)⁻¹ * (lagCount n l : ℝ)) * G l) (M n)
  simp_rw [hrw]
  refine tendsto_tsum_of_dominated_convergence (bound := fun l => |G l|) hG ?_ ?_
  · intro l
    have hMr : Tendsto (fun n => (M n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hM)
    have hw : Tendsto (fun n => 1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (l.natAbs : ℝ))).div_atTop hMr
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have hlow : Tendsto (fun n : ℕ => 1 - (l.natAbs : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (l.natAbs : ℝ)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have hc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (lagCount n l : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have := le_lagCount n l
        calc 1 - (l.natAbs : ℝ) * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ * ((n : ℝ) - l.natAbs) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have : (lagCount n l : ℝ) ≤ n := by exact_mod_cast lagCount_le n l
        calc (n : ℝ)⁻¹ * (lagCount n l : ℝ) ≤ (n : ℝ)⁻¹ * n :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by field_simp
    have hev : ∀ᶠ n in atTop, l.natAbs ≤ M n := hM.eventually_ge_atTop _
    have hlim := (hw.mul hc).mul_const (G l)
    rw [one_mul, one_mul] at hlim
    refine hlim.congr' (hev.mono fun n hn => ?_)
    simp [f, hn]
  · refine Eventually.of_forall fun n l => ?_
    simp only [f]
    split_ifs with hl
    · have hM1 : (0 : ℝ) < (M n : ℝ) + 1 := by positivity
      have hw0 : 0 ≤ 1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one hM1]
        have : (l.natAbs : ℝ) ≤ M n := by exact_mod_cast hl
        linarith
      have hw1 : 1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1) ≤ 1 := by
        have : 0 ≤ (l.natAbs : ℝ) / ((M n : ℝ) + 1) := by positivity
        linarith
      have hc0 : 0 ≤ (n : ℝ)⁻¹ * (lagCount n l : ℝ) := by positivity
      have hc1 : (n : ℝ)⁻¹ * (lagCount n l : ℝ) ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          simp
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
          have : (lagCount n l : ℝ) ≤ n := by exact_mod_cast lagCount_le n l
          calc (n : ℝ)⁻¹ * (lagCount n l : ℝ) ≤ (n : ℝ)⁻¹ * n :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = 1 := by field_simp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hc0]
      have h1 : (1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) * ((n : ℝ)⁻¹ * (lagCount n l : ℝ)) ≤ 1 :=
        (mul_le_mul hw1 hc1 hc0 zero_le_one).trans_eq (one_mul 1)
      have h2 : 0 ≤ (1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) * ((n : ℝ)⁻¹ * (lagCount n l : ℝ)) :=
        mul_nonneg hw0 hc0
      calc _ ≤ 1 * |G l| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |G l| := one_mul _
    · simp

/-- ECON Theorem 14.34. Finite sums of real sequences converging in probability. -/
theorem tendstoInMeasure_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → ℕ → Ω → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (fun _ => a i)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun _ => ∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendstoInMeasure_of_tendsto (c := fun _ => (0 : ℝ)) tendsto_const_nhds
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact tendstoInMeasure_add (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- ECON Theorem 14.34. Agreement off events of vanishing probability preserves
convergence to zero in probability. -/
theorem tendstoInMeasure_zero_of_eq_off {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => 0)) {S : ℕ → Set Ω}
    (hS : Tendsto (fun n => μ (S n)) atTop (𝓝 0)) (heq : ∀ n ω, ω ∉ S n → g n ω = f n ω) :
    TendstoInMeasure μ g atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hsum := (hf ε hε).add hS
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
  by_cases hω' : ω ∈ S n
  · exact Or.inr hω'
  · left
    have h1 : ε ≤ ‖g n ω - 0‖ := hω
    show ε ≤ ‖f n ω - 0‖
    rwa [← heq n ω hω']

/-- ECON Theorem 14.34. Lagged sample sums are dominated by the full sample sum. -/
theorem sum_filter_shift_le {E : ℤ → ℝ} (hE : ∀ k, 0 ≤ E k) (n : ℕ) (l : ℤ) :
    ∑ i ∈ (Finset.range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n),
      E ((i : ℤ) - l) ≤ ∑ k ∈ Finset.range n, E k := by
  set s := (Finset.range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n)
  have hmem (i : ℕ) (hi : i ∈ s) : 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n :=
    (Finset.mem_filter.mp hi).2
  have hinj : Set.InjOn (fun i : ℕ => ((i : ℤ) - l).toNat) s := by
    intro a ha b hb hab
    have h1 := hmem a ha
    have h2 := hmem b hb
    simp only at hab
    omega
  have hval : ∀ i ∈ s, E ((i : ℤ) - l) = E (((((i : ℤ) - l).toNat : ℕ) : ℤ)) := by
    intro i hi
    have := hmem i hi
    rw [Int.toNat_of_nonneg this.1]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := fun k : ℕ => E (k : ℤ)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hE _)
  intro k hk
  rw [Finset.mem_image] at hk
  obtain ⟨i, hi, rfl⟩ := hk
  have := hmem i hi
  rw [Finset.mem_range]
  omega

end Hansen_METRICS.Ch14.NeweyWestAux
