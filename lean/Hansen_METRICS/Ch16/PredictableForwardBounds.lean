import Hansen_METRICS.Ch16.MartingaleMaximalBounds

/-! Bounds for predictable forward sums with truncated integrand coefficients. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1800000 in
/-- Predictable weights bounded by a deterministic envelope preserve the martingale-difference property. -/
theorem bounded_predictable_weight {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Filtration ℕ mΩ} {x c : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable[G (i+1)] (x i)) (hX₂ : ∀ i, MemLp (x i) 2 P)
    (hZero : ∀ i, P[x i | G i] =ᵐ[P] 0)
    (hC : ∀ i, StronglyMeasurable[G i] (c i)) {A : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |c i ω| ≤ A) (i : ℕ) :
    StronglyMeasurable[G (i+1)] (c i * x i) ∧ MemLp (c i * x i) 2 P ∧
      P[c i * x i | G i] =ᵐ[P] 0 ∧
      (∫ ω, ((c i * x i) ω)^2 ∂P) ≤ A^2 * ∫ ω, (x i ω)^2 ∂P := by
  have hm : StronglyMeasurable[G (i+1)] (c i * x i) :=
    ((hC i).mono (G.mono (Nat.le_succ i))).mul (hX i)
  have hL₂ : MemLp (c i * x i) 2 P := by
    apply ((hX₂ i).const_mul A).of_le (hm.mono (G.le (i+1))).aestronglyMeasurable
    filter_upwards [hBound i] with ω hω
    simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
  refine ⟨hm, hL₂, ?_, ?_⟩
  · have h := condExp_mul_of_stronglyMeasurable_left (hC i) (hL₂.integrable (by norm_num))
      ((hX₂ i).integrable (by norm_num))
    filter_upwards [h, hZero i] with ω hω h0
    simp only [hω, Pi.mul_apply, h0, Pi.zero_apply, mul_zero]
  · rw [← integral_const_mul]
    apply integral_mono_ae hL₂.integrable_sq ((hX₂ i).integrable_sq.const_mul _)
    filter_upwards [hBound i] with ω hω
    change (c i ω * x i ω)^2 ≤ A^2 * (x i ω)^2
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2

set_option maxHeartbeats 2300000 in
/-- Clipping coefficient differences gives a martingale probability bound on
the good event where every coefficient was already small. -/
theorem predictable_forward_remainder_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Filtration ℕ mΩ} {x c : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable[G (i+1)] (x i)) (hX₂ : ∀ i, MemLp (x i) 2 P)
    (hZero : ∀ i, P[x i | G i] =ᵐ[P] 0)
    (hC : ∀ i, StronglyMeasurable[G i] (c i)) {A B : ℝ} (hA : 0 ≤ A)
    (hCov : ∀ i, (∫ ω, (x i ω)^2 ∂P) ≤ B) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    P {ω | δ ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, c i ω * x i ω|} ≤
      P {ω | ∃ i < n, A < |c i ω|} + ENNReal.ofReal (B*A^2/δ^2) := by
  let c₀ (i : ℕ) := {ω | |c i ω| ≤ A}.indicator (c i)
  have hC₀ (i : ℕ) : StronglyMeasurable[G i] (c₀ i) := by
    have hset : MeasurableSet[G i] {ω | |c i ω| ≤ A} := by
      let _ : MeasurableSpace Ω := G i
      exact measurableSet_le (continuous_abs.measurable.comp (hC i).measurable) measurable_const
    exact (hC i).indicator hset
  have hBd (i : ℕ) : ∀ᵐ ω ∂P, |c₀ i ω| ≤ A := Eventually.of_forall fun ω => by
    by_cases h : |c i ω| ≤ A <;> simp [c₀, h, hA]
  let d (i : ℕ) := c₀ i * x i
  have hd (i : ℕ) := bounded_predictable_weight hX hX₂ hZero hC₀ hA hBd i
  have hdM (i : ℕ) : StronglyMeasurable[G (i+1)] (d i) := (hd i).1
  have hd₂ (i : ℕ) : MemLp (d i) 2 P := (hd i).2.1
  have hdZ (i : ℕ) : P[d i | G i] =ᵐ[P] 0 := (hd i).2.2.1
  let S (b : ℕ) (ω : Ω) := ∑ i ∈ Finset.range b, d i ω
  have hM : Martingale S G P := partialSums_martingale hdM (fun i => (hd₂ i).integrable (by norm_num)) hdZ
  have hS₂ (b : ℕ) : MemLp (S b) 2 P := memLp_finsetSum _ (fun i _ => hd₂ i)
  let M := {ω | ∃ i ≤ n, δ * Real.sqrt n ≤ |S i ω|}
  have hrt := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)
  have hProb : P M ≤ ENNReal.ofReal (B*A^2/δ^2) := by
    apply (martingale_even_power_probability hM (show Even (2 : ℕ) by decide)
      (fun i => (hS₂ i).integrable_sq) n (mul_pos hδ hrt)).trans
    apply ENNReal.ofReal_le_ofReal
    have hs : (∫ ω, (S n ω)^2 ∂P) = ∑ i ∈ Finset.range n, ∫ ω, (d i ω)^2 ∂P :=
      partialSums_secondMoment hdM hd₂ hdZ n
    rw [hs]
    calc
      _ ≤ (∑ _i ∈ Finset.range n, A^2*B) / (δ*Real.sqrt n)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact Finset.sum_le_sum fun i _ => (hd i).2.2.2.trans
          (mul_le_mul_of_nonneg_left (hCov i) (sq_nonneg _))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        field_simp [hδ.ne', (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
  let E := {ω | ∃ i < n, A < |c i ω|}
  have hCover : {ω | δ ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, c i ω * x i ω|} ⊆ E ∪ M := by
    intro ω hω
    by_cases h : ω ∈ E
    · exact Or.inl h
    · right
      have he : ∑ i ∈ Finset.range n, c i ω * x i ω = S n ω := by
        apply Finset.sum_congr rfl
        intro i hi
        have hb : |c i ω| ≤ A := not_lt.mp (fun hbad => h ⟨i,Finset.mem_range.1 hi,hbad⟩)
        simp [d, c₀, hb]
      change δ ≤ |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, c i ω * x i ω| at hω
      rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr hrt.le), ← div_eq_inv_mul] at hω
      exact ⟨n, le_rfl, (le_div_iff₀ hrt).1 hω⟩
  exact (measure_mono hCover).trans ((measure_union_le E M).trans (add_le_add le_rfl hProb))

end Hansen_METRICS.Ch16
