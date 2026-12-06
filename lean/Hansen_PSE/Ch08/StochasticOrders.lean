import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Mathlib.Analysis.Asymptotics.Defs

/-!
Chapter 8, Central Limit Theory: Stochastic Order Symbols (`o_p` and `O_p`).

Formalizes Section 8.14 of Hansen (2022), *Probability and Statistics for Economists*:
* `result_8_14_comparison_stochastic_orders` (+ `_part1`, `_part2`, `_converse_false`):
  `o_p(1) ⇒ O_p(1)`, non-converse (`Z_n ≡ 1` is `O_p(1)` but not `o_p(1)`), and rate comparison
  `Z_n = O_p(a_n) ∧ a_n / b_n → 0 ⇒ Z_n = o_p(b_n)`.
* `result_8_14_distributional_convergence_implies`: Convergence in distribution in `ℝ^k` implies
  `O_p(1)`.
* `result_8_14_stochastic_order_plug_estimator`: Under Theorem 8.9, `β̂_n - β = O_p(n^{-1/2})` and
  `√n • (β̂_n - β) = O_p(1)`.
* `theorem_8_12` (+ `_part1`, `_part2`, `_bochner`): `δ`-moment Markov rate bounds
  `E‖Z_n‖^δ = O(a_n) ⇒ Z_n = O_p(a_n^{1/δ})` and `E‖Z_n‖^δ = o(a_n) ⇒ Z_n = o_p(a_n^{1/δ})`.
* `result_8_14_sums_products_stochastic_orders` (+ `_part1` .. `_part6`): The six arithmetic rules
  for sums and products of `o_p(1)` and `O_p(1)` sequences.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch08

open Hansen_PSE.Common

/-! ### Section 8.14: Comparison of Stochastic Orders -/

/-- PSE Result (8.14 comparison of stochastic orders).
Part 1: `Z_n = o_p(1)` implies `Z_n = O_p(1)`. -/
theorem result_8_14_comparison_stochastic_orders_part1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    (hZ : IsLittleOpF μ Z atTop 1) :
    BoundedInProbability μ Z atTop 1 :=
  hZ.boundedInProbability

/-- PSE Result (8.14 comparison of stochastic orders).
Part 2: if `Z_n = O_p(a_n)`, `b_n > 0` eventually, and `a_n / b_n → 0`, then `Z_n = o_p(b_n)`. -/
theorem result_8_14_comparison_stochastic_orders_part2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E} {a b : ℕ → ℝ}
    (hZ : BoundedInProbability μ Z atTop a)
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hratio : Tendsto (fun n => a n / b n) atTop (𝓝 0)) :
    IsLittleOpF μ Z atTop b :=
  hZ.isLittleOpF_of_tendsto_ratio hb hratio

/-- PSE Result (8.14 comparison of stochastic orders).
Part 2 under the guard `b_n ≠ 0` eventually (any sign): if `Z_n = O_p(a_n)` and
`a_n / b_n → 0`, then `Z_n = o_p(b_n)`. -/
theorem result_8_14_comparison_stochastic_orders_part2_ne
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E} {a b : ℕ → ℝ}
    (hZ : BoundedInProbability μ Z atTop a)
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hratio : Tendsto (fun n => a n / b n) atTop (𝓝 0)) :
    IsLittleOpF μ Z atTop b := by
  have hb' : ∀ᶠ n in atTop, 0 < |b n| := hb.mono fun n hn => abs_pos.mpr hn
  have h1 : Tendsto (fun n => |a n / b n|) atTop (𝓝 0) := by
    simpa using hratio.abs
  have hratio' : Tendsto (fun n => a n / |b n|) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => le_of_eq ?_) h1
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_abs]
  exact (result_8_14_comparison_stochastic_orders_part2 hZ hb' hratio').congr_rate
    (Eventually.of_forall fun n => abs_abs (b n))

/-- PSE Result (8.14 comparison of stochastic orders).
Failure of the converse: the deterministic constant sequence `Z_n ≡ 1` on any probability space
is `O_p(1)` but not `o_p(1)`. -/
theorem result_8_14_comparison_stochastic_orders_converse_false
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    BoundedInProbability (fun _ : ℕ => P) (fun _ _ => (1 : ℝ)) atTop 1 ∧
      ¬ IsLittleOpF (fun _ : ℕ => P) (fun _ _ => (1 : ℝ)) atTop 1 := by
  refine ⟨?_, ?_⟩
  · intro ε _hε
    refine ⟨1, zero_le_one, ?_⟩
    simp
  · intro ho
    have hhalf := ho (1 / 2) (by norm_num)
    have hev : (fun n : ℕ => P {ω | (1 / 2 : ℝ) * |(1 : ℕ → ℝ) n| < ‖(1 : ℝ)‖}) =
        fun _ => (1 : ℝ≥0∞) := by
      ext n
      have huniv : {ω : Ω | (1 / 2 : ℝ) * |(1 : ℕ → ℝ) n| < ‖(1 : ℝ)‖} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Pi.one_apply, abs_one, mul_one, norm_one, Set.mem_univ,
          iff_true]
        norm_num
      rw [huniv, measure_univ]
    rw [hev] at hhalf
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hhalf)

/-- PSE Result (8.14 comparison of stochastic orders).
Combined comparison theorem: `o_p(1)` implies `O_p(1)`, and `O_p(a_n)` with `b_n > 0` eventually
and `a_n / b_n → 0` implies `o_p(b_n)`. -/
theorem result_8_14_comparison_stochastic_orders
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E} :
    (IsLittleOpF μ Z atTop 1 → BoundedInProbability μ Z atTop 1) ∧
      (∀ {a b : ℕ → ℝ},
        BoundedInProbability μ Z atTop a →
        (∀ᶠ n in atTop, 0 < b n) →
        Tendsto (fun n => a n / b n) atTop (𝓝 0) →
        IsLittleOpF μ Z atTop b) :=
  ⟨result_8_14_comparison_stochastic_orders_part1,
    fun hZ hb hratio => result_8_14_comparison_stochastic_orders_part2 hZ hb hratio⟩

/-! ### Section 8.14: Distributional Convergence and Plug-In Stochastic Order -/

/-- PSE Result (8.14 distributional convergence implies stochastic boundedness).
If a sequence of `ℝ^k`-valued random vectors `Z_n` converges in distribution to `Z₀`, then
`Z_n = O_p(1)`. -/
theorem result_8_14_distributional_convergence_implies
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)} {Z₀ : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : TendstoInDistribution Z atTop Z₀ P P') :
    BoundedInProbability P Z atTop 1 :=
  tendstoInDistribution_boundedInProbability hZ

/-- PSE Result (8.14 stochastic order of the plug-in estimator).
Under the hypotheses of Theorem 8.9, the plug-in estimator `β̂_n = h(θ̂_n)` for `β = h(P[g ∘ X_0])`
satisfies both `β̂_n - β = O_p(n^{-1/2})` ((8.8)) and `√n • (β̂_n - β) = O_p(1)`. -/
theorem result_8_14_stochastic_order_plug_estimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h H' (P[fun ω => g (X 0 ω)])) :
    BoundedInProbability (fun _ => P)
        (fun (n : ℕ) ω => h (pluginSampleMean g X n ω) - h (P[fun ω => g (X 0 ω)]))
        atTop (fun n => (Real.sqrt (n : ℝ))⁻¹) ∧
      BoundedInProbability (fun _ => P)
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) • (h (pluginSampleMean g X n ω) - h (P[fun ω => g (X 0 ω)])))
        atTop 1 := by
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (asympCov g H' X P)
  have hY_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hconv := theorem_8_9 hindep hident hg_meas hL2 hh_meas hh_deriv hY_law
  have hOp1 : BoundedInProbability (fun _ => P)
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (h (pluginSampleMean g X n ω) - h (P[fun ω => g (X 0 ω)])))
      atTop 1 :=
    tendstoInDistribution_boundedInProbability hconv
  have hsn_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  exact ⟨BoundedInProbability.of_smul_inv hsn_pos hOp1, hOp1⟩

/-! ### Section 8.14: Moment Bounds (`Theorem 8.12`) and Algebra of Stochastic Orders -/

/-- PSE Theorem 8.12.
Part 1 (big-O moment bound): if `δ > 0`, `a_n > 0` eventually, and
`∫⁻ ω, ‖Z_n ω‖ₑ ^ δ ∂P_n ≤ ENNReal.ofReal (M * a_n)` eventually, then `Z_n = O_p(a_n^{1/δ})`. -/
theorem theorem_8_12_part1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    {M : ℝ} (hbound : ∀ᶠ n in atTop, ∫⁻ ω, ‖Z n ω‖ₑ ^ δ ∂(P n) ≤ ENNReal.ofReal (M * a n)) :
    BoundedInProbability P Z atTop (fun n => (a n) ^ (1 / δ)) :=
  boundedInProbability_of_lintegral_rpow_le hZ hδ ha hbound

/-- PSE Theorem 8.12.
Part 2 (little-o moment bound): if `δ > 0`, `a_n > 0` eventually, and for every `c > 0`,
`∫⁻ ω, ‖Z_n ω‖ₑ ^ δ ∂P_n ≤ ENNReal.ofReal (c * a_n)` eventually, then `Z_n = o_p(a_n^{1/δ})`. -/
theorem theorem_8_12_part2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hbound : ∀ c : ℝ, 0 < c →
      ∀ᶠ n in atTop, ∫⁻ ω, ‖Z n ω‖ₑ ^ δ ∂(P n) ≤ ENNReal.ofReal (c * a n)) :
    IsLittleOpF P Z atTop (fun n => (a n) ^ (1 / δ)) :=
  isLittleOpF_of_lintegral_rpow_le hZ hδ ha hbound

/-- PSE Theorem 8.12.
Markov `δ`-moment stochastic-order theorem (`δ > 0`, `a_n > 0` eventually): an `O(a_n)` bound on
the `δ`-th absolute moment implies `Z_n = O_p(a_n^{1/δ})`, and an `o(a_n)` bound implies
`Z_n = o_p(a_n^{1/δ})`. -/
theorem theorem_8_12
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) :
    ((∃ M : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ‖Z n ω‖ₑ ^ δ ∂(P n) ≤ ENNReal.ofReal (M * a n)) →
        BoundedInProbability P Z atTop (fun n => (a n) ^ (1 / δ))) ∧
      ((∀ c : ℝ, 0 < c →
          ∀ᶠ n in atTop, ∫⁻ ω, ‖Z n ω‖ₑ ^ δ ∂(P n) ≤ ENNReal.ofReal (c * a n)) →
        IsLittleOpF P Z atTop (fun n => (a n) ^ (1 / δ))) :=
  ⟨fun ⟨_M, hM⟩ => theorem_8_12_part1 hZ hδ ha hM,
    theorem_8_12_part2 hZ hδ ha⟩

/-- PSE Theorem 8.12.
Bochner-integral `IsBigO` / `IsLittleO` formulation of Theorem 8.12 under explicit `δ`-moment
integrability `∀ n, Integrable (fun ω => ‖Z n ω‖ ^ δ) (P n)`. -/
theorem theorem_8_12_bochner
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E}
    (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hint : ∀ n, Integrable (fun ω => ‖Z n ω‖ ^ δ) (P n)) :
    (((fun n => ∫ ω, ‖Z n ω‖ ^ δ ∂(P n)) =O[atTop] a) →
        BoundedInProbability P Z atTop (fun n => (a n) ^ (1 / δ))) ∧
      (((fun n => ∫ ω, ‖Z n ω‖ ^ δ ∂(P n)) =o[atTop] a) →
        IsLittleOpF P Z atTop (fun n => (a n) ^ (1 / δ))) := by
  have hlint_eq : ∀ n, ∫⁻ ω, ‖Z n ω‖ₑ ^ δ ∂(P n) =
      ENNReal.ofReal (∫ ω, ‖Z n ω‖ ^ δ ∂(P n)) := fun n => by
    rw [ofReal_integral_eq_lintegral_ofReal (hint n)
      (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) δ)]
    refine lintegral_congr fun ω => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hδ.le]
  refine ⟨fun hO => ?_, fun ho => ?_⟩
  · obtain ⟨M, hM⟩ := hO.bound
    refine theorem_8_12_part1 hZ hδ ha (M := M) ?_
    filter_upwards [ha, hM] with n han hMn
    rw [hlint_eq n]
    have hnn : 0 ≤ ∫ ω, ‖Z n ω‖ ^ δ ∂(P n) :=
      integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) δ
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg han.le] at hMn
    exact ENNReal.ofReal_le_ofReal hMn
  · refine theorem_8_12_part2 hZ hδ ha fun c hc => ?_
    filter_upwards [ha, ho.bound hc] with n han hcn
    rw [hlint_eq n]
    have hnn : 0 ≤ ∫ ω, ‖Z n ω‖ ^ δ ∂(P n) :=
      integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) δ
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg han.le] at hcn
    exact ENNReal.ofReal_le_ofReal hcn

/-- PSE Result (8.14 sums and products of stochastic orders).
Rule 1: `o_p(1) + o_p(1) = o_p(1)`. -/
theorem result_8_14_sums_products_stochastic_orders_part1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → E}
    (hX : IsLittleOpF μ X atTop 1) (hY : IsLittleOpF μ Y atTop 1) :
    IsLittleOpF μ (fun n ω => X n ω + Y n ω) atTop 1 :=
  hX.add hY

/-- PSE Result (8.14 sums and products of stochastic orders).
Rule 2: `o_p(1) + O_p(1) = O_p(1)`. -/
theorem result_8_14_sums_products_stochastic_orders_part2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → E}
    (hX : IsLittleOpF μ X atTop 1) (hY : BoundedInProbability μ Y atTop 1) :
    BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1 :=
  hX.add_boundedInProbability hY

/-- PSE Result (8.14 sums and products of stochastic orders).
Rule 3: `O_p(1) + O_p(1) = O_p(1)`. -/
theorem result_8_14_sums_products_stochastic_orders_part3
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → E}
    (hX : BoundedInProbability μ X atTop 1) (hY : BoundedInProbability μ Y atTop 1) :
    BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1 :=
  hX.add hY

/-- PSE Result (8.14 sums and products of stochastic orders).
Rule 4: `o_p(1) * o_p(1) = o_p(1)`. -/
theorem result_8_14_sums_products_stochastic_orders_part4
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {R : Type*} [SeminormedRing R]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → R}
    (hX : IsLittleOpF μ X atTop 1) (hY : IsLittleOpF μ Y atTop 1) :
    IsLittleOpF μ (fun n ω => X n ω * Y n ω) atTop 1 :=
  (hX.mul hY).congr_rate (Eventually.of_forall fun _ => by simp)

/-- PSE Result (8.14 sums and products of stochastic orders).
Rule 5: `o_p(1) * O_p(1) = o_p(1)`. -/
theorem result_8_14_sums_products_stochastic_orders_part5
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {R : Type*} [SeminormedRing R]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → R}
    (hX : IsLittleOpF μ X atTop 1) (hY : BoundedInProbability μ Y atTop 1) :
    IsLittleOpF μ (fun n ω => X n ω * Y n ω) atTop 1 :=
  (hX.mul_boundedInProbability hY).congr_rate (Eventually.of_forall fun _ => by simp)

/-- PSE Result (8.14 sums and products of stochastic orders).
Rule 6: `O_p(1) * O_p(1) = O_p(1)`. -/
theorem result_8_14_sums_products_stochastic_orders_part6
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {R : Type*} [SeminormedRing R]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → R}
    (hX : BoundedInProbability μ X atTop 1) (hY : BoundedInProbability μ Y atTop 1) :
    BoundedInProbability μ (fun n ω => X n ω * Y n ω) atTop 1 :=
  (hX.mul hY).congr_rate (Eventually.of_forall fun _ => by simp)

/-- PSE Result (8.14 sums and products of stochastic orders).
Combined six-rule arithmetic theorem for sums and products of `o_p(1)` and `O_p(1)` sequences in a
seminormed ring `R`:
`o_p(1) + o_p(1) = o_p(1)`, `o_p(1) + O_p(1) = O_p(1)`, `O_p(1) + O_p(1) = O_p(1)`,
`o_p(1) * o_p(1) = o_p(1)`, `o_p(1) * O_p(1) = o_p(1)`, and `O_p(1) * O_p(1) = O_p(1)`. -/
theorem result_8_14_sums_products_stochastic_orders
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {R : Type*} [SeminormedRing R]
    (μ : ∀ n, Measure (Ω n)) :
    (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → IsLittleOpF μ Y atTop 1 →
        IsLittleOpF μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        BoundedInProbability μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω + Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → IsLittleOpF μ Y atTop 1 →
        IsLittleOpF μ (fun n ω => X n ω * Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        IsLittleOpF μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        IsLittleOpF μ (fun n ω => X n ω * Y n ω) atTop 1) ∧
      (∀ {X Y : ∀ n, Ω n → R},
        BoundedInProbability μ X atTop 1 → BoundedInProbability μ Y atTop 1 →
        BoundedInProbability μ (fun n ω => X n ω * Y n ω) atTop 1) :=
  ⟨fun hX hY => result_8_14_sums_products_stochastic_orders_part1 hX hY,
    fun hX hY => result_8_14_sums_products_stochastic_orders_part2 hX hY,
    fun hX hY => result_8_14_sums_products_stochastic_orders_part3 hX hY,
    fun hX hY => result_8_14_sums_products_stochastic_orders_part4 hX hY,
    fun hX hY => result_8_14_sums_products_stochastic_orders_part5 hX hY,
    fun hX hY => result_8_14_sums_products_stochastic_orders_part6 hX hY⟩

end Hansen_PSE.Ch08
