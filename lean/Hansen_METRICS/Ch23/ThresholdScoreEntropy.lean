import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
import StatLean.AsymptoticStatistics.EmpiricalProcess.UniformCoveringBook
import StatLean.AsymptoticStatistics.ForMathlib.SqrtLogIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
Covering entropy of bounded marked threshold scores.

Nested supports reduce the squared L² distance to a difference of normalized
weighted masses. This yields an internal cover under every probability law.
-/

noncomputable section
open Filter MeasureTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Binning a scalar in [0,1] gives a finite internal net with at most N+1 centers. -/
theorem threshold_finite_unit_interval_buckets {T : Type*} (F : T → ℝ)
    (hF : ∀ t, F t ∈ Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset T, S.card ≤ N+1 ∧ ∀ t, ∃ u ∈ S, |F t - F u| < (N : ℝ)⁻¹ := by
  classical
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  let code (t : T) : Fin (N+1) := ⟨⌊(N : ℝ) * F t⌋₊, by
    apply Nat.lt_succ_of_le
    have hcast : (⌊(N : ℝ) * F t⌋₊ : ℝ) ≤ (N : ℝ) :=
      (Nat.floor_le (mul_nonneg hNR.le (hF t).1)).trans
        (mul_le_of_le_one_right hNR.le (hF t).2)
    exact_mod_cast hcast⟩
  let rep (v : range code) := Classical.choose v.property
  have hrep (v : range code) : code (rep v) = v.val := Classical.choose_spec v.property
  let S := (Finset.univ : Finset (range code)).image rep
  refine ⟨S, ?_, ?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (range code)).card := Finset.card_image_le
      _ = Fintype.card (range code) := Finset.card_univ
      _ ≤ Fintype.card (Fin (N+1)) := Fintype.card_subtype_le _
      _ = N+1 := Fintype.card_fin _
  · intro t
    let v : range code := ⟨code t, mem_range_self t⟩
    refine ⟨rep v, Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
    have heq : ⌊(N : ℝ) * F (rep v)⌋₊ = ⌊(N : ℝ) * F t⌋₊ :=
      congrArg Fin.val (hrep v)
    have hLow (u : T) : (⌊(N : ℝ) * F u⌋₊ : ℝ) ≤ (N : ℝ) * F u :=
      Nat.floor_le (mul_nonneg hNR.le (hF u).1)
    have hHigh (u : T) : (N : ℝ) * F u < (⌊(N : ℝ) * F u⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hBound : |(N : ℝ) * (F t - F (rep v))| < 1 := by
      rw [abs_lt]
      constructor <;>
        linarith [hLow t, hLow (rep v), hHigh t, hHigh (rep v),
          congrArg (fun n : ℕ => (n : ℝ)) heq]
    rw [abs_mul, abs_of_pos hNR, mul_comm, ← lt_div_iff₀ hNR, one_div] at hBound
    exact hBound

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Squared L² distance between two nested cuts is the difference in their
cumulative squared-mark energies. -/
theorem threshold_nested_score_energy {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {w : Ω → ℝ} (hw : MemLp w 2 Q) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : A ⊆ B) :
    (∫ x, (B.indicator w x - A.indicator w x)^2 ∂Q) =
      (∫ x, B.indicator (fun x => (w x)^2) x ∂Q) -
        (∫ x, A.indicator (fun x => (w x)^2) x ∂Q) := by
  have hfun (x : Ω) : (B.indicator w x - A.indicator w x)^2 =
      B.indicator (fun x => (w x)^2) x - A.indicator (fun x => (w x)^2) x := by
    by_cases h₁ : x ∈ A
    · simp [h₁, hab h₁]
    · by_cases h₂ : x ∈ B <;> simp [h₁, h₂]
  simp_rw [hfun]
  exact integral_sub (hw.integrable_sq.indicator hB) (hw.integrable_sq.indicator hA)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). For any law with finite second moment of the weight, nested scores have
an internal squared-L² cover of relative radius 1/N and at most N+1 centers. -/
theorem threshold_nested_weighted_score_cover {Ω T : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {w : Ω → ℝ} (hw : MemLp w 2 Q)
    (A : T → Set Ω) (hA : ∀ t, MeasurableSet (A t)) (B : Set Ω) (hB : MeasurableSet B)
    (hSub : ∀ t, A t ⊆ B) (hComp : ∀ s t, A s ⊆ A t ∨ A t ⊆ A s)
    (hPositive : 0 < ∫ x, B.indicator (fun x => (w x)^2) x ∂Q)
    {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset T, S.card ≤ N+1 ∧ ∀ t, ∃ u ∈ S,
      (∫ x, ((A t).indicator w x - (A u).indicator w x)^2 ∂Q) <
        (N : ℝ)⁻¹ * ∫ x, B.indicator (fun x => (w x)^2) x ∂Q := by
  let E (t : T) := ∫ x, (A t).indicator (fun x => (w x)^2) x ∂Q
  let G : ℝ := ∫ x, B.indicator (fun x => (w x)^2) x ∂Q
  have hE₀ (t : T) : 0 ≤ E t :=
    integral_nonneg <| indicator_nonneg fun _ _ => sq_nonneg _
  have hE {s t : T} (hst : A s ⊆ A t) : E s ≤ E t := by
    apply integral_mono (hw.integrable_sq.indicator (hA s)) (hw.integrable_sq.indicator (hA t))
    intro x
    by_cases hs : x ∈ A s
    · simp [hs, hst hs]
    · simpa only [indicator_of_notMem hs] using
        (indicator_nonneg (s := A t) (fun _ _ => sq_nonneg _) x)
  have hEG (t : T) : E t ≤ G := by
    apply integral_mono (hw.integrable_sq.indicator (hA t)) (hw.integrable_sq.indicator hB)
    intro x
    by_cases hx : x ∈ A t
    · simp [hx, hSub t hx]
    · simpa only [indicator_of_notMem hx] using
        (indicator_nonneg (s := B) (fun _ _ => sq_nonneg _) x)
  let F (t : T) := E t / G
  have hF (t : T) : F t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hE₀ t) hPositive.le, (div_le_one hPositive).2 (hEG t)⟩
  obtain ⟨S, hS, hCover⟩ := threshold_finite_unit_interval_buckets F hF hN
  refine ⟨S, hS, fun t => ?_⟩
  obtain ⟨u, hu, huv⟩ := hCover t
  refine ⟨u, hu, ?_⟩
  change |E t / G - E u / G| < _ at huv
  rw [← sub_div, abs_div, abs_of_pos hPositive, div_lt_iff₀ hPositive] at huv
  suffices (∫ x, ((A t).indicator w x - (A u).indicator w x)^2 ∂Q) = |E t - E u| by
    rwa [this]
  rcases hComp u t with h | h
  · rw [threshold_nested_score_energy Q hw (hA u) (hA t) h, abs_of_nonneg (sub_nonneg.mpr (hE h))]
  · have hswap (x : Ω) : ((A t).indicator w x - (A u).indicator w x)^2 =
        ((A u).indicator w x - (A t).indicator w x)^2 := by ring
    simp_rw [hswap]
    rw [threshold_nested_score_energy Q hw (hA t) (hA u) h, abs_of_nonpos (sub_nonpos.mpr (hE h))]
    change E u - E t = -(E t - E u)
    ring

private theorem threshold_eLpNorm'_two_eq_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 Q) :
    eLpNorm' f 2 Q = ENNReal.ofReal (Real.sqrt (∫ x, (f x)^2 ∂Q)) := by
  rw [eLpNorm'_eq_lintegral_enorm]
  have heq (x : Ω) : ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((f x)^2) := by
    rw [Real.enorm_eq_ofReal_abs]
    calc
      _ = ENNReal.ofReal (|f x| ^ (2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (p := (2 : ℝ)) (abs_nonneg (f x)) (by norm_num)
      _ = _ := by rw [Real.rpow_two, sq_abs]
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
    one_div]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Direct book-layer all-law covering bound for a nested score class with
a mark in L² under every probability law, as for bounded truncated marks. -/
theorem threshold_nested_weighted_score_all_law_cover {Ω T : Type*} [MeasurableSpace Ω]
    {w : Ω → ℝ} (hw : Measurable w)
    (hw₂ : ∀ Q : ProbabilityMeasure Ω, MemLp w 2 (Q : Measure Ω))
    (A : T → Set Ω) (hA : ∀ t, MeasurableSet (A t)) (B : Set Ω) (hB : MeasurableSet B)
    (hSub : ∀ t, A t ⊆ B) (hComp : ∀ s t, A s ⊆ A t ∨ A t ⊆ A s)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hRadius : (N : ℝ)⁻¹ ≤ ε^2) :
    allProbabilityUniformL2CoveringNumber (range fun t => (A t).indicator w)
      (B.indicator (fun x => |w x|)) ε ≤ ((N+1 : ℕ) : ℕ∞) := by
  classical
  apply iSup_le
  intro Q
  let f (t : T) := (A t).indicator w
  let Φ := B.indicator (fun x => |w x|)
  let μ := (Q : Measure Ω)
  let G := ∫ x, B.indicator (fun x => (w x)^2) x ∂μ
  have hG₀ : 0 ≤ G :=
    integral_nonneg <| indicator_nonneg fun _ _ => sq_nonneg _
  have hAbs : MemLp (fun x => |w x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using (hw₂ Q).norm
  have hΦ₂ : MemLp Φ 2 μ := hAbs.indicator hB
  have hf₂ (t : T) : MemLp (f t) 2 μ := (hw₂ Q).indicator (hA t)
  have hΦSq : (fun x => (Φ x)^2) = B.indicator (fun x => (w x)^2) := by
    funext x
    by_cases hx : x ∈ B <;> simp [Φ, hx]
  have hΦEq : eLpNorm' Φ 2 μ = ENNReal.ofReal (Real.sqrt G) := by
    rw [threshold_eLpNorm'_two_eq_sqrt hΦ₂, hΦSq]
  by_cases hG : G = 0
  · have hΦzero : eLpNorm' (B.indicator (fun x => |w x|)) 2 (Q : Measure Ω) = 0 := by
      change eLpNorm' Φ 2 μ = 0
      rw [hΦEq, hG, Real.sqrt_zero, ENNReal.ofReal_zero]
    rw [allProbabilityNormalizedL2CoveringNumber_of_eLpNorm_eq_zero _ _ _ _ hΦzero]
    exact_mod_cast (Nat.le_add_left 1 N)
  have hGpos : 0 < G := lt_of_le_of_ne hG₀ (Ne.symm hG)
  obtain ⟨S, hS, hCover⟩ := threshold_nested_weighted_score_cover
    μ (hw₂ Q) A hA B hB hSub hComp hGpos hN
  let C := S.image f
  have hΦnonzero : eLpNorm' Φ 2 μ ≠ 0 := by
    rw [hΦEq]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr hGpos)
  rw [allProbabilityNormalizedL2CoveringNumber, ite_eq_right hΦnonzero]
  refine iInf₂_le_of_le C ⟨?_, ?_⟩ ?_
  · intro g hg
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨hw.indicator (hA t), hf₂ t⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, htu⟩ := hCover t
    refine ⟨f u, Finset.mem_image.2 ⟨u, hu, rfl⟩, ?_⟩
    have hfsub : MemLp (f t - f u) 2 μ := (hf₂ t).sub (hf₂ u)
    rw [hΦEq, threshold_eLpNorm'_two_eq_sqrt hfsub, ← ENNReal.ofReal_mul hε.le]
    have hsqrt : 0 < ε * Real.sqrt G := mul_pos hε (Real.sqrt_pos.mpr hGpos)
    apply (ENNReal.ofReal_lt_ofReal_iff hsqrt).2
    rw [Real.sqrt_lt' hsqrt, mul_pow, Real.sq_sqrt hG₀]
    exact htu.trans_le (mul_le_mul_of_nonneg_right hRadius hG₀)
  · exact_mod_cast (Finset.card_image_le.trans hS : C.card ≤ N+1)

private def thresholdEntropyMajorant (ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (Real.log (1 + (2 / ε) ^ 2)))

private theorem threshold_nested_weighted_score_entropy_weight_le {Ω T : Type*} [MeasurableSpace Ω]
    {w : Ω → ℝ} (hw : Measurable w)
    (hw₂ : ∀ Q : ProbabilityMeasure Ω, MemLp w 2 (Q : Measure Ω))
    (A : T → Set Ω) (hA : ∀ t, MeasurableSet (A t)) (B : Set Ω) (hB : MeasurableSet B)
    (hSub : ∀ t, A t ⊆ B) (hComp : ∀ s t, A s ⊆ A t ∨ A t ⊆ A s)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    bookEntropyWeight (allProbabilityUniformL2CoveringNumber (range fun t => (A t).indicator w)
      (B.indicator (fun x => |w x|)) ε) ≤ thresholdEntropyMajorant ε := by
  let y : ℝ := ε⁻¹
  let N : ℕ := ⌈y^2⌉₊
  have hεpos : 0 < ε := hε.1
  have hy : 1 ≤ y := (one_le_inv₀ hεpos).2 hε.2
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.2 (sq_pos_of_pos (zero_lt_one.trans_le hy))
  have hY : y^2 ≤ (N : ℝ) := Nat.le_ceil _
  have hYε : (y^2)⁻¹ = ε^2 := by simp only [y, inv_pow, inv_inv]
  have hCover := threshold_nested_weighted_score_all_law_cover hw hw₂
    A hA B hB hSub hComp hN hεpos
    (calc
      (N : ℝ)⁻¹ ≤ (y^2)⁻¹ := inv_anti₀ (by positivity) hY
      _ = ε^2 := hYε)
  have hPoly : ((N+1 : ℕ) : ℝ) ≤ 1 + (2 / ε)^2 := by
    have hCeil := Nat.ceil_lt_add_one (sq_nonneg y)
    have hy₂ := mul_le_mul hy hy (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hy)
    push_cast
    change (N : ℝ) + 1 ≤ 1 + (2 / ε)^2
    rw [div_eq_mul_inv]
    change (N : ℝ) + 1 ≤ 1 + (2 * y)^2
    nlinarith only [hCeil, hy₂]
  refine (bookEntropyWeight_mono hCover).trans ?_
  rw [bookEntropyWeight_coe]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  exact Real.log_le_log (by positivity) hPoly

private theorem thresholdEntropyMajorant_integral_finite :
    (∫⁻ ε in Ioc (0 : ℝ) 1, thresholdEntropyMajorant ε ∂volume) ≠ ∞ := by
  obtain ⟨K, _, hK⟩ := AsymptoticStatistics.ForMathlib.sqrt_log_pow_ratio_lintegral_le 2 (by norm_num) 2
  have h := hK 1 one_pos
  simp only [mul_one] at h
  exact (h.trans_lt ENNReal.ofReal_lt_top).ne

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The entire unit-radius entropy integral is bounded uniformly over all
measurable nested scores with a bounded mark. -/
theorem threshold_nested_weighted_score_entropy_uniform_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {Ω T : Type*} [MeasurableSpace Ω] {w : Ω → ℝ}, Measurable w →
        (∀ Q : ProbabilityMeasure Ω, MemLp w 2 (Q : Measure Ω)) →
        ∀ (A : T → Set Ω), (∀ t, MeasurableSet (A t)) →
        ∀ (B : Set Ω), MeasurableSet B → (∀ t, A t ⊆ B) →
          (∀ s t, A s ⊆ A t ∨ A t ⊆ A s) →
        bookUniformCoveringEntropyIntegral 1 (range fun t => (A t).indicator w)
          (B.indicator (fun x => |w x|)) ≤ K := by
  refine ⟨_, thresholdEntropyMajorant_integral_finite.lt_top, ?_⟩
  intro Ω T mΩ w hw hw₂ A hA B hB hSub hComp
  apply setLIntegral_mono_ae' measurableSet_Ioc
  exact Eventually.of_forall fun _ hε =>
    threshold_nested_weighted_score_entropy_weight_le hw hw₂ A hA B hB hSub hComp hε

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The all-law covering entropy tends uniformly to zero for row-varying
nested weighted scores as the entropy integration radius shrinks. -/
theorem threshold_nested_weighted_score_entropy_tendsto {Ω T : Type*} [MeasurableSpace Ω]
    (w : ℕ → Ω → ℝ) (hw : ∀ n, Measurable (w n))
    (hw₂ : ∀ n (Q : ProbabilityMeasure Ω), MemLp (w n) 2 (Q : Measure Ω))
    (A : ℕ → T → Set Ω) (hA : ∀ n t, MeasurableSet (A n t))
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hSub : ∀ n t, A n t ⊆ B n) (hComp : ∀ n s t, A n s ⊆ A n t ∨ A n t ⊆ A n s)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto
      (fun n => bookUniformCoveringEntropyIntegral (a n)
        (range fun t => (A n t).indicator (w n)) ((B n).indicator (fun x => |w n x|))) atTop (𝓝 0) := by
  let g := thresholdEntropyMajorant
  have hg : Measurable g := by unfold g thresholdEntropyMajorant; fun_prop
  have hFinite : (∫⁻ ε in Ioc (0 : ℝ) 1, g ε ∂volume) ≠ ∞ :=
    thresholdEntropyMajorant_integral_finite
  have hInt : Tendsto (fun n => ∫⁻ ε in Ioc (0 : ℝ) (a n), g ε ∂volume) atTop (𝓝 0) := by
    have hx : ∀ ε : ℝ, Tendsto (fun n => (Ioc (0 : ℝ) (a n)).indicator g ε) atTop (𝓝 0) := by
      intro ε
      apply tendsto_const_nhds.congr'
      by_cases hp : 0 < ε
      · filter_upwards [ha.eventually (Iio_mem_nhds hp)] with n hn
        exact (indicator_of_notMem (fun h => (not_le_of_gt hn) h.2) g).symm
      · exact Eventually.of_forall fun n =>
          (indicator_of_notMem (fun h => hp h.1) g).symm
    have hLt : ∀ᶠ n in atTop, a n < 1 := ha.eventually (Iio_mem_nhds zero_lt_one)
    have hLimit := tendsto_lintegral_filter_of_dominated_convergence
      (μ := volume) (F := fun n => (Ioc (0 : ℝ) (a n)).indicator g) (f := fun _ => 0)
      ((Ioc (0 : ℝ) 1).indicator g)
      (Eventually.of_forall fun _ => hg.indicator measurableSet_Ioc)
      (hLt.mono fun n hn => Eventually.of_forall fun ε => by
        by_cases he : ε ∈ Ioc (0 : ℝ) (a n)
        · have he' : ε ∈ Ioc (0 : ℝ) 1 := ⟨he.1, he.2.trans hn.le⟩
          simp [he, he']
        · simp [he])
      (by rwa [lintegral_indicator measurableSet_Ioc]) (Eventually.of_forall hx)
    simpa only [lintegral_indicator measurableSet_Ioc, lintegral_zero] using hLimit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInt
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ha.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  apply setLIntegral_mono_ae' measurableSet_Ioc
  refine Eventually.of_forall fun ε hε => threshold_nested_weighted_score_entropy_weight_le
    (hw n) (hw₂ n) (A n) (hA n) (B n) (hB n) (hSub n) (hComp n) ⟨hε.1, hε.2.trans hn.le⟩

end Hansen_METRICS.Ch23
