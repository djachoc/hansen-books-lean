import Hansen_METRICS.Ch16.MixingCovariance
import Hansen_METRICS.Ch16.PartialSumMaximalBound
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.4. The projection of a stationary mixing increment onto a coordinate. -/
def mixingCoordinate {Ω : Type*} {m : ℕ} (u : VectorSeries Ω m) (j : Fin m)
    (t : ℤ) (ω : Ω) : ℝ := u t ω j

/-- ECON Theorem 16.4. The scalar sum of the first n increments following date s. -/
def mixingScalarSum {Ω : Type*} (x : ℤ → Ω → ℝ) (s : ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, x (s + (k : ℤ) + 1) ω

theorem mixingScalarSum_succ_sub {Ω : Type*} (x : ℤ → Ω → ℝ) (s : ℤ) (k : ℕ) (ω : Ω) :
    mixingScalarSum x s (k+1) ω - mixingScalarSum x s k ω = x (s + (k : ℤ) + 1) ω := by
  simp only [mixingScalarSum, Finset.sum_range_succ, add_sub_cancel_left]

theorem mixingScalarSum_split {Ω : Type*} (x : ℤ → Ω → ℝ) (s : ℤ) (a b : ℕ) (ω : Ω) :
    mixingScalarSum x s (a+b) ω = mixingScalarSum x s a ω + mixingScalarSum x (s+a) b ω := by
  rw [mixingScalarSum, Finset.sum_range_add]
  congr 1
  unfold mixingScalarSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

/-- ECON Theorem 16.4. A coordinate has the required common Lp law and zero mean. -/
theorem mixingCoordinate_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) :
    ∀ t, MemLp (mixingCoordinate u j t) (ENNReal.ofReal r) P ∧
      (∫ ω, mixingCoordinate u j t ω ∂P) = 0 ∧
      IdentDistrib (mixingCoordinate u j t) (mixingCoordinate u j 0) P P := by
  intro t
  let L := EuclideanSpace.proj (𝕜 := ℝ) j
  have hL : MemLp (u t) (ENNReal.ofReal r) P := by
    have hp : 0 < r := by linarith [h.order]
    apply (integrable_norm_rpow_iff (h.measurable t).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp.le] using h.moments t
  refine ⟨L.comp_memLp' hL,?_,?_⟩
  · have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [h.order])
    change (∫ ω, L (u t ω) ∂P) = 0
    rw [L.integral_comp_comm (hL.integrable h₁), h.centered, map_zero]
  · exact (Ch14.strictlyStationary_identDistrib h.measurable
      (stationaryMixingIncrements_strictlyStationary h) t).comp L.continuous.measurable

/-- ECON Theorem 16.4. Finite running excesses are measurable. -/
theorem runningPositive_measurable {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ → Ω → ℝ} {a : ℝ} (n : ℕ) (hS : ∀ j ≤ n, Measurable (S j)) :
    Measurable (fun ω => runningPositive (fun j => S j ω) a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih (fun j hj => hS j (hj.trans (Nat.le_succ _)))).max
      ((hS _ le_rfl).sub_const a)

theorem runningPositive_mono_time (f : ℕ → ℝ) (a : ℝ) :
    Monotone (runningPositive f a) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem runningPositive_nonnegative (f : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    0 ≤ runningPositive f a n :=
  runningPositive_mono_time f a (Nat.zero_le n)

/-- ECON Theorem 16.4. Taking a finite running excess preserves Lp membership. -/
theorem memLp_runningPositive {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℕ → Ω → ℝ} {p : ℝ≥0∞} [IsFiniteMeasure P]
    (hS : ∀ j, MemLp (S j) p P) (a : ℝ) (n : ℕ) :
    MemLp (fun ω => runningPositive (fun j => S j ω) a n) p P := by
  induction n with
  | zero => exact memLp_const 0
  | succ n ih =>
    let f := fun ω => runningPositive (fun j => S j ω) a n
    let g := fun ω => S (n+1) ω - a
    have hg : MemLp g p P := (hS (n+1)).sub (memLp_const a)
    change MemLp (fun ω => max (f ω) (g ω)) p P
    apply (ih.norm.add hg.norm).mono'
      ((continuous_fst.max continuous_snd).comp_aestronglyMeasurable
        (ih.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg
      ((runningPositive_nonnegative (fun j => S j ω) a n).trans (le_max_left _ _))]
    exact max_le
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

private theorem integral_square_le_of_lpBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ} {p : ℝ≥0∞}
    (hp : (2 : ℝ≥0∞) ≤ p) (hF : MemLp F p P) {K : ℝ} (_hK : 0 ≤ K)
    (hNorm : lpNorm F p P ≤ K) :
    (∫ ω, (F ω)^2 ∂P) ≤ K^2 := by
  have hF2 := hF.mono_exponent hp
  have hNorm2 : lpNorm F 2 P ≤ lpNorm F p P := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hh : lpNorm F 2 P = Real.sqrt (∫ ω, (F ω)^2 ∂P) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hF2.aestronglyMeasurable]
    norm_num [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (F ω)), ← hh]
  exact pow_le_pow_left₀ lpNorm_nonneg (hNorm2.trans hNorm) 2

set_option maxHeartbeats 1250000 in
/-- ECON Theorem 16.4. Davydov's covariance inequality applied to the
predictable multipliers controls the expected square of the running excess.
Only the Lp norms on events where the threshold has been crossed enter the bound. -/
theorem mixing_runningPositive_secondMoment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (b : ℝ)
    (X : ℤ → Ω → ℝ) (hX : X = b • mixingCoordinate u j)
    (s : ℤ) (n : ℕ) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hLocal : ∀ k < n, lpNorm ({ω | 0 < runningPositive (fun l => mixingScalarSum X s l ω) a
      (k+1)}.indicator (X (s+(k : ℤ)+1))) (ENNReal.ofReal r) P ≤ K) :
    (∫ ω, (runningPositive (fun l => mixingScalarSum X s l ω) a n)^2 ∂P) ≤
      (n : ℝ) * (4*K^2 + 64*K*lpNorm (X 0) (ENNReal.ofReal r) P *
        ∑' l : ℕ, (Ch14.alphaMix P u l) ^ (1 - 2/r)) := by
  let p := ENNReal.ofReal r
  let hA (l : ℕ) := (Ch14.alphaMix P u l) ^ (1-2/r)
  have hAm : Summable hA := by
    simpa only [hA, stationaryMixingIncrements_alphaMix_eq h] using h.mixing
  have hAn (l : ℕ) : 0 ≤ hA l := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  let C := lpNorm (X 0) p P
  have hC : 0 ≤ C := lpNorm_nonneg
  let S := mixingScalarSum X s
  let M (l : ℕ) (ω : Ω) := runningPositive (fun k => S k ω) a l
  let D (l : ℕ) (ω : Ω) := 2 * max 0 (S l ω - a) - M l ω
  let A (k : ℕ) := {ω | 0 < M (k+1) ω}
  let Z (k : ℕ) := X (s+(k : ℤ)+1)
  let H (k : ℕ) := (A k).indicator (Z k)
  let F (k : ℕ) (ω : Ω) := D (k+1) ω - D k ω
  have hInfo (t : ℤ) : MemLp (X t) p P ∧ (∫ ω, X t ω ∂P) = 0 ∧
      IdentDistrib (X t) (X 0) P P := by
    rw [hX]
    obtain ⟨ht,hm,hl⟩ := mixingCoordinate_moments h j t
    refine ⟨ht.const_smul b, ?_, hl.comp (measurable_const_smul b)⟩
    change (∫ ω, b * mixingCoordinate u j t ω ∂P) = 0
    rw [integral_const_mul, hm, mul_zero]
  have hp2 : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le
  have hXnorm (t : ℤ) : lpNorm (X t) p P = C :=
    congrArg ENNReal.toReal ((hInfo t).2.2.eLpNorm_eq p)
  have hXp (t : ℤ) : MemLp (X t) p P := (hInfo t).1
  have hS (k : ℕ) : MemLp (S k) p P := memLp_finsetSum _ fun i _ => hXp _
  have hM (k : ℕ) : MemLp (M k) p P := memLp_runningPositive hS a k
  have hSmeas (k l : ℕ) (hk : l ≤ k+1) :
      Measurable[Ch14.pastSigma u (s+(k : ℤ)+1)] (S l) := by
    let _ : MeasurableSpace Ω := Ch14.pastSigma u (s+(k : ℤ)+1)
    apply Finset.measurable_fun_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hX]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).comp
      (Ch14.pastSigma_measurable (Y := u) (by omega))).const_mul b
  have hMp (k l : ℕ) (hl : l ≤ k+1) :
      Measurable[Ch14.pastSigma u (s+(k : ℤ)+1)] (M l) :=
    @runningPositive_measurable Ω (Ch14.pastSigma u (s+(k : ℤ)+1)) S a l
      (fun i hi => hSmeas k i (hi.trans hl))
  have hAp (k : ℕ) : MeasurableSet[Ch14.pastSigma u (s+(k : ℤ)+1)] (A k) :=
    measurableSet_lt measurable_const (hMp k _ le_rfl)
  have hAm' (k : ℕ) : MeasurableSet (A k) :=
    (Ch14.pastSigma_le h.measurable _ _ (hAp k))
  have hFpast (k : ℕ) : Measurable[Ch14.pastSigma u (s+(k : ℤ)+1)] (F k) := by
    let _ : MeasurableSpace Ω := Ch14.pastSigma u (s+(k : ℤ)+1)
    have hh (l : ℕ) (hl : l ≤ k+1) : Measurable (D l) :=
      ((measurable_const.max ((hSmeas k l hl).sub_const a)).const_mul 2).sub (hMp k l hl)
    exact (hh _ le_rfl).sub (hh _ (Nat.le_succ _))
  have hFmeas (k : ℕ) : Measurable (F k) :=
    (hFpast k).mono (Ch14.pastSigma_le h.measurable _) le_rfl
  have hH (k : ℕ) : MemLp (H k) p P := (hXp _).indicator (hAm' k)
  have hFbound (k : ℕ) (ω : Ω) : ‖F k ω‖ ≤ (2 : ℝ) * ‖H k ω‖ := by
    have hb := (partialSum_oneSided_maximal_bound (fun l => S l ω)
      (by simp [S, mixingScalarSum]) ha).2 k
    change |F k ω| ≤ (if 0 < M (k+1) ω then 2 * |S (k+1) ω - S k ω| else 0) at hb
    rw [mixingScalarSum_succ_sub] at hb
    by_cases hω : 0 < M (k+1) ω
    · have hAω : ω ∈ A k := hω
      rw [ite_eq_left hω] at hb
      simpa only [H, Z, indicator_of_mem hAω, Real.norm_eq_abs] using hb
    · have hAω : ω ∉ A k := hω
      rw [ite_eq_right hω] at hb
      simpa only [H, indicator_of_notMem hAω, norm_zero, mul_zero, Real.norm_eq_abs] using hb
  have hF (k : ℕ) : MemLp (F k) p P :=
    ((hH k).norm.const_smul (2 : ℝ)).mono' (hFmeas k).aestronglyMeasurable
      (Eventually.of_forall (hFbound k))
  have hFlt (k : ℕ) (hk : k < n) : lpNorm (F k) p P ≤ 2*K := by
    apply (lpNorm_mono_real ((hH k).norm.const_smul (2 : ℝ)) (hFbound k)).trans
    rw [lpNorm_const_smul, lpNorm_norm (hH k).aestronglyMeasurable]
    simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
      mul_le_mul_of_nonneg_left (hLocal k hk) (by norm_num : (0 : ℝ) ≤ 2)
  have hCov (k l : ℕ) (hk : k < n) :
      (∫ ω, F k ω * Z (k+1+l) ω ∂P) ≤ 16*K*C*hA (l+1) := by
    let t : ℤ := s + ((k+1+l : ℕ) : ℤ) + 1
    have ht : t-((l+1 : ℕ) : ℤ) = s+(k : ℤ)+1 := by dsimp [t]; omega
    have hG : Measurable[Ch14.pastSigma u (t-((l+1 : ℕ) : ℤ))] (F k) := ht ▸ hFpast k
    have hJ : Measurable[Ch14.futureSigma u t] (X t) := by
      let _ : MeasurableSpace Ω := Ch14.futureSigma u t
      rw [hX]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (Ch14.futureSigma_measurable (Y := u) le_rfl)).const_mul b
    have hr : 0 < r := by linarith [h.order]
    have hr' : r⁻¹ + r⁻¹ < 1 := by
      linarith only [(div_lt_one hr).mpr h.order, show r⁻¹ + r⁻¹ = 2/r by ring]
    have hb := Ch14.abs_covariance_le_alphaMix h.measurable hG hJ (by linarith [h.order])
      (by linarith [h.order]) hr' (hF k) (hXp t)
    rw [covariance_eq_sub ((hF k).mono_exponent hp2) ((hXp t).mono_exponent hp2),
      (hInfo t).2.1, mul_zero, sub_zero, hXnorm,
      show 1-r⁻¹-r⁻¹ = 1-2/r by ring] at hb
    change (∫ ω, F k ω * X t ω ∂P) ≤ _
    refine ((le_abs_self _).trans hb).trans ?_
    change 8 * lpNorm (F k) p P * C * hA (l+1) ≤ _
    calc
      _ ≤ 8 * (2*K) * C * hA (l+1) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hFlt k hk) (by norm_num)) hC)
        (hAn (l+1))
      _ = _ := by ring
  have hMixSum (k : ℕ) (hk : k < n) :
      (∫ ω, F k ω * (S n ω - S (k+1) ω) ∂P) ≤
        16*K*C*(∑' l : ℕ, hA l) := by
    have hs (ω : Ω) : S n ω - S (k+1) ω =
        ∑ l ∈ Finset.range (n-(k+1)), Z (k+1+l) ω := by
      have hsplit := mixingScalarSum_split X s (k+1) (n-(k+1)) ω
      rw [Nat.add_sub_of_le (by omega)] at hsplit
      change S n ω = S (k+1) ω + _ at hsplit
      rw [hsplit, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun l _ => ?_
      change X (s+((k+1 : ℕ) : ℤ)+(l : ℤ)+1) ω = X (s+((k+1+l : ℕ) : ℤ)+1) ω
      congr 2
      omega
    simp_rw [hs, Finset.mul_sum]
    have hi (l : ℕ) : Integrable (fun ω => F k ω * Z (k+1+l) ω) P :=
      ((hF k).mono_exponent hp2).integrable_mul ((hXp _).mono_exponent hp2)
    rw [integral_finsetSum _ (fun l _ => hi l)]
    calc
      _ ≤ ∑ l ∈ Finset.range (n-(k+1)), 16*K*C*hA (l+1) :=
        Finset.sum_le_sum fun l _ => hCov k l hk
      _ ≤ 16*K*C*(∑' l : ℕ, hA l) := by
        rw [← Finset.mul_sum]
        have hh := hAm.sum_le_tsum (Finset.range (n-(k+1)+1)) (fun l _ => hAn l)
        rw [Finset.sum_range_succ'] at hh
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hh, hAn 0]
  have hSquares (k : ℕ) (hk : k < n) : (∫ ω, (H k ω)^2 ∂P) ≤ K^2 :=
    integral_square_le_of_lpBound hp2 (hH k) hK (hLocal k hk)
  have hPt (ω : Ω) : (M n ω)^2 ≤
      4*(∑ k ∈ Finset.range n, F k ω * (S n ω - S (k+1) ω)) +
      4*(∑ k ∈ Finset.range n, (H k ω)^2) := by
    have hp := (partialSum_oneSided_maximal_bound (fun l => S l ω)
      (by simp [S, mixingScalarSum]) ha).1 n
    have he (k : ℕ) : (if 0 < M (k+1) ω then (S (k+1) ω - S k ω)^2 else 0) =
        (H k ω)^2 := by
      rw [mixingScalarSum_succ_sub]
      by_cases hw : ω ∈ A k <;> simp [H, Z, A] at hw ⊢ <;> simp [hw]
    change (M n ω)^2 ≤ 4 * (∑ k ∈ Finset.range n, F k ω * (S n ω - S (k+1) ω)) +
      4 * (∑ k ∈ Finset.range n, if 0 < M (k+1) ω then (S (k+1) ω - S k ω)^2 else 0) at hp
    simp_rw [he] at hp
    exact hp
  have hInt (k : ℕ) : Integrable (fun ω => F k ω * (S n ω - S (k+1) ω)) P :=
    ((hF k).mono_exponent hp2).integrable_mul
      (((hS n).sub (hS (k+1))).mono_exponent hp2)
  have hSqInt (k : ℕ) : Integrable (fun ω => (H k ω)^2) P :=
    ((hH k).mono_exponent hp2).integrable_sq
  have hI := integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (M n ω))
    ((integrable_finsetSum _ fun k _ => hInt k).const_mul 4 |>.add
      ((integrable_finsetSum _ fun k _ => hSqInt k).const_mul 4))
    (Eventually.of_forall hPt)
  change (∫ ω, (M n ω)^2 ∂P) ≤ (∫ ω,
    4*(∑ k ∈ Finset.range n, F k ω * (S n ω - S (k+1) ω)) +
    4*(∑ k ∈ Finset.range n, (H k ω)^2) ∂P) at hI
  rw [integral_add ((integrable_finsetSum _ fun k _ => hInt k).const_mul 4)
      ((integrable_finsetSum _ fun k _ => hSqInt k).const_mul 4), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun k _ => hInt k), integral_finsetSum _ (fun k _ => hSqInt k)] at hI
  refine hI.trans ?_
  calc
    _ ≤ 4*(∑ _k ∈ Finset.range n, 16*K*C*(∑' l : ℕ, hA l)) +
        4*(∑ _k ∈ Finset.range n, K^2) := by
      gcongr
      · exact hMixSum _ (Finset.mem_range.mp ‹_›)
      · exact hSquares _ (Finset.mem_range.mp ‹_›)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, C, p, hA]; ring

end Hansen_METRICS.Ch16


