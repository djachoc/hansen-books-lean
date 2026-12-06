import Hansen_METRICS.Ch16.MixingMaximalMoment
import Hansen_METRICS.Ch16.MartingaleGridTightness
import StatLean.AsymptoticStatistics.EmpiricalProcess.UniformRandomFunctions

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

private theorem mixing_markov_square {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hI : Integrable (fun ω => (f ω)^2) P) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, (f ω)^2 ∂P) / a^2) := by
  let A := {ω | a ≤ f ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have he (ω : Ω) : A.indicator (fun _ => a^2) ω ≤ (f ω)^2 := by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      exact pow_le_pow_left₀ ha.le hω 2
    · rw [indicator_of_notMem hω]
      exact sq_nonneg _
  have h := integral_mono ((integrable_const (a^2)).indicator hA) hI he
  rw [integral_indicator hA, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr h

private theorem le_runningPositive_of_excess (f : ℕ → ℝ) (a : ℝ) (hf : f 0 = 0)
    {j n : ℕ} (hj : j ≤ n) (ha : 0 ≤ a) :
    f j - a ≤ runningPositive f a n := by
  apply le_trans _ (runningPositive_mono_time f a hj)
  cases j with
  | zero => simpa [runningPositive, hf] using ha
  | succ j => exact le_max_right _ _

private theorem runningPositive_pos_implies_excess (f : ℕ → ℝ) (a : ℝ) {n : ℕ}
    (h : 0 < runningPositive f a n) : ∃ j ≤ n, a < f j := by
  induction n with
  | zero => simp [runningPositive] at h
  | succ n ih =>
    change 0 < max (runningPositive f a n) (f (n+1)-a) at h
    rcases lt_max_iff.mp h with hl | hr
    · obtain ⟨j,hj,hj'⟩ := ih hl
      exact ⟨j,hj.trans (Nat.le_succ _),hj'⟩
    · exact ⟨n+1,le_rfl,sub_pos.mp hr⟩

private theorem mixing_upperMax_regular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hXm : ∀ t, Measurable (X t)) (s : ℤ) (a : ℝ) (n : ℕ) :
    Measurable (fun ω => runningPositive (fun k => mixingScalarSum X s k ω) a n) ∧
      Integrable (fun ω => (runningPositive (fun k => mixingScalarSum X s k ω) a n)^2) P := by
  have hm (k : ℕ) : Measurable (mixingScalarSum X s k) :=
    Finset.measurable_fun_sum _ fun _ _ => hXm _
  have hL (k : ℕ) : MemLp (mixingScalarSum X s k) 2 P :=
    memLp_finsetSum _ fun _ _ => hX _
  exact ⟨runningPositive_measurable n (fun k _ => hm k),
    (memLp_runningPositive hL a n).integrable_sq⟩

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 16.4. The one-sided excess has arbitrarily small second
moment per observation, uniformly over starting dates once the threshold
is a sufficiently large multiple of the square root of the block size. -/
theorem mixing_runningPositive_tailMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (b : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ L > 0, ∀ (s : ℤ) (n : ℕ) (a : ℝ), L * Real.sqrt n ≤ a →
      (∫ ω, (runningPositive (fun k => mixingScalarSum (b • mixingCoordinate u j) s k ω) a n)^2 ∂P)
        ≤ κ * (n : ℝ) := by
  let p := ENNReal.ofReal r
  let X := b • mixingCoordinate u j
  let f (l : ℕ) := (Ch14.alphaMix P u l) ^ (1-2/r)
  let A := ∑' l, f l
  let C := lpNorm (X 0) p P
  have hC : 0 ≤ C := lpNorm_nonneg
  have hf (l : ℕ) : 0 ≤ f l := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hA : 0 ≤ A := tsum_nonneg hf
  have hp2 : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le
  have hp1 : (1 : ℝ≥0∞) ≤ p := one_le_two.trans hp2
  have hp : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hXr (t : ℤ) : MemLp (X t) p P := (mixingCoordinate_moments h j t).1.const_smul b
  have hXm (t : ℤ) : Measurable (X t) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).comp (h.measurable t)).const_mul b
  have hXlaw (t : ℤ) : IdentDistrib (X t) (X 0) P P :=
    (mixingCoordinate_moments h j t).2.2.comp (measurable_const_smul b)
  have hExt {B : Set Ω} (t : ℤ) (_hB : MeasurableSet B) :
      lpNorm (B.indicator (X t)) p P ≤ C := by
    have hh := lpNorm_mono_real (f := B.indicator (X t)) (hXr t).norm (fun ω => by
      by_cases hw : ω ∈ B <;> simp [hw])
    rw [lpNorm_norm (hXr t).aestronglyMeasurable] at hh
    exact hh.trans_eq (congrArg ENNReal.toReal ((hXlaw t).eLpNorm_eq p))
  let G := 4*C^2 + 64*C*C*A
  have hG : 0 ≤ G := by positivity
  have hb0 (s : ℤ) (n : ℕ) :
      (∫ ω, (runningPositive (fun k => mixingScalarSum X s k ω) 0 n)^2 ∂P) ≤ (n : ℝ)*G := by
    apply mixing_runningPositive_secondMoment h j b X rfl s n le_rfl hC
    intro k _
    apply hExt
    exact measurableSet_lt measurable_const (mixing_upperMax_regular
      (fun t => (hXr t).mono_exponent hp2) hXm s 0 (k+1)).1
  let K := min 1 (κ/(4+64*C*A))
  have hK : 0 < K := lt_min zero_lt_one (div_pos hκ (by positivity))
  have hKlim : 4*K^2 + 64*K*C*A ≤ κ := by
    have h1 : K ≤ 1 := min_le_left _ _
    have h2 : K ≤ κ/(4+64*C*A) := min_le_right _ _
    have h3 := (le_div_iff₀ (by positivity : 0 < 4+64*C*A)).mp h2
    calc
      _ ≤ 4*K + 64*K*C*A := by
        have hk' := mul_le_mul_of_nonneg_left h1 hK.le
        nlinarith only [hk']
      _ = K*(4+64*C*A) := by ring
      _ ≤ _ := h3
  have hUI := (MemLp.uniformIntegrable_of_identDistrib (j := 0) hp1 hp (hXr 0) hXlaw).1
  obtain ⟨δ,hδ,hδnorm⟩ := (unifIntegrable_iff.mp hUI) (ENNReal.ofReal K)
    (ENNReal.ofReal_pos.mpr hK)
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hdFin : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hdR : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hdFin
  let L := Real.sqrt (G/d.toReal + 1)
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hLsq : L^2 = G/d.toReal + 1 := Real.sq_sqrt (by positivity)
  refine ⟨L,hL,fun s n a ha => ?_⟩
  have ha0 : 0 ≤ a := (mul_nonneg hL.le (Real.sqrt_nonneg _)).trans ha
  by_cases hn : n = 0
  · simp [hn, runningPositive]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ha' : 0 < a := (mul_pos hL (Real.sqrt_pos.mpr hn')).trans_le ha
  have ha2 : G*(n : ℝ) ≤ d.toReal*a^2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hL.le (Real.sqrt_nonneg _)) ha 2
    rw [mul_pow, hLsq, Real.sq_sqrt hn'.le] at hsq
    have hh := mul_le_mul_of_nonneg_left hsq hdR.le
    rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hdR.ne', mul_one, add_mul] at hh
    nlinarith only [hh, mul_nonneg hdR.le hn'.le]
  have hMax := mixing_upperMax_regular (fun t => (hXr t).mono_exponent hp2) hXm s 0 n
  have hMark := mixing_markov_square hMax.1 hMax.2 ha'
  have hCloud (k : ℕ) (hk : k < n) :
      P {ω | 0 < runningPositive (fun l => mixingScalarSum X s l ω) a (k+1)} ≤ d := by
    apply (measure_mono (t := {ω | a ≤ runningPositive (fun l => mixingScalarSum X s l ω) 0 n}) ?_).trans
    · refine hMark.trans ?_
      rw [← ENNReal.ofReal_toReal hdFin]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (sq_pos_of_pos ha')).mpr
      exact (hb0 s n).trans (by simpa only [G, mul_comm (n : ℝ)] using ha2)
    · intro ω hω
      let S l := mixingScalarSum X s l ω
      obtain ⟨k',hk',hk''⟩ := runningPositive_pos_implies_excess S a hω
      have hb := le_runningPositive_of_excess S 0 (by simp [S, mixingScalarSum])
        (show k' ≤ n by omega) le_rfl
      rw [sub_zero] at hb
      exact hk''.le.trans hb
  have hB := mixing_runningPositive_secondMoment h j b X rfl s n ha0 hK.le (K := K)
    (fun k hk => by
      let B := {ω | 0 < runningPositive (fun l => mixingScalarSum X s l ω) a (k+1)}
      let t : ℤ := s + (k : ℤ) + 1
      have hB : MeasurableSet B := measurableSet_lt measurable_const
        (mixing_upperMax_regular (fun x => (hXr x).mono_exponent hp2) hXm s a (k+1)).1
      change lpNorm (B.indicator (X t)) p P ≤ K
      rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hB]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hδnorm t B ((hCloud k hk).trans (min_le_left _ _)))).trans_eq (ENNReal.toReal_ofReal hK.le))
  exact hB.trans (by rw [mul_comm κ]; exact mul_le_mul_of_nonneg_left hKlim hn'.le)

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.4. Absolute partial-sum maxima have small scaled tail mass
uniformly over all starting dates. -/
theorem mixing_scalar_block_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) {κ : ℝ} (hκ : 0 < κ) :
    ∃ L > 0, ∀ (s : ℤ) (n : ℕ) (a : ℝ), 0 < a → L * Real.sqrt n ≤ a/2 →
      P {ω | ∃ k ≤ n, a ≤ |mixingScalarSum (mixingCoordinate u j) s k ω|} ≤
        ENNReal.ofReal (2*κ*(n : ℝ)/(a/2)^2) := by
  let x := mixingCoordinate u j
  obtain ⟨L₁,hL₁,h₁⟩ := mixing_runningPositive_tailMoment h j 1 hκ
  obtain ⟨L₂,hL₂,h₂⟩ := mixing_runningPositive_tailMoment h j (-1) hκ
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),fun s n a ha hL => ?_⟩
  let c := a/2
  have hc : 0 < c := by positivity
  have hx (t : ℤ) : MemLp (x t) 2 P := (mixingCoordinate_moments h j t).1.mono_exponent
    (by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le)
  have hxm (t : ℤ) : Measurable (x t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (h.measurable t)
  let A1 := {ω | c ≤ runningPositive (fun k => mixingScalarSum x s k ω) c n}
  let A2 := {ω | c ≤ runningPositive (fun k => mixingScalarSum (-x) s k ω) c n}
  have hB1 : P A1 ≤ ENNReal.ofReal (κ*(n : ℝ)/c^2) := by
    have hm := mixing_upperMax_regular hx hxm s c n
    refine (mixing_markov_square hm.1 hm.2 hc).trans (ENNReal.ofReal_le_ofReal ?_)
    have ht := h₁ s n c ((mul_le_mul_of_nonneg_right (le_max_left L₁ L₂)
      (Real.sqrt_nonneg _)).trans hL)
    simpa only [x, one_smul] using div_le_div_of_nonneg_right ht (sq_nonneg c)
  have hB2 : P A2 ≤ ENNReal.ofReal (κ*(n : ℝ)/c^2) := by
    have hm := mixing_upperMax_regular (X := -x) (fun t => (hx t).neg) (fun t => (hxm t).neg) s c n
    refine (mixing_markov_square hm.1 hm.2 hc).trans (ENNReal.ofReal_le_ofReal ?_)
    have ht := h₂ s n c ((mul_le_mul_of_nonneg_right (le_max_right L₁ L₂)
      (Real.sqrt_nonneg _)).trans hL)
    simpa only [x, neg_one_smul] using div_le_div_of_nonneg_right ht (sq_nonneg c)
  have hSub : {ω | ∃ k ≤ n, a ≤ |mixingScalarSum x s k ω|} ⊆ A1 ∪ A2 := by
    rintro ω ⟨k,hk,hw⟩
    rcases abs_cases (mixingScalarSum x s k ω) with ⟨h,_⟩ | ⟨h,_⟩
    · left
      have hb := le_runningPositive_of_excess (fun l => mixingScalarSum x s l ω) c
        (by simp [mixingScalarSum]) hk hc.le
      rw [h] at hw
      exact (show c ≤ mixingScalarSum x s k ω-c by dsimp [c]; linarith).trans hb
    · right
      have hb := le_runningPositive_of_excess (fun l => mixingScalarSum (-x) s l ω) c
        (by simp [mixingScalarSum]) hk hc.le
      rw [h] at hw
      have hn : mixingScalarSum (-x) s k ω = -mixingScalarSum x s k ω := by
        simp only [mixingScalarSum, Pi.neg_apply, Finset.sum_neg_distrib]
      rw [← hn] at hw
      exact (show c ≤ mixingScalarSum (-x) s k ω-c by dsimp [c]; linarith).trans hb
  calc
    _ ≤ P (A1 ∪ A2) := measure_mono hSub
    _ ≤ P A1 + P A2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (κ*(n : ℝ)/c^2) + ENNReal.ofReal (κ*(n : ℝ)/c^2) :=
      add_le_add hB1 hB2
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem mixing_block_window_length {n K : ℕ} (hK : 0 < K) (hn : K ≤ n) :
    ((2*(n/K+1) : ℕ) : ℝ) ≤ 4*(n : ℝ)/(K : ℝ) := by
  have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hD : ((n/K : ℕ) : ℝ) ≤ (n : ℝ)/(K : ℝ) :=
    (le_div_iff₀ hKR).mpr (by exact_mod_cast Nat.div_mul_le_self n K)
  have h₁ : 1 ≤ (n : ℝ)/(K : ℝ) := (le_div_iff₀ hKR).mpr (by rw [one_mul]; exact_mod_cast hn)
  push_cast
  rw [mul_div_assoc]
  linarith only [hD,h₁]

set_option maxHeartbeats 1400000 in
private theorem mixing_scalar_grid_equicontinuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ K₀ > 0, ∀ (K : ℕ), K ≥ K₀ → ∀ (n : ℕ), n ≥ K →
      P {ω | ∃ s t : UnitTime, dist s t < (K : ℝ)⁻¹ ∧
        ε < |scalarGridWalk (fun i => mixingCoordinate u j ((i : ℤ)+1)) n ω s -
             scalarGridWalk (fun i => mixingCoordinate u j ((i : ℤ)+1)) n ω t|}
        ≤ ENNReal.ofReal η := by
  let κ := η*ε^2/128
  have hκ : 0 < κ := by positivity
  obtain ⟨L,hL,hT⟩ := mixing_scalar_block_tail h j hκ
  obtain ⟨K₀,hK₀⟩ := exists_nat_gt (64*L^2/ε^2+1)
  have hKz : 0 < K₀ := Nat.cast_pos.mp ((by positivity : 0 < 64*L^2/ε^2+1).trans hK₀)
  refine ⟨K₀,hKz,fun K hK n hn => ?_⟩
  let m₀ := 2*(n/K+1)
  let a := ε * Real.sqrt n / 2
  let ξ (i : ℕ) := mixingCoordinate u j ((i : ℤ)+1)
  have hK' : 0 < K := hKz.trans_le hK
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (hK'.trans_le hn)
  have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK'
  have ha : 0 < a := by positivity
  have hlen : (m₀ : ℝ) ≤ 4*(n : ℝ)/(K : ℝ) := mixing_block_window_length hK' hn
  have hA : (a/2)^2 = ε^2*(n : ℝ)/16 := by
    dsimp [a]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hnR.le]
    ring
  have hLbound : L * Real.sqrt m₀ ≤ a/2 := by
    have hK'' : 64*L^2/ε^2 ≤ (K : ℝ) :=
      (by linarith only [hK₀] : 64*L^2/ε^2 ≤ (K₀ : ℝ)).trans (by exact_mod_cast hK)
    have he := (div_le_iff₀ (sq_pos_of_pos hε)).mp hK''
    have he' : L^2*(4*(n : ℝ)/(K : ℝ)) ≤ ε^2*(n : ℝ)/16 := by
      apply (le_div_iff₀ (by norm_num : 0 < (16 : ℝ))).mpr
      rw [show L^2*(4*(n : ℝ)/(K : ℝ))*16 = (64*L^2)*(n : ℝ)/(K : ℝ) by ring]
      apply (div_le_iff₀ hKR).mpr
      nlinarith only [mul_le_mul_of_nonneg_right he hnR.le]
    have hh := (mul_le_mul_of_nonneg_left hlen (sq_nonneg L)).trans he'
    rw [← hA, ← Real.sq_sqrt (Nat.cast_nonneg m₀), ← mul_pow] at hh
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hh
  let E (l : Fin K) := {ω | ∃ k ≤ m₀, a ≤
    |∑ i ∈ Finset.range k, ξ (l.val*(n/K+1)+i) ω|}
  have hcover := scalarGrid_oscillation_subset_block_maxima ξ hε hK' hn
  have hEach (l : Fin K) : P (E l) ≤ ENNReal.ofReal (η/(K : ℝ)) := by
    have heq (k : ℕ) (ω : Ω) :
        (∑ i ∈ Finset.range k, ξ (l.val*(n/K+1)+i) ω) =
          mixingScalarSum (mixingCoordinate u j) (↑(l.val*(n/K+1)) : ℤ) k ω := by
      unfold mixingScalarSum
      apply Finset.sum_congr rfl
      intro i _
      simp only [ξ, Nat.cast_add]
    simp_rw [E, heq]
    refine (hT _ m₀ a ha hLbound).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hA]
    calc
      _ ≤ 2*κ*(4*(n : ℝ)/(K : ℝ))/(ε^2*(n : ℝ)/16) := by gcongr
      _ = _ := by dsimp [κ]; field_simp [hε.ne',hnR.ne',hKR.ne']; norm_num
  calc
    _ ≤ P (⋃ l, E l) := measure_mono hcover
    _ ≤ ∑ l : Fin K, P (E l) := by simpa only [tsum_fintype] using measure_iUnion_le E
    _ ≤ ∑ _l : Fin K, ENNReal.ofReal (η/(K : ℝ)) := Finset.sum_le_sum fun l _ => hEach l
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      congr 1
      exact mul_div_cancel₀ _ hKR.ne'

set_option maxHeartbeats 1400000 in
/-- ECON Theorem 16.4. The normalized step path of stationary mixing increments is
stochastically equicontinuous in the uniform grid metric. -/
theorem mixing_path_equicontinuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ limsup (fun n => P.outerMeasureStar
      {ω | ∃ s t : UnitTime, dist s t < δ ∧ ∃ j : Fin m,
        ε < |normalizedPartialSumPath u n ω (s,j) - normalizedPartialSumPath u n ω (t,j)|})
      atTop ≤ ENNReal.ofReal η := by
  let η₀ := η/((m : ℝ)+1)
  have hη₀ : 0 < η₀ := by positivity
  choose K₀ hK₀ hE using fun j : Fin m => mixing_scalar_grid_equicontinuous h j hε hη₀
  let K : ℕ := Finset.univ.sup K₀ + 1
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨(K : ℝ)⁻¹,inv_pos.mpr hK,?_⟩
  apply limsup_le_of_le isCobounded_le_of_bot
  filter_upwards [eventually_ge_atTop K] with n hn
  let ξ (j : Fin m) (i : ℕ) := mixingCoordinate u j ((i : ℤ)+1)
  let A (j : Fin m) := {ω | ∃ s t : UnitTime, dist s t < (K : ℝ)⁻¹ ∧
    ε < |scalarGridWalk (ξ j) n ω s - scalarGridWalk (ξ j) n ω t|}
  have hId (ω : Ω) (s : UnitTime) (j : Fin m) :
      normalizedPartialSumPath u n ω (s,j) = scalarGridWalk (ξ j) n ω s := by
    let k := (seriesGridIndex n s).val
    change (Real.sqrt n)⁻¹ * (vectorPartialSum u k ω).ofLp j =
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range k, ξ j i ω
    unfold vectorPartialSum
    rw [show (∑ i : Fin k, u ((i.val : ℤ)+1) ω).ofLp j =
        ∑ i : Fin k, (u ((i.val : ℤ)+1) ω).ofLp j from
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (u ((i : ℤ)+1) ω).ofLp j)]
    rfl
  have hSub : {ω | ∃ s t : UnitTime, dist s t < (K : ℝ)⁻¹ ∧ ∃ j : Fin m,
      ε < |normalizedPartialSumPath u n ω (s,j) - normalizedPartialSumPath u n ω (t,j)|} ⊆
        ⋃ j : Fin m, A j := by
    rintro ω ⟨s,t,hst,j,hj⟩
    exact mem_iUnion.mpr ⟨j,s,t,hst,by rwa [← hId, ← hId]⟩
  calc
    _ ≤ P _ := AsymptoticStatistics.EmpiricalProcess.outerMeasureStar_le_measure _ _
    _ ≤ P (⋃ j, A j) := measure_mono hSub
    _ ≤ ∑ j : Fin m, P (A j) := by simpa only [tsum_fintype] using measure_iUnion_le A
    _ ≤ ∑ _ : Fin m, ENNReal.ofReal η₀ := by
      apply Finset.sum_le_sum
      intro j _
      have hh : K₀ j ≤ K := (Finset.le_sup (f := K₀) (Finset.mem_univ j)).trans
        (Nat.le_succ _)
      exact hE j K hh n hn
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [η₀]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hη.le])

end Hansen_METRICS.Ch16
