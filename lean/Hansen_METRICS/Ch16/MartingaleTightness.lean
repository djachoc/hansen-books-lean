import Hansen_METRICS.Ch16.MartingaleGridTightness
import StatLean.AsymptoticStatistics.EmpiricalProcess.UniformRandomFunctions

/-! Stochastic equicontinuity of the square-integrable martingale step process. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_METRICS.Ch14
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

def oscillationEvent {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ)
    (ε δ : ℝ) : Set Ω :=
  {ω | ∃ s t : UnitTime, dist s t < δ ∧ ε < |scalarGridWalk ξ n ω s - scalarGridWalk ξ n ω t|}

set_option maxHeartbeats 3700000 in
/-- A square-integrable martingale walk with a common increment law has a
uniformly small probability of short-interval oscillations. -/
theorem scalar_martingale_grid_equicontinuous {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    (hx : ∀ i, StronglyMeasurable[G (i+1)] (ξ i)) (h₂ : ∀ i, MemLp (ξ i) 2 P)
    (hz : ∀ i, P[ξ i | G i] =ᵐ[P] 0) (hLaw : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, P (oscillationEvent ξ n ε δ) ≤ ENNReal.ofReal η := by
  let tail (B : ℝ) := {z : ℝ | B < |z|}.indicator (fun z => z^2)
  have hTailM (B : ℝ) : Measurable (tail B) := (measurable_id.pow_const 2).indicator
    (measurableSet_lt measurable_const measurable_abs)
  have hLimit : Tendsto (fun B : ℕ => ∫ ω, tail B (ξ 0 ω) ∂P) atTop (𝓝 0) := by
    have hDom (B : ℕ) : ∀ᵐ ω ∂P, ‖tail B (ξ 0 ω)‖ ≤ (ξ 0 ω)^2 := by
      exact Eventually.of_forall fun ω => by
        by_cases h : (B : ℝ) < |ξ 0 ω| <;> simp [tail, h, Real.norm_eq_abs, sq_nonneg]
    have hPoint : ∀ᵐ ω ∂P, Tendsto (fun B : ℕ => tail B (ξ 0 ω)) atTop (𝓝 (0 : ℝ)) :=
      Eventually.of_forall fun ω => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|ξ 0 ω|)] with B hB
        simp [tail, show ¬ (B : ℝ) < |ξ 0 ω| from not_lt.mpr hB]
    simpa using tendsto_integral_of_dominated_convergence (fun ω => (ξ 0 ω)^2)
      (fun n => ((hTailM n).comp_aemeasurable (hLaw 0).aemeasurable_fst).aestronglyMeasurable)
      (h₂ 0).integrable_sq hDom hPoint
  have hSmall : ∀ᶠ B : ℕ in atTop, (∫ ω, tail B (ξ 0 ω) ∂P) < η*ε^2/128 :=
    hLimit.eventually (Iio_mem_nhds (show 0 < η*ε^2/128 by positivity))
  obtain ⟨B₀, hTail⟩ := hSmall.exists
  let B : ℝ := B₀
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let T (i : ℕ) := {ω | B < |ξ i ω|}.indicator (ξ i)
  let R (i : ℕ) := T i - P[T i | G i]
  let C (i : ℕ) := ξ i - R i
  have hTr (i : ℕ) := centered_martingale_truncation (G.mono (Nat.le_succ i)) (G.le (i+1))
    (hx i) (h₂ i) (hz i) hB
  have hCm (i : ℕ) : StronglyMeasurable[G (i+1)] (C i) := (hTr i).1.1
  have hC₂ (i : ℕ) : MemLp (C i) 2 P := (hTr i).1.2.1
  have hCz (i : ℕ) : P[C i | G i] =ᵐ[P] 0 := (hTr i).1.2.2.1
  have hCb (i : ℕ) : ∀ᵐ ω ∂P, |C i ω| ≤ 2*B := (hTr i).1.2.2.2
  have hRm (i : ℕ) : StronglyMeasurable[G (i+1)] (R i) := (hTr i).2.1
  have hR₂ (i : ℕ) : MemLp (R i) 2 P := (hTr i).2.2.1
  have hRz (i : ℕ) : P[R i | G i] =ᵐ[P] 0 := (hTr i).2.2.2.1
  let τ := ∫ ω, tail B (ξ 0 ω) ∂P
  have hTb (i : ℕ) : (∫ ω, (T i ω)^2 ∂P) = τ := by
    have he (ω : Ω) : (T i ω)^2 = tail B (ξ i ω) := by
      by_cases h : B < |ξ i ω| <;> simp [T, tail, h]
    simp_rw [he]
    exact ((hLaw i).comp (hTailM B)).integral_eq
  have hRb (i : ℕ) : (∫ ω, (R i ω)^2 ∂P) ≤ 4*τ := by
    rw [← hTb i]
    exact (hTr i).2.2.2.2
  obtain ⟨K, hK⟩ := exists_nat_gt (1 + 2048*(2*B)^4 / (η*(ε/2)^4))
  have hK₀ : 0 < (K : ℝ) := (show 0 < 1+2048*(2*B)^4/(η*(ε/2)^4) by positivity).trans hK
  have hK' : 0 < K := Nat.cast_pos.mp hK₀
  have hComp : 1024*(2*B)^4/((ε/2)^4*(K : ℝ)) ≤ η/2 := by
    have h := (div_le_iff₀ (show 0 < η*(ε/2)^4 by positivity)).1
      (show 2048*(2*B)^4/(η*(ε/2)^4) ≤ (K : ℝ) by linarith)
    apply (div_le_iff₀ (show 0 < (ε/2)^4*(K : ℝ) by positivity)).2
    nlinarith only [h]
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK₀, ?_⟩
  filter_upwards [eventually_ge_atTop K] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hK'.trans_le hn)
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  let a := ε * Real.sqrt n / 4
  have ha : 0 < a := by dsimp [a]; positivity
  let V (b : ℕ) (ω : Ω) := ∑ i ∈ Finset.range b, R i ω
  let D := {ω | ∃ i ≤ n, a ≤ |V i ω|}
  have hV₂ (b : ℕ) : MemLp (V b) 2 P := memLp_finsetSum _ fun i _ => hR₂ i
  have hMV : Martingale V G P := partialSums_martingale hRm
    (fun i => (hR₂ i).integrable (by norm_num)) hRz
  have hD : P D ≤ ENNReal.ofReal (η/2) := by
    apply (martingale_even_power_probability hMV (show Even (2 : ℕ) by decide)
      (fun i => (hV₂ i).integrable_sq) n ha).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (pow_pos ha _)).2
    have hS := partialSums_secondMoment hRm hR₂ hRz n
    change (∫ ω, (V n ω)^2 ∂P) = _ at hS
    rw [hS]
    calc
      _ ≤ ∑ _i ∈ Finset.range n, 4*τ := Finset.sum_le_sum fun i _ => hRb i
      _ = 4*(n : ℝ)*τ := by simp [nsmul_eq_mul]; ring
      _ ≤ 4*(n : ℝ)*(η*ε^2/128) := mul_le_mul_of_nonneg_left hTail.le (by positivity)
      _ = (η/2)*a^2 := by
        dsimp [a]
        rw [div_pow, mul_pow, Real.sq_sqrt hn'.le]
        ring
  have hCover : oscillationEvent ξ n ε ((K : ℝ)⁻¹) ⊆
      oscillationEvent C n (ε/2) ((K : ℝ)⁻¹) ∪ D := by
    rintro ω ⟨s,t,hd,hεw⟩
    by_contra hnot
    have hC : |scalarGridWalk C n ω s - scalarGridWalk C n ω t| ≤ ε/2 :=
      le_of_not_gt (fun h => hnot (Or.inl ⟨s,t,hd,h⟩))
    have hR (u : UnitTime) : |scalarGridWalk R n ω u| < ε/4 := by
      let i := (seriesGridIndex n u).val
      have hi : i ≤ n := Nat.le_of_lt_succ (seriesGridIndex n u).isLt
      have hv : |V i ω| < a := not_le.mp (fun h => hnot (Or.inr ⟨i,hi,h⟩))
      change |(Real.sqrt n)⁻¹ * V i ω| < ε/4
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hroot.le), ← div_eq_inv_mul]
      exact (div_lt_iff₀ hroot).2 (hv.trans_eq (by dsimp [a]; ring))
    have hW (u : UnitTime) : scalarGridWalk ξ n ω u = scalarGridWalk C n ω u + scalarGridWalk R n ω u := by
      simp only [scalarGridWalk, C, Pi.sub_apply, Finset.sum_sub_distrib]
      ring
    have hEq : scalarGridWalk ξ n ω s - scalarGridWalk ξ n ω t =
        (scalarGridWalk C n ω s - scalarGridWalk C n ω t) +
        (scalarGridWalk R n ω s - scalarGridWalk R n ω t) := by
      rw [hW s, hW t]
      ring
    have hRR := abs_sub_le (scalarGridWalk R n ω s) 0 (scalarGridWalk R n ω t)
    simp only [sub_zero, zero_sub, abs_neg] at hRR
    rw [hEq] at hεw
    have hA := abs_add_le (scalarGridWalk C n ω s - scalarGridWalk C n ω t)
      (scalarGridWalk R n ω s - scalarGridWalk R n ω t)
    linarith only [hεw,hA,hC,hRR,hR s,hR t]
  have hCbnd : P (oscillationEvent C n (ε/2) ((K : ℝ)⁻¹)) ≤ ENNReal.ofReal (η/2) :=
    (bounded_martingale_grid_modulus hCm hC₂ hCz (mul_nonneg (by norm_num) hB) hCb
      (by positivity) hK' hn).trans (ENNReal.ofReal_le_ofReal hComp)
  calc
    _ ≤ P (oscillationEvent C n (ε/2) ((K : ℝ)⁻¹) ∪ D) := measure_mono hCover
    _ ≤ P (oscillationEvent C n (ε/2) ((K : ℝ)⁻¹)) + P D := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := add_le_add hCbnd hD
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

set_option maxHeartbeats 3000000 in
/-- Coordinatewise grid equicontinuity gives the vector path modulus bound. -/
theorem stationaryMDS_path_equicontinuous {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (e : VectorSeries Ω m)
    (F : Filtration ℤ mΩ) (hM : StationaryErgodicMDS P e F)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ limsup (fun n => P.outerMeasureStar
      {ω | ∃ s t : UnitTime, dist s t < δ ∧ ∃ j : Fin m,
        ε < |normalizedPartialSumPath e n ω (s,j) - normalizedPartialSumPath e n ω (t,j)|})
      atTop ≤ ENNReal.ofReal η := by
  classical
  let G : Filtration ℕ mΩ := ⟨fun i => F (i : ℤ),
    fun _ _ h => F.mono (Int.ofNat_le.mpr h), fun i => F.le (i : ℤ)⟩
  let Y (t : ℤ) (ω : Ω) := (e t ω).ofLp
  have hY (t : ℤ) : Measurable (Y t) := Measurable.of_eval fun j =>
    (PiLp.continuous_apply 2 _ j).measurable.comp (hM.measurable t)
  have hS : StrictlyStationary P Y := hM.stationary
  let ξ (j : Fin m) (i : ℕ) (ω : Ω) := Y ((i : ℤ)+1) ω j
  let B (j : Fin m) := EuclideanSpace.proj (𝕜 := ℝ) j
  have hAd (j : Fin m) (i : ℕ) : StronglyMeasurable[G (i+1)] (ξ j i) := by
    have h := hM.adapted ((i : ℤ)+1)
    change Measurable[G (i+1)] (e ((i : ℤ)+1)) at h
    let _ : MeasurableSpace Ω := G (i+1)
    exact ((B j).continuous.measurable.comp h).stronglyMeasurable
  have h₂ (j : Fin m) (i : ℕ) : MemLp (ξ j i) 2 P :=
    (B j).comp_memLp' (hM.square_integrable ((i : ℤ)+1))
  have hz (j : Fin m) (i : ℕ) : P[ξ j i | G i] =ᵐ[P] 0 := by
    have hEq : P[e ((i : ℤ)+1) | G i] =ᵐ[P] 0 := by
      simpa only [G, add_sub_cancel_right] using hM.zero_conditional_mean ((i : ℤ)+1)
    have h := ((B j).comp_condExp_comm (m := G i)
      ((hM.square_integrable ((i : ℤ)+1)).integrable (by norm_num))).symm
    refine h.trans ?_
    filter_upwards [hEq] with ω hω
    change B j ((P[e ((i : ℤ)+1) | G i]) ω) = 0
    rw [hω, Pi.zero_apply, map_zero]
  have hLaw (j : Fin m) (i : ℕ) : IdentDistrib (ξ j i) (ξ j 0) P P :=
    (((strictlyStationary_identDistrib hY hS ((i : ℤ)+1)).trans
      (strictlyStationary_identDistrib hY hS 1).symm).comp (measurable_pi_apply j))
  have hWalk (j : Fin m) (n : ℕ) (ω : Ω) (s : UnitTime) :
      normalizedPartialSumPath e n ω (s,j) = scalarGridWalk (ξ j) n ω s := by
    change B j ((Real.sqrt n)⁻¹ • vectorPartialSum e (seriesGridIndex n s).val ω) = _
    rw [map_smul]
    simp only [vectorPartialSum, scalarGridWalk, map_sum, smul_eq_mul]
    exact congrArg (fun z : ℝ => (Real.sqrt n)⁻¹*z)
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => ξ j i ω) _)
  let η₁ := η/((m : ℝ)+1)
  have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
  have hδ (j : Fin m) := scalar_martingale_grid_equicontinuous (hAd j) (h₂ j) (hz j) (hLaw j) hε hη₁
  choose δj hδj hB using hδ
  have hFin (s : Finset (Fin m)) : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ s, δ ≤ δj j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert j s hj ih =>
      obtain ⟨a, ha, hc⟩ := ih
      refine ⟨min a (δj j), lt_min ha (hδj j), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hc i hi)
  obtain ⟨δ, hδ₀, hδle⟩ := hFin Finset.univ
  refine ⟨δ, hδ₀, limsup_le_of_le isCobounded_le_of_bot ?_⟩
  have hAll := Filter.eventually_all.2 hB
  filter_upwards [hAll] with n hn
  let E := {ω | ∃ s t : UnitTime, dist s t < δ ∧ ∃ j : Fin m,
    ε < |normalizedPartialSumPath e n ω (s,j) - normalizedPartialSumPath e n ω (t,j)|}
  have hCov : E ⊆ ⋃ j : Fin m, oscillationEvent (ξ j) n ε (δj j) := by
    rintro ω ⟨s,t,hst,j,hj⟩
    refine mem_iUnion.mpr ⟨j, s, t, hst.trans_le (hδle j (Finset.mem_univ j)), ?_⟩
    rwa [← hWalk, ← hWalk]
  change P.outerMeasureStar E ≤ _
  calc
    _ ≤ P E := outerMeasureStar_le_measure P E
    _ ≤ P (⋃ j : Fin m, oscillationEvent (ξ j) n ε (δj j)) := measure_mono hCov
    _ ≤ ∑ j : Fin m, P (oscillationEvent (ξ j) n ε (δj j)) := by
      simpa only [tsum_fintype] using measure_iUnion_le (fun j : Fin m => oscillationEvent (ξ j) n ε (δj j))
    _ ≤ ∑ _ : Fin m, ENNReal.ofReal η₁ := Finset.sum_le_sum fun j _ => hn j
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [η₁]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < (m : ℝ)+1)).2
      nlinarith only [hη.le]

end Hansen_METRICS.Ch16
