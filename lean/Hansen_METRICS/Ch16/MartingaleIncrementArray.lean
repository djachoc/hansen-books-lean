import Hansen_METRICS.Ch16.MartingalePathAverages

/-! The scalar martingale triangular array for fixed increments of a path. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_METRICS.Ch14 StatLean.TimeSeries
open scoped Topology

namespace Hansen_METRICS.Ch16

private def inGridInterval {k : ℕ} (r : Fin (k+1) → UnitTime)
    (n i : ℕ) (j : Fin k) : Prop :=
  (seriesGridIndex n (r j.castSucc)).val ≤ i ∧ i < (seriesGridIndex n (r j.succ)).val

private instance {k : ℕ} (r : Fin (k+1) → UnitTime) (n i : ℕ) (j : Fin k) :
    Decidable (inGridInterval r n i j) := by unfold inGridInterval; infer_instance

private theorem inGridInterval_unique {k : ℕ} {r : Fin (k+1) → UnitTime} (hr : Monotone r)
    {n i : ℕ} {j l : Fin k} (hj : inGridInterval r n i j) (hl : inGridInterval r n i l) : j = l := by
  have hdisjoint {a b : Fin k} (hab : a < b)
      (ha : inGridInterval r n i a) (hb : inGridInterval r n i b) : False := by
    have hin := seriesGridIndex_mono n (hr (Fin.succ_le_castSucc_iff.2 hab))
    exact (not_lt_of_ge (hin.trans hb.1)) ha.2
  rcases lt_trichotomy j l with h | h | h
  · exact (hdisjoint h hj hl).elim
  · exact h
  · exact (hdisjoint h hl hj).elim

private def gridIntervalIndex {k : ℕ} (r : Fin (k+1) → UnitTime) (n i : ℕ) : Option (Fin k) := by
  classical
  exact if h : ∃ j, inGridInterval r n i j then some h.choose else none

private theorem gridIntervalIndex_eq_sum {k : ℕ} {r : Fin (k+1) → UnitTime} (hr : Monotone r)
    (n i : ℕ) (f : Fin k → ℝ) :
    (gridIntervalIndex r n i).elim 0 f = ∑ j, if inGridInterval r n i j then f j else 0 := by
  classical
  by_cases h : ∃ j, inGridInterval r n i j
  · have he : gridIntervalIndex r n i = some h.choose := by simp [gridIntervalIndex, h]
    rw [he, Option.elim_some]
    rw [Finset.sum_eq_single h.choose]
    · simp [h.choose_spec]
    · intro j _ hj
      have hnot : ¬ inGridInterval r n i j :=
        fun hmem => hj (inGridInterval_unique hr hmem h.choose_spec)
      simp [hnot]
    · simp
  · have he : gridIntervalIndex r n i = none := by simp [gridIntervalIndex, h]
    rw [he, Option.elim_none]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp [show ¬ inGridInterval r n i j from fun hj => h ⟨j, hj⟩]

private theorem gridInterval_sum {k : ℕ} (r : Fin (k+1) → UnitTime) (n : ℕ)
    (j : Fin k) (f : ℕ → ℝ) :
    (∑ i : Fin n, if (seriesGridIndex n (r j.castSucc)).val ≤ i.val ∧
      i.val < (seriesGridIndex n (r j.succ)).val then f i.val else 0) =
      ∑ i ∈ Finset.Ico (seriesGridIndex n (r j.castSucc)).val (seriesGridIndex n (r j.succ)).val, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if (seriesGridIndex n (r j.castSucc)).val ≤ i ∧
    i < (seriesGridIndex n (r j.succ)).val then f i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  have hn := (seriesGridIndex n (r j.succ)).isLt
  omega

private theorem gridInterval_reorder {k : ℕ} {r : Fin (k+1) → UnitTime} (hr : Monotone r)
    (n : ℕ) (a : ℝ) (f : Fin k → ℕ → ℝ) :
    (∑ i : Fin n, a * (gridIntervalIndex r n i.val).elim 0 (fun j => f j i.val)) =
      a * ∑ j, ∑ i ∈ Finset.Ico (seriesGridIndex n (r j.castSucc)).val
        (seriesGridIndex n (r j.succ)).val, f j i := by
  simp_rw [gridIntervalIndex_eq_sum hr]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => gridInterval_sum r n j (f j)

set_option maxHeartbeats 1600000 in
private theorem stationary_envelope_lindeberg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hS : StrictlyStationary P Y) {D : E → ℝ} (hD : Measurable D)
    (hDi : Integrable (fun ω => (D (Y 0 ω))^2) P)
    {X : (n : ℕ) → Fin n → Ω → ℝ} (hXm : ∀ n i, Measurable (X n i))
    (hXi : ∀ n i, MemLp (X n i) 2 P)
    (hBound : ∀ n i ω, |X n i ω| ≤ (Real.sqrt n)⁻¹ * D (Y ((i.val : ℤ)+1) ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ i, ∫ ω in {ω | ε ≤ |X n i ω|}, (X n i ω)^2 ∂P)
      atTop (𝓝 0) := by
  let tail (n : ℕ) := {z | ε * Real.sqrt n ≤ D z}.indicator (fun z => (D z)^2)
  have hTailM (n : ℕ) : Measurable (tail n) := (hD.pow_const 2).indicator
    (measurableSet_le measurable_const hD)
  have hTailI (n : ℕ) : Integrable (tail n ∘ Y 0) P := by
    have hi := hDi.indicator (measurableSet_le measurable_const (hD.comp (hY 0)) :
      MeasurableSet {ω | ε * Real.sqrt n ≤ D (Y 0 ω)})
    convert hi using 1
    funext ω
    by_cases h : ε * Real.sqrt n ≤ D (Y 0 ω) <;> simp [tail, h]
  have hL : Tendsto (fun n => ∫ ω, tail n (Y 0 ω) ∂P) atTop (𝓝 0) := by
    have hT : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hε).2 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hDom (n : ℕ) : ∀ᵐ ω ∂P, ‖tail n (Y 0 ω)‖ ≤ (D (Y 0 ω))^2 :=
      Eventually.of_forall fun ω => by
        by_cases h : ε * Real.sqrt n ≤ D (Y 0 ω) <;> simp [tail, h, Real.norm_eq_abs, sq_nonneg]
    have hPoint : ∀ᵐ ω ∂P, Tendsto (fun n => tail n (Y 0 ω)) atTop (𝓝 (0 : ℝ)) :=
      Eventually.of_forall fun ω => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hT.eventually_gt_atTop (D (Y 0 ω))] with n hn
        simp [tail, show ¬ ε * Real.sqrt n ≤ D (Y 0 ω) from not_le.mpr hn]
    simpa using tendsto_integral_of_dominated_convergence (fun ω => (D (Y 0 ω))^2)
      (fun n => ((hTailM n).comp (hY 0)).aestronglyMeasurable) hDi hDom hPoint
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
  · exact Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hb (i : Fin n) : (∫ ω in {ω | ε ≤ |X n i ω|}, (X n i ω)^2 ∂P) ≤
        (n : ℝ)⁻¹ * ∫ ω, tail n (Y 0 ω) ∂P := by
      let t : ℤ := (i.val : ℤ)+1
      have hLaw := (strictlyStationary_identDistrib hY hS t).comp (hTailM n)
      have hTailIt := hLaw.integrable_iff.2 (hTailI n)
      have hInt : (∫ ω, tail n (Y t ω) ∂P) = ∫ ω, tail n (Y 0 ω) ∂P := hLaw.integral_eq
      rw [← hInt, ← integral_const_mul,
        ← integral_indicator (measurableSet_le measurable_const (hXm n i).abs)]
      apply integral_mono ((hXi n i).integrable_sq.indicator
        (measurableSet_le measurable_const (hXm n i).abs)) (hTailIt.const_mul _)
      intro ω
      change ({w | ε ≤ |X n i w|}.indicator (fun w => (X n i w)^2)) ω ≤
        (n : ℝ)⁻¹ * tail n (Y t ω)
      by_cases hh : ε ≤ |X n i ω|
      · have hsmall := hBound n i ω
        have he : ε * Real.sqrt n ≤ D (Y t ω) :=
          (le_div_iff₀ hs).mp (hh.trans (by simpa only [t, div_eq_inv_mul] using hsmall))
        rw [Set.indicator_of_mem (show ω ∈ {w | ε ≤ |X n i w|} from hh),
          show tail n (Y t ω) = (D (Y t ω))^2 by simp [tail, he]]
        calc
          (X n i ω)^2 = |X n i ω|^2 := (sq_abs _).symm
          _ ≤ ((Real.sqrt n)⁻¹ * D (Y t ω))^2 := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
          _ = _ := by rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      · have hb0 : 0 ≤ tail n (Y t ω) := indicator_nonneg (fun _ _ => sq_nonneg _) _
        rw [Set.indicator_of_notMem (show ω ∉ {w | ε ≤ |X n i w|} from hh)]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hb0
    calc
      _ ≤ ∑ _i : Fin n, (n : ℝ)⁻¹ * ∫ ω, tail n (Y 0 ω) ∂P := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne'), one_mul]

set_option maxHeartbeats 2900000 in
/-- On finitely many time intervals, a different scalar martingale projection
may be used in each interval. The total variance is the sum of interval lengths
times the corresponding population second moments. -/
theorem grid_martingale_charFun {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}
    (hY : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y)
    {k : ℕ} {r : Fin (k+1) → UnitTime} (hr : Monotone r) (g : Fin k → E → ℝ)
    (hg : ∀ j, Measurable (g j)) (hL₂ : ∀ j t, MemLp (g j ∘ Y t) 2 P)
    (hZero : ∀ j (t : ℤ), P[g j ∘ Y (t+1) | pastSigma Y t] =ᵐ[P] 0) (u : ℝ) :
    let σ := ∑ j, ((r j.succ : ℝ) - (r j.castSucc : ℝ)) * ∫ ω, (g j (Y 0 ω))^2 ∂P
    Tendsto (fun n : ℕ => charFun (P.map (fun ω => (Real.sqrt n)⁻¹ *
      ∑ j, ∑ i ∈ Finset.Ico (seriesGridIndex n (r j.castSucc)).val
        (seriesGridIndex n (r j.succ)).val, g j (Y ((i : ℤ)+1) ω))) u)
      atTop (𝓝 (charFun (gaussianReal 0 σ.toNNReal) u)) := by
  intro σ
  let q (n i : ℕ) := gridIntervalIndex r n i
  let X (n : ℕ) (i : Fin n) (ω : Ω) :=
    (Real.sqrt n)⁻¹ * (q n i.val).elim 0 (fun j => g j (Y ((i.val : ℤ)+1) ω))
  let G (n : ℕ) (i : Fin (n+1)) := pastSigma Y (i.val : ℤ)
  let A (j : Fin k) (i : ℕ) := P[(fun z => (g j z)^2) ∘ Y ((i : ℤ)+1) | pastSigma Y i]
  have hA : IsMDSArray (fun n => n) X G P := by
    refine ⟨fun n i => pastSigma_le hY _, fun n a b hab => pastSigma_mono Y (by exact_mod_cast hab),
      ?_, ?_, ?_⟩
    · intro n i
      cases he : q n i.val with
      | none => simp [X, he, measurable_const]
      | some j =>
        have hi : (i.val : ℤ) + 1 ≤ (i.succ.val : ℤ) := by simp
        have hm := (hg j).comp (pastSigma_measurable (Y := Y) hi)
        simpa only [G, X, he, Option.elim_some, Function.comp_apply] using hm.const_mul ((Real.sqrt n)⁻¹)
    · intro n i
      cases he : q n i.val with
      | none => simp [X, he]
      | some j => simpa only [X, he, Option.elim_some, Function.comp_apply] using
          (hL₂ j ((i.val : ℤ)+1)).const_mul ((Real.sqrt n)⁻¹)
    · intro n i
      cases he : q n i.val with
      | none =>
        have hx : X n i = 0 := by funext ω; simp [X, he]
        rw [hx, condExp_zero]
      | some j =>
        have hx : X n i = (Real.sqrt n)⁻¹ • (g j ∘ Y ((i.val : ℤ)+1)) := by
          funext ω
          simp only [X, he, Option.elim_some, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        rw [hx]
        have h := condExp_smul (μ := P) ((Real.sqrt n)⁻¹) (g j ∘ Y ((i.val : ℤ)+1)) (G n i.castSucc)
        filter_upwards [h, hZero j (i.val : ℤ)] with ω hw h₀
        have ht : P[g j ∘ Y ((i.val : ℤ)+1) | G n i.castSucc] ω = 0 := h₀
        refine hw.trans ?_
        change (Real.sqrt n)⁻¹ * P[g j ∘ Y ((i.val : ℤ)+1) | G n i.castSucc] ω = 0
        rw [ht, mul_zero]
  have hX (n : ℕ) (i : Fin n) : Measurable (X n i) := (hA.adapted n i).mono (hA.le_ambient n _) le_rfl
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun j _ => mul_nonneg
    (sub_nonneg.mpr (hr (Fin.castSucc_le_succ j))) (integral_nonneg fun _ => sq_nonneg _)
  have hCond (n : ℕ) (i : Fin n) : ∀ᵐ ω ∂P,
      P[fun x => (X n i x)^2 | G n i.castSucc] ω =
        (n : ℝ)⁻¹ * (q n i.val).elim 0 (fun j => A j i.val ω) := by
    cases he : q n i.val with
    | none => simp [X, he]
    | some j =>
      have hx : (fun x => (X n i x)^2) =
          (n : ℝ)⁻¹ • ((fun z => (g j z)^2) ∘ Y ((i.val : ℤ)+1)) := by
        funext ω
        simp only [X, he, Option.elim_some, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hx]
      exact condExp_smul _ _ _
  have hAvg (j : Fin k) := stationary_predictable_observable_ae hY hErg
    ((hg j).pow_const 2) (hL₂ j 0).integrable_sq
  have hVar : TendstoInMeasure P (mdsCondVariance (fun n => n) X G P) atTop (fun _ => σ) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (integrable_finsetSum Finset.univ fun _ _ => integrable_condExp).aestronglyMeasurable
    · filter_upwards [ae_all_iff.2 hAvg,
        ae_all_iff.2 (fun n => ae_all_iff.2 (hCond n))] with ω hω hv
      have hLimit (j : Fin k) := grid_interval_average (hω j) (hr (Fin.castSucc_le_succ j))
      apply (tendsto_finsetSum Finset.univ (fun j _ => hLimit j)).congr
      intro n
      symm
      change (∑ i : Fin n, P[fun x => (X n i x)^2 | G n i.castSucc] ω) = _
      simp_rw [hv n]
      change (∑ i : Fin n, (n : ℝ)⁻¹ * (gridIntervalIndex r n i.val).elim 0 (fun j => A j i.val ω)) =
        ∑ j, (n : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (seriesGridIndex n (r j.castSucc)).val
          (seriesGridIndex n (r j.succ)).val, A j i ω
      rw [gridInterval_reorder hr n _ (fun j i => A j i ω), Finset.mul_sum]
  let D (z : E) := ∑ j, |g j z|
  have hD : Measurable D := Finset.measurable_sum _ fun j _ => (hg j).abs
  have hD₀ (z : E) : 0 ≤ D z := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hD₂ : MemLp (D ∘ Y 0) 2 P := by
    apply memLp_finsetSum
    intro j _
    simpa only [Real.norm_eq_abs, Function.comp_apply] using (hL₂ j 0).norm
  have hbound (n : ℕ) (i : Fin n) (ω : Ω) :
      |X n i ω| ≤ (Real.sqrt n)⁻¹ * D (Y ((i.val : ℤ)+1) ω) := by
    change |(Real.sqrt n)⁻¹ * _| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    cases he : q n i.val with
    | none => simpa only [he, Option.elim_none, abs_zero] using hD₀ (Y ((i.val : ℤ)+1) ω)
    | some j =>
      simpa only [he, Option.elim_some] using
        (Finset.single_le_sum (fun l _ => abs_nonneg (g l (Y ((i.val : ℤ)+1) ω))) (Finset.mem_univ j))
  have h := mds_clt hA hσ (fun δ hδ => by
    simpa only [Real.norm_eq_abs, measureReal_def] using
      (tendstoInMeasure_iff_measureReal_norm.mp hVar δ hδ))
    (fun ε hε => stationary_envelope_lindeberg hY hErg.toMeasurePreserving hD
      hD₂.integrable_sq hX hA.memLp hbound hε) u
  refine h.congr fun n => ?_
  congr 2
  funext ω
  exact gridInterval_reorder hr n _ (fun j i => g j (Y ((i : ℤ)+1) ω))

end Hansen_METRICS.Ch16
