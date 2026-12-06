import Hansen_METRICS.Ch16.ADFBrownianNoAtom
import Hansen_METRICS.Ch16.DickeyFullerTLimit
import Hansen_METRICS.Ch16.DickeyFullerAffineLimit
import Hansen_METRICS.Ch16.TimeSeriesModels
import Hansen_METRICS.Ch16.WoldRepresentation

/-! # ECON Theorem 16.14: augmented Dickey-Fuller limit, support results

Measurability of the ADF statistic, the reduction of Theorem 16.14 to per-case
weak convergence (no atoms and size via the portmanteau theorem), and the full
statement for the lag-free case `q = 0`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

private theorem measurable_matrix_inv {k : ℕ} :
    Measurable (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹) := by
  have hentryB : ∀ (i j : Fin k), Measurable (fun B : Matrix (Fin k) (Fin k) ℝ => B i j) :=
    fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hfn : (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹ r c) =
      fun B => (B.det)⁻¹ * (B.updateRow c (Pi.single r (1 : ℝ))).det := by
    ext B
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [hfn]
  have hdet : Continuous (fun B : Matrix (Fin k) (Fin k) ℝ => B.det) := by fun_prop
  have hupd : Measurable (fun B : Matrix (Fin k) (Fin k) ℝ =>
      B.updateRow c (Pi.single r (1 : ℝ))) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases h : i = c
    · subst h; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne h]; exact hentryB i j
  exact hdet.measurable.inv.mul (hdet.measurable.comp hupd)

/-- ECON Theorem 16.14. The augmented Dickey-Fuller statistic is a measurable
function of the sample. -/
theorem measurable_adfStatistic {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t)) (q n : ℕ) (d : DFDeterministic) :
    Measurable (fun ω => adfStatistic q n d (fun t => Y t ω)) := by
  have hA : Measurable (fun ω => adfDesign q n d (fun t => Y t ω)) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [adfDesign]
    split_ifs
    · exact hY _
    · exact (hY _).sub (hY _)
    · exact measurable_const
    · exact measurable_const
  have hAe (i : Fin n) (j : Fin (1+q+d.columns)) :
      Measurable (fun ω => adfDesign q n d (fun t => Y t ω) i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  have hy (i : Fin n) : Measurable (fun ω => adfResponse q n (fun t => Y t ω) i) :=
    (hY _).sub (hY _)
  have hGram : Measurable (fun ω =>
      (adfDesign q n d (fun t => Y t ω))ᵀ * adfDesign q n d (fun t => Y t ω)) := by
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun i _ => (hAe i r).mul (hAe i c)
  have hG := measurable_matrix_inv.comp hGram
  have hGe (i j : Fin (1+q+d.columns)) : Measurable (fun ω =>
      ((adfDesign q n d (fun t => Y t ω))ᵀ * adfDesign q n d (fun t => Y t ω))⁻¹ i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG)
  have hb (j : Fin (1+q+d.columns)) : Measurable (fun ω =>
      ((adfDesign q n d (fun t => Y t ω))ᵀ *ᵥ adfResponse q n (fun t => Y t ω)) j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun i _ => (hAe i j).mul (hy i)
  have hc (j : Fin (1+q+d.columns)) :
      Measurable (fun ω => adfCoefficient q n d (fun t => Y t ω) j) := by
    unfold adfCoefficient
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun k _ => (hGe j k).mul (hb k)
  have hr (i : Fin n) : Measurable (fun ω => (adfResponse q n (fun t => Y t ω) -
      adfDesign q n d (fun t => Y t ω) *ᵥ adfCoefficient q n d (fun t => Y t ω)) i) := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact (hy i).sub (Finset.measurable_sum _ fun k _ => (hAe i k).mul (hc k))
  unfold adfStatistic
  exact (hc 0).div (Real.continuous_sqrt.measurable.comp
    (((Finset.measurable_sum _ fun i _ => (hr i).pow_const 2).const_mul _).mul (hGe 0 0)))

/-- ECON Theorem 16.14. Asymptotic size of a lower-tail test from a weak limit
whose law has no atom at the critical value. -/
theorem adf_size_of_weakConvergesOuter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    {ν : Measure (UnitPath 1)} [IsProbabilityMeasure ν] {L : UnitPath 1 → ℝ}
    (hL : AEMeasurable L ν) (hConv : WeakConvergesOuter (fun _ => P) T (ν.map L))
    {c a : ℝ} (hc : ν {p | L p = c} = 0) (ha : ν.real {p | L p ≤ c} = a) :
    Tendsto (fun n => P.real {ω | T n ω < c}) atTop (𝓝 a) := by
  have hW := (weakConvergesOuter_of_measurable hT).1 hConv
  let μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨P.map (T n), (Measure.isProbabilityMeasure_map_iff (hT n).aemeasurable).2 inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨ν.map L, (Measure.isProbabilityMeasure_map_iff hL).2 inferInstance⟩
  have hTend : Tendsto μs atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    exact hW f
  have hfr : (μ : Measure ℝ) (frontier (Iio c)) = 0 := by
    change (ν.map L) (frontier (Iio c)) = 0
    rw [frontier_Iio, Measure.map_apply_of_aemeasurable hL (measurableSet_singleton c)]
    exact hc
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hTend hfr
  have hlim : (μ : Measure ℝ) (Iio c) = ν {p | L p ≤ c} := by
    change (ν.map L) (Iio c) = _
    rw [Measure.map_apply_of_aemeasurable hL measurableSet_Iio]
    refine le_antisymm (measure_mono fun p (hp : L p < c) => le_of_lt hp) ?_
    calc ν {p | L p ≤ c} ≤ ν (L ⁻¹' Iio c ∪ {p | L p = c}) :=
          measure_mono fun p (hp : L p ≤ c) => lt_or_eq_of_le hp
      _ ≤ ν (L ⁻¹' Iio c) + ν {p | L p = c} := measure_union_le _ _
      _ = ν (L ⁻¹' Iio c) := by rw [hc, add_zero]
  have hfin : (μ : Measure ℝ) (Iio c) ≠ ⊤ := measure_ne_top _ _
  have hreal := (ENNReal.tendsto_toReal hfin).comp hport
  have ha' : (ν {p | L p ≤ c}).toReal = a := ha
  rw [hlim, ha'] at hreal
  refine hreal.congr fun n => ?_
  change ((P.map (T n)) (Iio c)).toReal = P.real {ω | T n ω < c}
  rw [Measure.map_apply (hT n) measurableSet_Iio, ← measureReal_def]
  rfl

/-- ECON Theorem 16.14. From a Brownian limit of the ADF statistic for each
deterministic specification, with possibly different Brownian path laws, the
full conclusion of the theorem follows: a common Brownian path law, the limits,
the absence of atoms, and the asymptotic size of the lower-tail test. -/
theorem adf_conclusion_of_limits {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ℤ → Ω → ℝ) (hY : ∀ t, Measurable (Y t))
    (hLim : ∀ d : DFDeterministic, ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω => adfStatistic q n d (fun t => Y t ω))
        (ν.map (fun p => dfLimitNumerator d p /
          Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))))) :
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      ∀ d : DFDeterministic,
        let L := fun p => dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => adfStatistic q n d (fun t => Y t ω)) (ν.map L) ∧
        (∀ c : ℝ, ν {p | L p = c} = 0) ∧
        ∀ a c : ℝ, 0 < a → a < 1 → ν.real {p | L p ≤ c} = a →
          Tendsto (fun n => P.real {ω | adfStatistic q n d (fun t => Y t ω) < c}) atTop (𝓝 a) := by
  obtain ⟨ν, hB⟩ := exists_standard_vectorBrownianPathLaw 1
  let _ : IsProbabilityMeasure ν := hB.probability
  refine ⟨ν, hB, fun d => ?_⟩
  intro L
  obtain ⟨ν', hB', hConv'⟩ := hLim d
  have hConv : WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => adfStatistic q n d (fun t => Y t ω)) (ν.map L) := by
    rw [show ν.map L = ν'.map L from adf_brownianRatio_law_eq hB hB' d]
    exact hConv'
  refine ⟨hConv, adf_brownianRatio_noAtom hB d, fun a c _ _ ha => ?_⟩
  exact adf_size_of_weakConvergesOuter (fun n => measurable_adfStatistic Y hY q n d)
    (adf_brownianRatio_aemeasurable hB d)
    hConv (adf_brownianRatio_noAtom hB d c) ha

private theorem adf_limit_parts_aemeasurable {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) (d : DFDeterministic) :
    AEMeasurable (dfLimitNumerator d) ν ∧
      AEMeasurable (fun p => scalarPathSquareIntegral (dfLimitPath d p)) ν := by
  have hpair : Measurable (fun p : UnitPath 1 =>
      (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p)) :=
    measurable_adfConditionRemainder.prodMk
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (adfConditionTime,0)).continuous.measurable
  refine ⟨⟨_, (measurable_adfNumReadout d).comp hpair, ?_⟩,
    ⟨_, (measurable_adfSchurReadout d).comp hpair, ?_⟩⟩
  · filter_upwards [hB.continuous_paths] with p hp
    exact (adf_readouts_eq d hp).1.symm
  · filter_upwards [hB.continuous_paths] with p hp
    exact (adf_readouts_eq d hp).2.symm

/-- ECON Theorem 16.14. Without lagged differences, Theorems 16.10 and 16.11
supply the Brownian limit of the Dickey-Fuller t statistic for each deterministic
specification. -/
theorem adf_lagZero_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) (d : DFDeterministic) :
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω => adfStatistic 0 n d (fun t => Y t ω))
        (ν.map (fun p => dfLimitNumerator d p /
          Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p)))) := by
  have hAffine (d : DFDeterministic) (hd : d = .intercept ∨ d = .trend) :
      ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
        WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω => adfStatistic 0 n d (fun t => Y t ω))
          (ν.map (fun p => dfLimitNumerator d p /
            Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p)))) := by
    obtain ⟨ν, hB, hConv⟩ := theorem_16_11 Y e F hM hVar hY hD
    let _ : IsProbabilityMeasure ν := hB.probability
    have h := hConv d hd
    obtain ⟨hN, hS⟩ := adf_limit_parts_aemeasurable hB d
    let pair : UnitPath 1 → ℝ × ℝ := fun p =>
      (dfLimitNumerator d p / scalarPathSquareIntegral (dfLimitPath d p),
        dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p)))
    have hpair : AEMeasurable pair ν :=
      (hN.div hS).prodMk (hN.div (Real.continuous_sqrt.measurable.comp_aemeasurable hS))
    let _ : IsProbabilityMeasure (ν.map pair) :=
      (Measure.isProbabilityMeasure_map_iff hpair).2 inferInstance
    have h2 := h.continuous_comp continuous_snd
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair] at h2
    exact ⟨ν, hB, h2⟩
  cases d with
  | none => exact theorem_16_10 Y e F hM hVar hY hD
  | intercept => exact hAffine .intercept (Or.inl rfl)
  | trend => exact hAffine .trend (Or.inr rfl)

/-- ECON Theorem 16.14 without lagged differences (q = 0). -/
theorem theorem_16_14_lagZero (beta : Fin 0 → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P beta Y e) :
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      ∀ d : DFDeterministic,
        let L := fun p => dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => adfStatistic 0 n d (fun t => Y t ω)) (ν.map L) ∧
        (∀ c : ℝ, ν {p | L p = c} = 0) ∧
        ∀ a c : ℝ, 0 < a → a < 1 → ν.real {p | L p ≤ c} = a →
          Tendsto (fun n => P.real {ω | adfStatistic 0 n d (fun t => Y t ω) < c}) atTop (𝓝 a) := by
  have hD0 : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω := fun t =>
    (hD.2 t).mono fun ω h => by simpa using h
  exact adf_conclusion_of_limits Y hY (adf_lagZero_limits Y e F hM hVar hY hD0)

end Hansen_METRICS.Ch16
