import Hansen_METRICS.Ch16.DickeyFuller
import Hansen_METRICS.Ch16.FiniteDimensionalLimits
import Hansen_METRICS.Ch16.BrownianSpatialTransform
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterFiniteProduct

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem scalar_unitRoot_level_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Y e : ℤ → Ω → ℝ)
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      Y n ω = (vectorPartialSum (scalarAsVector e) n ω).ofLp 0 + Y 0 ω := by
  filter_upwards [ae_all_iff.mpr hD] with ω hω
  intro n
  induction n with
  | zero => simp [vectorPartialSum]
  | succ n ih =>
    have hc : (↑(n + 1) : ℤ) - 1 = ↑n := by omega
    have h := hω (↑(n + 1) : ℤ)
    rw [hc, ih] at h
    have hs : vectorPartialSum (scalarAsVector e) (n+1) ω =
        vectorPartialSum (scalarAsVector e) n ω + scalarAsVector e (↑(n+1) : ℤ) ω := by
      simp only [vectorPartialSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_add,
        Nat.cast_one]
    rw [hs]
    change Y (↑(n+1)) ω = (vectorPartialSum (scalarAsVector e) n ω).ofLp 0 +
      e (↑(n+1) : ℤ) ω + Y 0 ω
    linarith only [h]

private theorem scalar_unitRoot_normalized_paths_close {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y e : ℤ → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t))
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => P.real {ω | δ ≤ dist
      (normalizedPartialSumPath (scalarAsVector e) n ω)
      (normalizedLevelPath (scalarAsVector Y) n ω)}) atTop (𝓝 0) := by
  let z (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * Y 0 ω
  have hnorm (n : ℕ) : ∀ᵐ ω ∂P, dist
      (normalizedPartialSumPath (scalarAsVector e) n ω)
      (normalizedLevelPath (scalarAsVector Y) n ω) ≤ ‖z n ω‖ := by
    filter_upwards [scalar_unitRoot_level_ae Y e hD] with ω hω
    rw [dist_comm, dist_eq_norm]
    apply lp.norm_le_of_forall_le (norm_nonneg _)
    rintro ⟨t,i⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    let j := (seriesGridIndex n t).val
    change ‖(Real.sqrt n)⁻¹ * Y j ω -
      (Real.sqrt n)⁻¹ * (vectorPartialSum (scalarAsVector e) j ω).ofLp 0‖ ≤ ‖z n ω‖
    rw [hω j, ← mul_sub]
    have h : (vectorPartialSum (scalarAsVector e) j ω).ofLp 0 + Y 0 ω -
        (vectorPartialSum (scalarAsVector e) j ω).ofLp 0 = Y 0 ω := by ring
    rw [h]
  have hz : TendstoInMeasure P z atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (measurable_const.mul (hY 0)).aestronglyMeasurable
    · refine ae_of_all _ fun ω => ?_
      have ht : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [z, zero_mul, Pi.zero_apply] using ht.mul_const (Y 0 ω)
  have hTail : Tendsto (fun n => P.real {ω | δ ≤ ‖z n ω‖}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero] using (tendstoInMeasure_iff_measureReal_norm.mp hz δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail
    (fun _ => ENNReal.toReal_nonneg) fun n => ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hnorm n] with ω hω hmem
  exact (show δ ≤ _ from hmem).trans hω

/-- Scale the scalar unit-root level path by the innovation standard
deviation, given the martingale path limit. -/
theorem scalarUnitRoot_standardBrownian_from_partialSums {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y e : ℤ → Ω → ℝ)
    (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω)
    {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw (seriesLagCovariance P (scalarAsVector e) 0) ν)
    (hConv : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath (scalarAsVector e)) ν) :
    let σ := Real.sqrt (∫ ω, (e 0 ω)^2 ∂P)
    ∃ ν₁ : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν₁ ∧
      WeakConvergesOuter (fun _ => P)
        (fun n ω => σ⁻¹ • normalizedLevelPath (scalarAsVector Y) n ω) ν₁ := by
  let v := ∫ ω, (e 0 ω)^2 ∂P
  let σ := Real.sqrt v
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => σ⁻¹
  let S := seriesLagCovariance P (scalarAsVector e) 0
  let g := brownianSpatialMap A
  have hS (i j : Fin 1) : S i j = v := by
    simp only [S, seriesLagCovariance, neg_zero, scalarAsVector, WithLp.ofLp_toLp, pow_two, v]
  have hA : A * S * Aᵀ = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hVar).ne'
    have hσ₂ : σ ^ 2 = v := Real.sq_sqrt hVar.le
    calc
      (A * S * Aᵀ) i j = (A * S) i 0 * A j 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
      _ = A i 0 * S 0 0 * A j 0 := by rw [Matrix.mul_apply, Fin.sum_univ_one]
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
        change σ⁻¹ * S 0 0 * σ⁻¹ = _
        rw [hS, ← hσ₂, Matrix.one_apply, ite_eq_left hij]
        field_simp
  have hg (p : UnitPath 1) : g p = σ⁻¹ • p := by
    apply lp.ext
    funext z
    have hz : z.2 = 0 := Subsingleton.elim _ _
    change (∑ j : Fin 1, σ⁻¹ * p (z.1,j)) = σ⁻¹ * p z
    rw [Fin.sum_univ_one]
    obtain ⟨t,i⟩ := z
    rw [show i = 0 from hz]
  have hν := vectorBrownianPathLaw_map_matrix (stationaryMDS_lagZero_posSemidef hM) hB A
  have := hB.probability
  let hRaw := hConv.slutsky_of_tendstoInOuterProbability_dist
    (scalar_unitRoot_normalized_paths_close Y e hY hD)
  refine ⟨ν.map g, hA ▸ hν, ?_⟩
  simpa only [hg] using hRaw.map g g.continuous g.continuous.measurable.aemeasurable

end Hansen_METRICS.Ch16

