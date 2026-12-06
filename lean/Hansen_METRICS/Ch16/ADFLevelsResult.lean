import Hansen_METRICS.Ch16.ADFAsymptotics
import Hansen_METRICS.Ch16.ADFLevelsLimit
import Hansen_METRICS.Ch16.DickeyFullerLimitSupport

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem adf_levels_from_mixed_rate {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (beta : Fin q → ℝ) (Y : ℤ → Ω → ℝ)
    {V : Matrix (Fin q) (Fin q) ℝ} (hV : V.PosSemidef)
    (ν : Measure (UnitPath 1 × EuclideanSpace ℝ (Fin q))) (a : ℝ)
    (hB : IsVectorBrownianPathLaw 1 (ν.map Prod.fst))
    (hS : ν.map Prod.snd = multivariateGaussian 0 V)
    (hW : WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
      let b := adfCoefficient q n .none (fun t => Y t ω)
      ((n : ℝ)*b 0, WithLp.toLp 2 (fun j : Fin q => Real.sqrt n *
        (b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j))))
      (ν.map (fun z => (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2)))) :
    let G := ARLevelDifferenceMatrix q
    let h₁ : Fin (q+1) → ℝ := fun j => if j.val = 0 then 1 else 0
    WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
      let b := adfCoefficient q n .none (fun t => Y t ω)
      let d : Fin q → ℝ := fun j => b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j
      WithLp.toLp 2 (fun j => Real.sqrt n * (h₁ j * b 0 + (G *ᵥ d) j)))
      (multivariateGaussian 0 (G * V * Gᵀ)) := by
  intro G h₁
  let E := UnitPath 1 × EuclideanSpace ℝ (Fin q)
  let F := ℝ × EuclideanSpace ℝ (Fin q)
  let r (z : E) : F := (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2)
  obtain ⟨g, hg, hgEq⟩ := exists_scalarPathSquareIntegral_extension
  let r' (z : E) : F := (a * dfLimitNumerator .none z.1 / g z.1,z.2)
  have hNum : Measurable (dfLimitNumerator .none) := by
    let one : UnitTime := ⟨1, by simp [UnitTime]⟩
    have hEval : Continuous (fun p : UnitPath 1 => p (one,0)) :=
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (one,0)).continuous
    have hVal (p : UnitPath 1) : unitPathCoordinate p 0 1 = p (one,0) := by
      simp [unitPathCoordinate, one, UnitTime]
    change Measurable (fun p : UnitPath 1 => (unitPathCoordinate p 0 1 ^ 2 - 1) / 2)
    simp only [hVal]
    exact ((hEval.measurable.pow_const 2).sub measurable_const).div_const _
  have hr' : Measurable r' :=
    ((measurable_const.mul (hNum.comp measurable_fst)).div (hg.measurable.comp measurable_fst)).prodMk
      measurable_snd
  have hPaths : ∀ᵐ z ∂ν, z.1 ∈ measurableUnitPaths 1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hB.continuous_paths.mono fun _ hp j => (hp j).measurable)
  have hReadout : r =ᵐ[ν] r' := hPaths.mono fun z hz => by simp [r, r', hgEq hz]
  have hPr : IsProbabilityMeasure (ν.map Prod.snd) := by
    rw [hS]
    infer_instance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp hPr
  have hReadoutMap : ν.map r = ν.map r' := Measure.map_congr hReadout
  have : IsProbabilityMeasure (ν.map r) := by
    rw [hReadoutMap]
    exact (Measure.isProbabilityMeasure_map_iff hr'.aemeasurable).mpr inferInstance
  have hCov : (ν.map r).map Prod.snd = multivariateGaussian 0 V := by
    rw [hReadoutMap, Measure.map_map measurable_snd hr']
    exact hS
  have h := adf_levels_transfer hV hCov hW
  convert h using 1
  funext n ω
  let b := adfCoefficient q n .none (fun t => Y t ω)
  let d : Fin q → ℝ := fun j => b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j
  let s := Real.sqrt (n : ℝ)
  have hs : s⁻¹ * (n : ℝ) = s := by
    have hs2 : s * s = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [← hs2, ← mul_assoc]
    by_cases hZero : s = 0
    · simp [hZero]
    · simp [hZero]
  apply PiLp.ext
  intro j
  change s * (h₁ j * b 0 + (G *ᵥ d) j) =
    s⁻¹ * (h₁ j * ((n : ℝ) * b 0)) + (G *ᵥ (s • d)) j
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  calc
    _ = (s⁻¹ * (n : ℝ)) * (h₁ j * b 0) + s * (G *ᵥ d) j := by rw [hs, mul_add]
    _ = _ := by ring

/-- ECON Result (16.12 asymptotic normality of levels AR(p) estimator).
The stationary coordinates determine the rank-deficient levels limit. -/
theorem result_16_12_asymptotic_normality_levels_ar {q : ℕ} (beta : Fin q → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P beta Y e)
    (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s)
    (hV : (ARShortRunCovariance P q Y e).PosDef) :
    let G := ARLevelDifferenceMatrix q
    let V := ARShortRunCovariance P q Y e
    let h₁ : Fin (q+1) → ℝ := fun j => if j.val = 0 then 1 else 0
    let C := G * V * Gᵀ
    WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
      let b := adfCoefficient q n .none (fun t => Y t ω)
      let d : Fin q → ℝ := fun j => b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j
      WithLp.toLp 2 (fun j => Real.sqrt n * (h₁ j * b 0 + (G *ᵥ d) j)))
      (multivariateGaussian 0 C) ∧ C.rank = q ∧
    (∀ {s : ℕ} (R : Matrix (Fin s) (Fin (q+1)) ℝ), R.rank = s →
      ((R * C * Rᵀ).PosDef ↔ (fun _ : Fin (q+1) => (1 : ℝ)) ∉ Set.range (Rᵀ).mulVec)) := by
  obtain ⟨ν, hB, hS, hW⟩ := theorem_16_13 beta Y e F hM hVar hY hD hCausal hMom
  exact ⟨adf_levels_from_mixed_rate beta Y hV.posSemidef ν _ hB hS hW,
    arLevelCovariance_rank_restrictions hV⟩

/-- ECON Theorem 16.13.
Under the hypotheses of Theorem 16.13 the short-run sandwich covariance
`V = Q⁻¹ Ω Q⁻¹` is positive semidefinite. No extra positivity premise is needed. -/
theorem theorem_16_13_covariance_posSemidef {q : ℕ} {beta : Fin q → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ ‹MeasurableSpace Ω›}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P beta Y e)
    (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s) :
    (ARShortRunCovariance P q Y e).PosSemidef := by
  obtain ⟨W, hW, hEq⟩ := adf_score_has_martingale_version hM hY hD hCausal hMom
  let X : Ω → Fin q → ℝ := fun ω j => differenceLags q Y 0 ω j * e 0 ω
  have hX : ∀ j, MemLp (fun ω => X ω j) 2 P := by
    intro j
    have h1 : MemLp (fun ω => EuclideanSpace.proj (𝕜 := ℝ) (j.succ : Fin (q+1)) (W 0 ω)) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (j.succ : Fin (q+1))).comp_memLp' (hW.square_integrable 0)
    refine h1.ae_eq ?_
    filter_upwards [hEq 0] with ω hω
    rw [hω]
    simp [adfInnovationScore, X]
  have hΩ := (Ch02.gramMatrix_posSemidef hX).2.2
  let Q : Matrix (Fin q) (Fin q) ℝ := fun i j =>
    ∫ ω, differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P
  have hQT : Qᵀ = Q := by
    ext i j
    change (∫ ω, differenceLags q Y 0 ω j * differenceLags q Y 0 ω i ∂P) =
      ∫ ω, differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P
    congr 1
    funext ω
    ring
  have hQi : (Q⁻¹)ᴴ = Q⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hQT]
  have h := hΩ.mul_mul_conjTranspose_same Q⁻¹
  rw [hQi] at h
  have hΩeq : Ch02.gramMatrix P X = (fun i j =>
      ∫ ω, differenceLags q Y 0 ω i * differenceLags q Y 0 ω j * e 0 ω ^ 2 ∂P :
        Matrix (Fin q) (Fin q) ℝ) := by
    ext i j
    simp only [Ch02.gramMatrix, Matrix.of_apply, X]
    congr 1
    funext ω
    ring
  rw [hΩeq] at h
  exact h

/-- ECON Result (16.12 asymptotic normality of levels AR(p) estimator).
The levels limit (16.9) under the hypotheses of Theorem 16.13 alone: the
positive-definiteness premise `hV` of the main statement is needed only for the
rank and restriction claims, not for the convergence. -/
theorem result_16_12_asymptotic_normality_levels_ar_semidef {q : ℕ} (beta : Fin q → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P beta Y e)
    (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s) :
    let G := ARLevelDifferenceMatrix q
    let V := ARShortRunCovariance P q Y e
    let h₁ : Fin (q+1) → ℝ := fun j => if j.val = 0 then 1 else 0
    V.PosSemidef ∧
    WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
      let b := adfCoefficient q n .none (fun t => Y t ω)
      let d : Fin q → ℝ := fun j => b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j
      WithLp.toLp 2 (fun j => Real.sqrt n * (h₁ j * b 0 + (G *ᵥ d) j)))
      (multivariateGaussian 0 (G * V * Gᵀ)) := by
  intro G V h₁
  have hV : V.PosSemidef := theorem_16_13_covariance_posSemidef hM hY hD hCausal hMom
  obtain ⟨ν, hB, hS, hW⟩ := theorem_16_13 beta Y e F hM hVar hY hD hCausal hMom
  exact ⟨hV, adf_levels_from_mixed_rate beta Y hV ν _ hB hS hW⟩

end Hansen_METRICS.Ch16
