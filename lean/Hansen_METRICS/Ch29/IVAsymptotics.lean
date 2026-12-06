import Hansen_PSE.Ch10.AsymptoticNormalityAndVariance
import StatLean.AsymptoticStatistics.EmpiricalProcess.TriangularLindeberg
import StatLean.AsymptoticStatistics.ForMathlib.GaussianMGF
import Mathlib.Analysis.Matrix.MeasurableSpace

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch29

private theorem inverseSquareRoot_covariance_unit {k : ℕ}
    {Q Ωmat : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosDef) (hΩ : Ωmat.PosDef) :
    let V := Q⁻¹ * Ωmat * Q⁻¹
    let W := (CFC.sqrt V)⁻¹ * Q⁻¹
    W * Ωmat * Wᵀ = 1 := by
  let V := Q⁻¹ * Ωmat * Q⁻¹
  let D := CFC.sqrt V
  let R := D⁻¹
  have hQi : Q⁻¹ᵀ = Q⁻¹ := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.inv.1
  have hQiInj : Function.Injective (Q⁻¹).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hQ.inv.isUnit
  have hV : V.PosDef := by
    have h := hΩ.conjTranspose_mul_mul_same hQiInj
    simpa only [conjTranspose_eq_transpose_of_trivial, hQi] using h
  have hDpsd : D.PosSemidef := (CFC.sqrt_nonneg V).posSemidef
  have hDsym : Dᵀ = D := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hDpsd.isHermitian
  have hRsym : Rᵀ = R := by
    change D⁻¹ᵀ = D⁻¹
    rw [transpose_nonsing_inv, hDsym]
  have hDsq : D * D = V := by
    change CFC.sqrt V * CFC.sqrt V = V
    rw [← sq, CFC.sq_sqrt V hV.posSemidef.nonneg]
  have hDdet : IsUnit D.det := by
    rw [isUnit_iff_ne_zero]
    intro hz
    have hdet := congrArg Matrix.det hDsq
    rw [det_mul, hz, zero_mul] at hdet
    exact hV.det_pos.ne' hdet.symm
  change (R * Q⁻¹) * Ωmat * (R * Q⁻¹)ᵀ = 1
  rw [transpose_mul, hQi, hRsym]
  calc
    _ = R * V * R := by dsimp [V]; noncomm_ring
    _ = (R * D) * (D * R) := by rw [← hDsq]; noncomm_ring
    _ = 1 := by
      rw [show R * D = 1 from nonsing_inv_mul _ hDdet,
          show D * R = 1 from mul_nonsing_inv _ hDdet, mul_one]

/-- ECON Theorem 29.4. The high-level Lasso IV and split-sample IV limit. A
consistent fitted-instrument Gram and negligible first-stage score error
carry the rowwise Lindeberg limit to the variance-standardized estimator. -/
theorem theorem_29_4 {Ζ Ξ : Type*} [MeasurableSpace Ζ] [MeasurableSpace Ξ]
    (P : Measure Ζ) (μ : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {k : ℕ} (Z : ℕ → Ξ → Ζ) (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hlaw : μ.map (Z 0) = P)
    (g : ℕ → Ζ → EuclideanSpace ℝ (Fin k)) (hg : ∀ n, Measurable (g n))
    (hg₂ : ∀ n, MemLp (g n) 2 P)
    (hmean : ∀ n, (∫ z, g n z ∂P) = 0)
    (Q Ωmat : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef) (hΩ : Ωmat.PosDef)
    (hCov : Tendsto (centeredCovMatrix P g) atTop (𝓝 Ωmat))
    (hLin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        ∫⁻ z in {z | ε * Real.sqrt n < ‖centeredVectorRow P g n z‖},
          ENNReal.ofReal (‖centeredVectorRow P g n z‖ ^ 2) ∂P) atTop (𝓝 0))
    (A : ℕ → Ξ → Matrix (Fin k) (Fin k) ℝ) (hAm : ∀ n, Measurable (A n))
    (hA : TendstoInMeasure μ A atTop (fun _ => Q))
    (rem : ℕ → Ξ → EuclideanSpace ℝ (Fin k)) (hRemM : ∀ n, AEMeasurable (rem n) μ)
    (hRem : TendstoInMeasure μ rem atTop (fun _ => 0)) :
    let V := Q⁻¹ * Ωmat * Q⁻¹
    let R := (CFC.sqrt V)⁻¹
    let score := fun (n : ℕ) (ξ : Ξ) =>
      (Real.sqrt n)⁻¹ • ∑ i : Fin n, g n (Z i.val ξ)
    TendstoInDistribution
      (fun n ξ => WithLp.toLp 2 ((R * (A n ξ)⁻¹) *ᵥ (score n ξ + rem n ξ).ofLp))
      atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun _ => μ) (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  let V := Q⁻¹ * Ωmat * Q⁻¹
  let R := (CFC.sqrt V)⁻¹
  let score := fun (n : ℕ) (ξ : Ξ) => (Real.sqrt n)⁻¹ • ∑ i : Fin n, g n (Z i.val ξ)
  let f := fun p : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin k) ℝ =>
    WithLp.toLp 2 ((R * p.2) *ᵥ p.1.ofLp)
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    change Continuous (fun p : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin k) ℝ =>
      fun j => ∑ l, (∑ a, R j a * p.2 a l) * p.1.ofLp l)
    fun_prop
  have hs : TendstoInDistribution score atTop (id : EuclideanSpace ℝ (Fin k) → _)
      (fun _ => μ) (multivariateGaussian 0 Ωmat) := by
    simpa only [score, centeredVectorRow, hmean, sub_zero] using
      tendstoInDistribution_triangular_iid_lindeberg P μ Z hZ hindep hident hlaw g hg hg₂ hCov hLin
  have hSum : TendstoInDistribution (fun n ξ => score n ξ + rem n ξ) atTop
      (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => μ) (multivariateGaussian 0 Ωmat) := by
    have hh := hs.add_of_tendstoInMeasure_const hRem hRemM
    exact hh.congr (fun _ => .of_forall fun _ => rfl) (.of_forall fun x => add_zero x)
  have hInv := Hansen_PSE.Ch10.tendstoInMeasure_matrix_inv
    ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit) hA
  have hMeasInv : Measurable (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hInvM : ∀ n, AEMeasurable (fun ξ => (A n ξ)⁻¹) μ :=
    fun n => (hMeasInv.comp (hAm n)).aemeasurable
  have hStd := hSum.continuous_comp_prodMk_of_tendstoInMeasure_const hf hInv hInvM
  have hMap :
      (multivariateGaussian 0 Ωmat).map (fun x => f (id x, Q⁻¹)) =
        multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ) := by
    change (multivariateGaussian 0 Ωmat).map (matrixToEuclideanCLMRect (R * Q⁻¹)) = _
    rw [multivariateGaussian_map_rectangular (R * Q⁻¹) 0 hΩ.posSemidef, map_zero]
    congr 1
    exact inverseSquareRoot_covariance_unit hQ hΩ
  refine ⟨hStd.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have ht := hStd.tendsto
  have hpm : (⟨(multivariateGaussian 0 Ωmat).map (fun x => f (id x, Q⁻¹)),
        ⟨by rw [Measure.map_apply_of_aemeasurable hStd.aemeasurable_limit MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ), inferInstance⟩ :=
    Subtype.ext hMap
  rw [hpm] at ht
  simpa only [Measure.map_id] using ht

/-- ECON Theorem 29.4. The first-stage score remainder (29.40): if the first-stage
coefficient error has `ℓ¹` norm `O_p(aₙ)`, the scaled instrument score
`n^{-1/2} Z'e` has sup norm `O_p(bₙ)`, and `aₙ bₙ → 0` (for Lasso IV,
`aₙ = ‖Γ‖₀ √(log p / n)`, `bₙ = √(log p)`, so `aₙ bₙ → 0` is (29.19)), then
`(Γ̂ - Γ)' n^{-1/2} Z'e → 0` in probability, which is the remainder hypothesis
`hRem` of `theorem_29_4` (one coordinate). -/
theorem theorem_29_4_first_stage_remainder {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (p : ℕ → ℕ) (δ s : ∀ n, Ξ → Fin (p n) → ℝ) (a b : ℕ → ℝ)
    (hδ : Hansen_PSE.Common.BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => ∑ j, |δ n ω j|) atTop a)
    (hs : Hansen_PSE.Common.BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => ⨆ j, |s n ω j|) atTop b)
    (hab : Tendsto (fun n => a n * b n) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => ∑ j, δ n ω j * s n ω j) atTop (fun _ => 0) := by
  have hprod := hδ.mul hs
  have hlo : Hansen_PSE.Common.IsLittleOpF (fun _ : ℕ => μ)
      (fun n ω => (∑ j, |δ n ω j|) * ⨆ j, |s n ω j|) atTop (fun _ => (1 : ℝ)) :=
    hprod.isLittleOpF_of_tendsto_ratio (Eventually.of_forall fun _ => one_pos)
      (by simpa only [div_one] using hab)
  have hbd : ∀ n ω, |∑ j, δ n ω j * s n ω j| ≤ (∑ j, |δ n ω j|) * ⨆ j, |s n ω j| := by
    intro n ω
    calc
      |∑ j, δ n ω j * s n ω j| ≤ ∑ j, |δ n ω j| * |s n ω j| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => δ n ω j * s n ω j) Finset.univ
      _ ≤ ∑ j, |δ n ω j| * ⨆ k, |s n ω k| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (le_ciSup (f := fun k => |s n ω k|) (Set.finite_range _).bddAbove j) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have h := hlo (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_one, mul_one, Real.norm_eq_abs]
  calc
    ε / 2 < ε := half_lt_self hε
    _ ≤ |∑ j, δ n ω j * s n ω j| := hω
    _ ≤ _ := (hbd n ω).trans (le_abs_self _)

end Hansen_METRICS.Ch29
