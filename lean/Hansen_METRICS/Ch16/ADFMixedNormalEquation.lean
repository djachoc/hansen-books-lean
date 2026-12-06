import Hansen_METRICS.Ch16.ADFRegressionCore
import Hansen_METRICS.Ch16.OuterContinuousReadout
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import Hansen_METRICS.Ch16.DickeyFullerAffineLimit

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.13. The columns of the no-deterministic-term ADF design. -/
abbrev ADFColumn (q : ℕ) := Fin (1+q+DFDeterministic.none.columns)

/-- ECON Theorem 16.13. The normalized Gram and score with their finite coordinate topology. -/
abbrev ADFNormalInput (q : ℕ) := (ADFColumn q → ADFColumn q → ℝ) × (ADFColumn q → ℝ)

/-- ECON Theorem 16.13. The convergence rates used to rescale the level and stationary columns. -/
def adfRateDesign (q n : ℕ) (Y : ℤ → ℝ) : Matrix (Fin n) (ADFColumn q) ℝ :=
  adfDesign q n .none Y * Matrix.diagonal
    (fun j => if j.val = 0 then (n : ℝ)⁻¹ else (Real.sqrt n)⁻¹)

/-- ECON Theorem 16.13. The rescaled ADF normal equation and its innovation right hand side. -/
def adfNormalInputs {Ω : Type*} (q n : ℕ) (Y e : ℤ → Ω → ℝ) (ω : Ω) :
    ADFNormalInput q :=
  let A := adfRateDesign q n (fun t => Y t ω)
  let G : Matrix (ADFColumn q) (ADFColumn q) ℝ := Aᵀ * A
  (G, Aᵀ *ᵥ (fun i : Fin n => e ((i.val : ℤ)+q+1) ω))

/-- ECON Theorem 16.13. Continuous coordinates applied to a vector of mixed-rate coefficients. -/
def adfMixedCoefficients {q : ℕ} (v : ADFColumn q → ℝ) : ℝ × EuclideanSpace ℝ (Fin q) :=
  (v 0, WithLp.toLp 2 fun j => v (adfShortRunColumn q j))

private theorem adfMixedCoefficients_continuous {q : ℕ} :
    Continuous (adfMixedCoefficients (q := q)) :=
  (continuous_apply 0).prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => continuous_apply (adfShortRunColumn q j)))

/-- ECON Theorem 16.13. Extract mixed-rate coefficients by solving the normalized normal equation. -/
def adfReadNormalInputs {q : ℕ}
    (z : ADFNormalInput q) :
    ℝ × EuclideanSpace ℝ (Fin q) :=
  let G : Matrix (ADFColumn q) (ADFColumn q) ℝ := z.1
  adfMixedCoefficients (G⁻¹ *ᵥ z.2)

theorem adfReadNormalInputs_continuousAt {q : ℕ}
    {z : ADFNormalInput q}
    (h : Matrix.det z.1 ≠ 0) : ContinuousAt adfReadNormalInputs z := by
  let A (p : ADFNormalInput q) : Matrix (ADFColumn q) (ADFColumn q) ℝ := p.1
  have hA : Continuous A := continuous_fst
  have hi := (continuousAt_matrix_inv (A z) (by
    rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h)).comp hA.continuousAt
  have hm : Continuous (fun p : ADFNormalInput q =>
      A p *ᵥ p.2) := hA.matrix_mulVec continuous_snd
  exact adfMixedCoefficients_continuous.continuousAt.comp
    (hm.continuousAt.comp (hi.prodMk continuous_snd.continuousAt))

theorem adfReadNormalInputs_measurable {q : ℕ} :
    Measurable (adfReadNormalInputs (q := q)) := by
  apply adfMixedCoefficients_continuous.measurable.comp
  apply measurable_pi_iff.mpr
  intro j
  simp only [Matrix.mulVec, dotProduct]
  have hI : Measurable (fun z : ADFNormalInput q =>
      (show Matrix (ADFColumn q) (ADFColumn q) ℝ from z.1)⁻¹) := Hansen_METRICS.Ch14.measurable_matrix_total_inverse.comp measurable_fst
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp
    ((measurable_pi_apply j).comp hI)).mul ((measurable_pi_apply i).comp measurable_snd)

private theorem adfReadNormalInputs_exact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P β Y e) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → Matrix.det (adfNormalInputs q n Y e ω).1 ≠ 0 →
      adfReadNormalInputs (adfNormalInputs q n Y e ω) =
        let b := adfCoefficient q n .none (fun t => Y t ω)
        ((n : ℝ) * b 0, WithLp.toLp 2 (fun j : Fin q => Real.sqrt n *
          (b (adfShortRunColumn q j) - β j))) := by
  let d (n : ℕ) (j : ADFColumn q) := if j.val = 0 then (n : ℝ)⁻¹ else (Real.sqrt n)⁻¹
  let S (n : ℕ) := Matrix.diagonal (d n)
  filter_upwards [adf_rescaled_null_coefficient_error hD S] with ω hω
  intro n hn hQ
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hnS : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hd (j : ADFColumn q) : d n j ≠ 0 := by
    by_cases h : j.val = 0
    · unfold d
      rw [ite_eq_left h]
      exact inv_ne_zero hnR
    · unfold d
      rw [ite_eq_right h]
      exact inv_ne_zero hnS
  have hS : IsUnit (S n).det := by
    rw [isUnit_iff_ne_zero]
    change (Matrix.diagonal (d n)).det ≠ 0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)
  have hU : IsUnit ((adfRateDesign q n (fun t => Y t ω))ᵀ *
      adfRateDesign q n (fun t => Y t ω)).det := isUnit_iff_ne_zero.mpr hQ
  have h := hω n hS hU
  let A : Matrix (Fin n) (ADFColumn q) ℝ := adfRateDesign q n (fun t => Y t ω)
  let u (i : Fin n) := e ((i.val : ℤ)+q+1) ω
  change (S n)⁻¹ *ᵥ _ = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ u) at h
  change adfMixedCoefficients ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ u)) = _
  rw [← h]
  let b := adfCoefficient q n .none (fun t => Y t ω)
  have hD' (j : ADFColumn q) :
      ((S n)⁻¹ *ᵥ (b - adfNullCoefficient β)) j =
        (d n j)⁻¹ * (b j - adfNullCoefficient β j) := by
    change ((Matrix.diagonal (d n))⁻¹ *ᵥ _) j = _
    rw [Matrix.inv_diagonal, Matrix.mulVec_diagonal]
    have hu : IsUnit (d n) := Pi.isUnit_iff.mpr (fun k => isUnit_iff_ne_zero.mpr (hd k))
    have ht := congrFun (Ring.inverse_mul_cancel (d n) hu) j
    change Ring.inverse (d n) j * d n j = 1 at ht
    have hi : Ring.inverse (d n) j = (d n j)⁻¹ := by
      apply mul_right_cancel₀ (hd j)
      rw [ht, inv_mul_cancel₀ (hd j)]
    rw [hi]
    rfl
  apply Prod.ext
  · change ((S n)⁻¹ *ᵥ (b - adfNullCoefficient β)) 0 = (n : ℝ) * b 0
    simp [hD', d, adfNullCoefficient_level]
  · apply PiLp.ext
    intro j
    change ((S n)⁻¹ *ᵥ (b - adfNullCoefficient β)) (adfShortRunColumn q j) = _
    rw [hD', adfNullCoefficient_short_run]
    have hi : d n (adfShortRunColumn q j) = (Real.sqrt n)⁻¹ := by
      simp only [d, adfShortRunColumn, Nat.succ_ne_zero, ite_false]
    rw [hi, inv_inv]

/-- ECON Theorem 16.13. The mixed-rate estimator follows from joint weak convergence of
the rescaled normal equations to an almost surely nonsingular limit. -/
theorem adf_mixed_limit_from_normalInputs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P β Y e)
    {ν : Measure (ADFNormalInput q)}
    [IsProbabilityMeasure ν]
    (h : WeakConvergesOuter (fun _ => P) (fun n => adfNormalInputs q n Y e) ν)
    (hm : ∀ n, Measurable (adfNormalInputs q n Y e))
    (hν : ∀ᵐ z ∂ν, Matrix.det z.1 ≠ 0) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let b := adfCoefficient q n .none (fun t => Y t ω)
      ((n : ℝ) * b 0, WithLp.toLp 2 (fun j : Fin q => Real.sqrt n *
        (b (adfShortRunColumn q j) - β j)))) (ν.map adfReadNormalInputs) := by
  let R := adfReadNormalInputs (q := q)
  let _ : IsProbabilityMeasure (ν.map R) :=
    (Measure.isProbabilityMeasure_map_iff adfReadNormalInputs_measurable.aemeasurable).mpr inferInstance
  have hr := outer_weakConverges_ae_continuous_readout h adfReadNormalInputs_measurable
    (fun n => adfReadNormalInputs_measurable.comp (hm n)) (hν.mono fun _ hz =>
      adfReadNormalInputs_continuousAt hz)
  let V : Set (ADFNormalInput q) :=
    {z | Matrix.det z.1 = 0}
  have hV : IsClosed V := isClosed_eq (show Continuous (fun z : ADFNormalInput q => Matrix.det z.1) from
    (show Continuous (fun z : ADFNormalInput q => (z.1 : Matrix (ADFColumn q) (ADFColumn q) ℝ)) from
      continuous_fst).matrix_det) continuous_const
  have hV₀ : ν V = 0 := by
    have hh := ae_iff.mp hν
    simpa only [V, not_not] using hh
  have hL := limsup_outerMeasureStar_preimage_isClosed_le h hV
  rw [hV₀] at hL
  apply hr.slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have ht : ∀ᶠ n : ℕ in atTop, P.outerMeasureStar (adfNormalInputs q n Y e ⁻¹' V) <
      ENNReal.ofReal η :=
    eventually_lt_of_limsup_lt (hL.trans_lt (ENNReal.ofReal_pos.2 hη))
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n ht hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply ENNReal.toReal_lt_of_lt_ofReal
  refine (measure_mono_ae ?_).trans_lt ((measure_le_outerMeasureStar P _).trans_lt ht)
  filter_upwards [adfReadNormalInputs_exact hD] with ω hw hbad
  by_contra hgood
  have hEq := hw n hn hgood
  change ε ≤ dist (adfReadNormalInputs (adfNormalInputs q n Y e ω)) _ at hbad
  rw [hEq, dist_self] at hbad
  exact hε.not_ge hbad

end Hansen_METRICS.Ch16


