import Hansen_PSE.Common.Cumulants
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
PSE Chapter 2, Part 3: MGF Uniqueness, Cumulants, Characteristic Functions, and Lower Moments
(Sections 2.23-2.26).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real Complex
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch02

/-! ### Section 2.23: Moment Generating Function -/

/-- PSE Result (2.23 MGF characterizes the distribution).
If `X` (under probability measure `μ`) and `Y` (under probability measure `μ'`) have finite
matching moment generating functions on `(-δ, δ)` for some `δ > 0`, then `μ.map X = μ'.map Y`. -/
theorem result_2_23_mgf_characterizes_distribution {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ')
    {δ : ℝ} (hδ : 0 < δ) (hfin : Ioo (-δ) δ ⊆ integrableExpSet X μ)
    (h : ∀ t ∈ Ioo (-δ) δ, mgf X μ t = mgf Y μ' t) :
    μ.map X = μ'.map Y := by
  have hfinY : Ioo (-δ) δ ⊆ integrableExpSet Y μ' := by
    intro t ht
    have hposX : 0 < mgf X μ t := mgf_pos (hfin ht)
    have hposY : 0 < mgf Y μ' t := by rwa [← h t ht]
    exact (mgf_pos_iff (μ := μ')).mp hposY
  have hintX : Ioo (-δ) δ ⊆ interior (integrableExpSet X μ) :=
    interior_maximal hfin isOpen_Ioo
  have hintY : Ioo (-δ) δ ⊆ interior (integrableExpSet Y μ') :=
    interior_maximal hfinY isOpen_Ioo
  let S : Set ℂ := {z : ℂ | z.re ∈ Ioo (-δ) δ}
  have hAX : AnalyticOnNhd ℂ (complexMGF X μ) S :=
    analyticOnNhd_complexMGF.mono fun z hz => hintX hz
  have hAY : AnalyticOnNhd ℂ (complexMGF Y μ') S :=
    analyticOnNhd_complexMGF.mono fun z hz => hintY hz
  have hS_pre : IsPreconnected S :=
    ((convex_Ioo (-δ) δ).linear_preimage Complex.reLm).isPreconnected
  have h0S : (0 : ℂ) ∈ S := by simp [S, hδ]
  have hfreq_real : ∃ᶠ x : ℝ in 𝓝[≠] 0, complexMGF X μ x = complexMGF Y μ' x := by
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] 0, complexMGF X μ x = complexMGF Y μ' x := by
      have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
      filter_upwards [nhdsWithin_le_nhds hnhds] with x hx
      rw [complexMGF_ofReal, complexMGF_ofReal, h x hx]
    exact hev.frequently
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0, complexMGF X μ z = complexMGF Y μ' z := by
    rw [frequently_iff_seq_forall] at hfreq_real ⊢
    obtain ⟨xs, hxs_lim, hxs_eq⟩ := hfreq_real
    refine ⟨fun n => (xs n : ℂ), ?_, fun n => hxs_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hxs_lim ⊢
    refine ⟨?_, ?_⟩
    · rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.tendsto 0).comp hxs_lim.1
    · filter_upwards [hxs_lim.2] with n hn
      simpa using hn
  have heqS : Set.EqOn (complexMGF X μ) (complexMGF Y μ') S :=
    hAX.eqOn_of_preconnected_of_frequently_eq hAY hS_pre h0S hfreq
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  have : IsProbabilityMeasure (μ'.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  refine Measure.ext_of_charFun ?_
  ext t
  have htI : (t : ℂ) * I ∈ S := by simp [S, hδ]
  rw [← complexMGF_mul_I hX t, ← complexMGF_mul_I hY t]
  exact heqS htI

/-- PSE Theorem 2.17.
If `0 ∈ interior (integrableExpSet X μ)`, then `mgf X μ 0 = 1` and the `m`-th derivative of
`mgf X μ` at `0` equals the raw moment `μ[X ^ m]` for every `m : ℕ`. -/
theorem theorem_2_17 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (h : 0 ∈ interior (integrableExpSet X μ)) :
    mgf X μ 0 = 1 ∧ ∀ m : ℕ, iteratedDeriv m (mgf X μ) 0 = μ[X ^ m] :=
  ⟨mgf_zero, iteratedDeriv_mgf_zero h⟩

/-! ### Section 2.24: Cumulants -/

/-- PSE Result (2.24 cumulants and central moments).
First six cumulants in terms of the expectation `μ[X]`, variance `Var[X; μ]`, and central moments
`μ_k = centralMoment X k μ`, under `0 ∈ interior (integrableExpSet X μ)`. -/
theorem result_2_24_cumulants_central_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X μ 1 = μ[X] ∧
    cumulant X μ 2 = variance X μ ∧
    cumulant X μ 3 = centralMoment X 3 μ ∧
    cumulant X μ 4 = centralMoment X 4 μ - 3 * variance X μ ^ 2 ∧
    cumulant X μ 5 = centralMoment X 5 μ - 10 * centralMoment X 3 μ * variance X μ ∧
    cumulant X μ 6 =
      centralMoment X 6 μ - 15 * centralMoment X 4 μ * variance X μ -
        10 * centralMoment X 3 μ ^ 2 + 30 * variance X μ ^ 3 :=
  ⟨cumulant_one h, cumulant_two h, cumulant_three h, cumulant_four h, cumulant_five h,
   cumulant_six h⟩

/-- PSE Result (2.24 cumulants and central moments).
Inverse polynomial expressions for the 4th through 6th central moments in terms of the cumulants. -/
theorem result_2_24_cumulants_central_moments_inv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h : 0 ∈ interior (integrableExpSet X μ)) :
    centralMoment X 4 μ = cumulant X μ 4 + 3 * cumulant X μ 2 ^ 2 ∧
    centralMoment X 5 μ = cumulant X μ 5 + 10 * cumulant X μ 3 * cumulant X μ 2 ∧
    centralMoment X 6 μ =
      cumulant X μ 6 + 15 * cumulant X μ 4 * cumulant X μ 2 +
        10 * cumulant X μ 3 ^ 2 + 15 * cumulant X μ 2 ^ 3 := by
  have hk2 := cumulant_two h
  have hk3 := cumulant_three h
  have hk4 := cumulant_four h
  have hk5 := cumulant_five h
  have hk6 := cumulant_six h
  refine ⟨by rw [hk4, hk2]; ring, by rw [hk5, hk3, hk2]; ring, by rw [hk6, hk4, hk3, hk2]; ring⟩

/-! ### Section 2.25: Characteristic Function -/

/-- PSE Theorem 2.18.
If `X` is symmetrically distributed about zero (`IdentDistrib X (-X) μ μ`) on a probability
measure space, then its characteristic function is real and equals `∫ ω, cos(t * X ω) ∂μ`. -/
theorem theorem_2_18 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hsym : IdentDistrib X (-X) μ μ) (t : ℝ) :
    charFun (μ.map X) t = ((∫ ω, Real.cos (t * X ω) ∂μ : ℝ) : ℂ) := by
  have hX : AEMeasurable X μ := hsym.aemeasurable_fst
  rw [charFun_apply_real, integral_map hX (by fun_prop)]
  have heuler : (fun ω => Complex.exp (↑t * ↑(X ω) * I)) =
      fun ω => (Real.cos (t * X ω) : ℂ) + (Real.sin (t * X ω) : ℂ) * I := by
    ext ω
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos_real_int : Integrable (fun ω => Real.cos (t * X ω)) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable hX
    · simp [Real.abs_cos_le_one]
  have hsin_real_int : Integrable (fun ω => Real.sin (t * X ω)) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable hX
    · simp [Real.abs_sin_le_one]
  have hcos_int : Integrable (fun ω => (Real.cos (t * X ω) : ℂ)) μ := hcos_real_int.ofReal
  have hsin_int : Integrable (fun ω => (Real.sin (t * X ω) : ℂ) * I) μ :=
    (hsin_real_int.ofReal).mul_const I
  have hcos_cast : (∫ ω, (Real.cos (t * X ω) : ℂ) ∂μ) = ↑(∫ ω, Real.cos (t * X ω) ∂μ) := by
    norm_cast
  have hsin_cast : (∫ ω, (Real.sin (t * X ω) : ℂ) ∂μ) = ↑(∫ ω, Real.sin (t * X ω) ∂μ) := by
    norm_cast
  have hsin_zero : ∫ ω, Real.sin (t * X ω) ∂μ = 0 := by
    let g : ℝ → ℝ := fun x => Real.sin (t * x)
    have hcomp : IdentDistrib (g ∘ X) (g ∘ (-X)) μ μ := hsym.comp (by fun_prop)
    have heq : ∫ ω, g (X ω) ∂μ = ∫ ω, g (-X ω) ∂μ := hcomp.integral_eq
    have hodd : (fun ω => g (-X ω)) = fun ω => -g (X ω) := by
      ext ω
      simp [g, mul_neg, Real.sin_neg]
    rw [hodd, integral_neg] at heq
    linarith
  rw [heuler, integral_add hcos_int hsin_int, integral_mul_const, hcos_cast, hsin_cast, hsin_zero]
  simp

/-! ### Section 2.26: Expectation: Mathematical Details -/

/-- PSE Result (2.26 finiteness of lower moments).
On a finite measure space, `MemLp X r μ` and `s ≤ r` imply `MemLp X s μ`. -/
theorem result_2_26_finiteness_lower_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {s r : ℝ≥0∞}
    (hr : MemLp X r μ) (hsr : s ≤ r) :
    MemLp X s μ :=
  hr.mono_exponent hsr

end Hansen_PSE.Ch02
