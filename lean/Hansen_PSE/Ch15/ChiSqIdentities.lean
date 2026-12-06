import Hansen_PSE.Ch15.DefsAndFixedWeight
import Hansen_PSE.Common.NoncentralChiSq
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
PSE Chapter 15, Part 2: Chi-Square Reciprocal Moments, Series for J_K, and Density Recurrence.

Formalizes Sections 15.5 and 15.9 chi-square identities of Hansen (2022):
- `result_15_9_inverse_central_chi_square_moment` (+ `gammaPDFReal_chiSq_inv_mul`),
- `theorem_15_5` (+ `integrable_and_hasSum_invQuadMoment`),
- `result_15_9_noncentral_chi_square_density` (+ `summable_ncChiSqDensity`,
  `noncentralChiSquared_eq_withDensity_ncChiSqDensity`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology Nat RealInnerProductSpace

namespace Hansen_PSE.Ch15

/-! ### Result 15.9 (Inverse Central Chi-Square Moment) -/

/-- PSE Result (15.9 inverse central chi-square moment).
Pointwise chi-square density identity for `r > 2` and `x > 0`:
`x⁻¹ * f_r(x) = (r - 2)⁻¹ * f_{r - 2}(x)`. -/
theorem gammaPDFReal_chiSq_inv_mul {r : ℝ} (hr : 2 < r) {x : ℝ} (hx : 0 < x) :
    x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x =
      (r - 2)⁻¹ * gammaPDFReal ((r - 2) / 2) (1 / 2) x := by
  have hr2 : 0 < (r - 2) / 2 := by linarith
  have hG : Real.Gamma (r / 2) = ((r - 2) / 2) * Real.Gamma ((r - 2) / 2) := by
    have h1 : r / 2 = (r - 2) / 2 + 1 := by ring
    rw [h1, Real.Gamma_add_one hr2.ne']
  have hpow12 : (1 / 2 : ℝ) ^ (r / 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((r - 2) / 2) := by
    have h1 : r / 2 = 1 + (r - 2) / 2 := by ring
    rw [h1, Real.rpow_add (by norm_num), Real.rpow_one]
  have hpowx : x⁻¹ * x ^ (r / 2 - 1) = x ^ ((r - 2) / 2 - 1) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
    congr 1; ring
  rw [gammaPDFReal, gammaPDFReal, ite_eq_left hx.le, ite_eq_left hx.le, hG, hpow12]
  have hGr : Real.Gamma ((r - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hr2).ne'
  have hr_ne : r - 2 ≠ 0 := by linarith
  calc
    x⁻¹ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((r - 2) / 2) /
        (((r - 2) / 2) * Real.Gamma ((r - 2) / 2)) *
        x ^ (r / 2 - 1) * Real.exp (-(1 / 2 * x)))
      = ((1 / 2 : ℝ) / ((r - 2) / 2)) *
          ((1 / 2 : ℝ) ^ ((r - 2) / 2) / Real.Gamma ((r - 2) / 2)) *
          (x⁻¹ * x ^ (r / 2 - 1)) * Real.exp (-(1 / 2 * x)) := by
          field_simp [hGr, hr_ne]
    _ = (r - 2)⁻¹ *
          ((1 / 2 : ℝ) ^ ((r - 2) / 2) / Real.Gamma ((r - 2) / 2) *
            x ^ ((r - 2) / 2 - 1) * Real.exp (-(1 / 2 * x))) := by
          rw [hpowx]
          field_simp [hr_ne]

/-- PSE Result (15.9 inverse central chi-square moment).
For `r : ℕ` with `3 ≤ r`, `x ↦ x⁻¹` is integrable under `chiSquared r` with expectation
`1 / (r - 2)`, and the chi-square density satisfies
`x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x = (r - 2)⁻¹ * gammaPDFReal ((r - 2) / 2) (1 / 2) x`
for all `x > 0`. -/
theorem result_15_9_inverse_central_chi_square_moment {r : ℕ} (hr : 3 ≤ r) :
    (∀ x : ℝ, 0 < x →
      x⁻¹ * gammaPDFReal ((r : ℝ) / 2) (1 / 2) x =
        ((r : ℝ) - 2)⁻¹ * gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2) x) ∧
    Integrable (fun x : ℝ => x⁻¹) (StatLean.MultipleTesting.chiSquared r) ∧
    (∫ x : ℝ, x⁻¹ ∂(StatLean.MultipleTesting.chiSquared r)) = 1 / ((r : ℝ) - 2) := by
  have hr_real : (2 : ℝ) < r := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr2 : 0 < ((r : ℝ) - 2) / 2 := by linarith
  have hr0 : 0 < (r : ℝ) / 2 := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hdens : ∀ x : ℝ, 0 < x →
      x⁻¹ * gammaPDFReal ((r : ℝ) / 2) (1 / 2) x =
        ((r : ℝ) - 2)⁻¹ * gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2) x :=
    fun x hx => gammaPDFReal_chiSq_inv_mul hr_real hx
  have hgpdf_meas : Measurable (gammaPDF ((r : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((r : ℝ) / 2) (1 / 2)).ennreal_ofReal
  have hgpdf2_meas : Measurable (gammaPDF (((r : ℝ) - 2) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2)).ennreal_ofReal
  have hgpdf_lt : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF ((r : ℝ) / 2) (1 / 2) x < ⊤ :=
    ae_of_all _ fun x => by rw [gammaPDF]; exact ENNReal.ofReal_lt_top
  have hgpdf2_lt : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF (((r : ℝ) - 2) / 2) (1 / 2) x < ⊤ :=
    ae_of_all _ fun x => by rw [gammaPDF]; exact ENNReal.ofReal_lt_top
  have hae_vol : (fun x : ℝ => x⁻¹ * gammaPDFReal ((r : ℝ) / 2) (1 / 2) x) =ᵐ[volume]
      fun x : ℝ => ((r : ℝ) - 2)⁻¹ * gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2) x := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [h0] with x hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simp [gammaPDFReal, not_le.mpr hneg]
    · exact False.elim (hx rfl)
    · exact hdens x hpos
  have hint_rhs : Integrable
      (fun x : ℝ => ((r : ℝ) - 2)⁻¹ * gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2) x) volume := by
    have hprob : IsProbabilityMeasure (gammaMeasure (((r : ℝ) - 2) / 2) (1 / 2)) :=
      isProbabilityMeasure_gammaMeasure hr2 h12
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (gammaMeasure (((r : ℝ) - 2) / 2) (1 / 2)) :=
      integrable_const 1
    rw [gammaMeasure, integrable_withDensity_iff hgpdf2_meas hgpdf2_lt] at h1
    have h1' : Integrable (gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2)) volume := by
      refine h1.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [one_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr2 h12 x)]
    exact h1'.const_mul (((r : ℝ) - 2)⁻¹)
  have hint_lhs : Integrable
      (fun x : ℝ => x⁻¹ * gammaPDFReal ((r : ℝ) / 2) (1 / 2) x) volume :=
    hint_rhs.congr hae_vol.symm
  have hint_chi : Integrable (fun x : ℝ => x⁻¹) (StatLean.MultipleTesting.chiSquared r) := by
    rw [StatLean.MultipleTesting.chiSquared, gammaMeasure,
      integrable_withDensity_iff hgpdf_meas hgpdf_lt]
    refine hint_lhs.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr0 h12 x)]
  refine ⟨hdens, hint_chi, ?_⟩
  rw [StatLean.MultipleTesting.chiSquared, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hgpdf_meas hgpdf_lt]
  have hsmul : (fun x : ℝ => (gammaPDF ((r : ℝ) / 2) (1 / 2) x).toReal • x⁻¹) =
      fun x : ℝ => x⁻¹ * gammaPDFReal ((r : ℝ) / 2) (1 / 2) x := by
    ext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr0 h12 x), smul_eq_mul, mul_comm]
  rw [hsmul, integral_congr_ae hae_vol, integral_const_mul]
  have hint1 : ∫ x : ℝ, gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2) x = 1 := by
    have hprob : IsProbabilityMeasure (gammaMeasure (((r : ℝ) - 2) / 2) (1 / 2)) :=
      isProbabilityMeasure_gammaMeasure hr2 h12
    have hu : ∫ _ : ℝ, (1 : ℝ) ∂(gammaMeasure (((r : ℝ) - 2) / 2) (1 / 2)) = 1 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hgpdf2_meas hgpdf2_lt] at hu
    have h1 : (fun x : ℝ => (gammaPDF (((r : ℝ) - 2) / 2) (1 / 2) x).toReal • (1 : ℝ)) =
        gammaPDFReal (((r : ℝ) - 2) / 2) (1 / 2) := by
      ext x
      rw [smul_eq_mul, mul_one, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr2 h12 x)]
    rwa [h1] at hu
  rw [hint1, mul_one, one_div]

/-- PSE Result (15.9 inverse central chi-square moment).
Converse (sharpness of `r > 2`): for `r ∈ {1, 2}`, `x ↦ x⁻¹` is not integrable under
`chiSquared r`, i.e. `E[1 / Q] = +∞` for `Q ∼ χ²_r`. -/
theorem result_15_9_inverse_central_chi_square_moment_not_integrable {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    ¬ Integrable (fun x : ℝ => x⁻¹) (StatLean.MultipleTesting.chiSquared r) := by
  intro hint
  have hr0 : (0 : ℝ) < (r : ℝ) / 2 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hgpdf_meas : Measurable (gammaPDF ((r : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((r : ℝ) / 2) (1 / 2)).ennreal_ofReal
  have hgpdf_lt : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF ((r : ℝ) / 2) (1 / 2) x < ⊤ :=
    ae_of_all _ fun x => by rw [gammaPDF]; exact ENNReal.ofReal_lt_top
  rw [StatLean.MultipleTesting.chiSquared, gammaMeasure,
    integrable_withDensity_iff hgpdf_meas hgpdf_lt] at hint
  have hint' : IntegrableOn (fun x : ℝ => x⁻¹ * gammaPDFReal ((r : ℝ) / 2) (1 / 2) x)
      (Ioc 0 1) := by
    refine (hint.congr (ae_of_all _ fun x => ?_)).integrableOn
    dsimp only
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr0 h12 x)]
  have hG : 0 < Real.Gamma ((r : ℝ) / 2) := Real.Gamma_pos_of_pos hr0
  have hA : 0 < (1 / 2 : ℝ) ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) := by positivity
  have hbound : ∀ x ∈ Ioc (0 : ℝ) 1,
      ((1 / 2 : ℝ) ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ))) * x⁻¹ ≤
        x⁻¹ * gammaPDFReal ((r : ℝ) / 2) (1 / 2) x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hpow : 1 ≤ x ^ ((r : ℝ) / 2 - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by
        have : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
        linarith)
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 * x)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hgp : (1 / 2 : ℝ) ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) ≤
        gammaPDFReal ((r : ℝ) / 2) (1 / 2) x := by
      rw [gammaPDFReal, ite_eq_left hx0.le]
      calc (1 / 2 : ℝ) ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ))
          = (1 / 2 : ℝ) ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) * 1 *
              Real.exp (-(1 / 2 : ℝ)) := by rw [mul_one]
        _ ≤ (1 / 2 : ℝ) ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) * x ^ ((r : ℝ) / 2 - 1) *
              Real.exp (-(1 / 2 * x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hA.le) hexp (Real.exp_pos _).le
              (mul_nonneg hA.le (Real.rpow_nonneg hx0.le _))
    rw [mul_comm _ x⁻¹]
    exact mul_le_mul_of_nonneg_left hgp (inv_nonneg.mpr hx0.le)
  set C : ℝ := (1 / 2 : ℝ) ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ))
    with hC_def
  have hC : 0 < C := by positivity
  have h1 : IntegrableOn (fun x : ℝ => C * x⁻¹) (Ioc 0 1) := by
    refine hint'.mono' (measurable_inv.const_mul C).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hC (inv_pos.mpr hx0))]
    exact hbound x hx
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
    have h2 := h1.const_mul C⁻¹
    have hfun : (fun x : ℝ => C⁻¹ * (C * x⁻¹)) = fun x : ℝ => x⁻¹ := by
      funext x
      rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rwa [hfun] at h2
  have hII : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h | h
  · norm_num at h
  · exact h (by simp)

/-! ### Theorem 15.5 (Series for J_K, Integrability, and Strict Positivity) -/

/-- PSE Theorem 15.5.
Poisson weights `w_i(λ)` sum to `1` for any `λ : ℝ` (`0 ≤ λ`). -/
theorem hasSum_poissonWeight {lam : ℝ} (_hlam : 0 ≤ lam) :
    HasSum (poissonWeight lam) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (lam / 2)).mul_left (Real.exp (-lam / 2))
  have hval : Real.exp (-lam / 2) * NormedSpace.exp (lam / 2) = 1 := by
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hval] at h
  refine h.congr_fun fun i => ?_
  simp only [poissonWeight, mul_div_assoc]

/-- PSE Theorem 15.5.
Nonnegativity of `poissonWeight lam i` when `0 ≤ lam`. -/
theorem poissonWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) :
    0 ≤ poissonWeight lam i := by
  unfold poissonWeight
  have : 0 ≤ lam / 2 := by linarith
  positivity

private lemma lintegral_inv_chiSquared {r : ℕ} (hr : 3 ≤ r) :
    ∫⁻ q : ℝ, ENNReal.ofReal q⁻¹ ∂(StatLean.MultipleTesting.chiSquared r) =
      ENNReal.ofReal (1 / ((r : ℝ) - 2)) := by
  have hprob : IsProbabilityMeasure (StatLean.MultipleTesting.chiSquared r) := by
    change IsProbabilityMeasure (Hansen_PSE.Common.chiSquared r)
    have : NeZero r := ⟨by omega⟩
    infer_instance
  obtain ⟨_, hint, hval⟩ := result_15_9_inverse_central_chi_square_moment hr
  have hae_nn : ∀ᵐ q : ℝ ∂(StatLean.MultipleTesting.chiSquared r), 0 ≤ q⁻¹ := by
    have h0 : StatLean.MultipleTesting.chiSquared r (Iic 0) = 0 :=
      chiSqReal_Iic_zero (by exact_mod_cast (by omega : 0 < r))
    rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) h0
    by_contra hpos
    exact hq (inv_nonneg.mpr (not_le.mp hpos).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae_nn, hval]

/-- PSE Theorem 15.5.
Integrability, strict positivity, upper bound `1 / (K - 2)`, and convergent series
representation for `J_K = invQuadMoment V θ` when `3 ≤ K` and `V.PosDef`. -/
theorem integrable_and_hasSum_invQuadMoment {K : ℕ} (hK : 3 ≤ K)
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) :
    let N := multivariateGaussian θ V
    let lam := noncentrality V θ
    Integrable (fun x => (quadForm V x)⁻¹) N ∧
      0 < invQuadMoment V θ ∧
      invQuadMoment V θ ≤ 1 / ((K : ℝ) - 2) ∧
      HasSum (fun i : ℕ => poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2))
        (invQuadMoment V θ) := by
  intro N lam
  have hlam : 0 ≤ lam := noncentrality_nonneg hV θ
  have hK0 : 0 < K := by omega
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hQ_meas : Measurable (quadForm V) := by
    unfold quadForm
    exact Continuous.measurable (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous)
  have hmap : N.map (quadForm V) =
      StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal :=
    StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared hV θ
  have hbind := noncentralChiSquared_eq_poisson_bind_chiSquared hK0 lam.toNNReal
  have hterm_nn : ∀ i : ℕ, 0 ≤ poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2) := fun i => by
    have hden : 0 < (K : ℝ) + 2 * (i : ℝ) - 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) i]
    exact div_nonneg (poissonWeight_nonneg hlam i) hden.le
  have hterm_le : ∀ i : ℕ,
      poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2) ≤
        poissonWeight lam i * (1 / ((K : ℝ) - 2)) := fun i => by
    have hKm2 : 0 < (K : ℝ) - 2 := by linarith
    have hden_ge : (K : ℝ) - 2 ≤ (K : ℝ) + 2 * (i : ℝ) - 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hKm2 hden_ge)
      (poissonWeight_nonneg hlam i)
  have hdom_hasSum : HasSum (fun i : ℕ => poissonWeight lam i * (1 / ((K : ℝ) - 2)))
      (1 / ((K : ℝ) - 2)) := by
    simpa [one_mul] using (hasSum_poissonWeight hlam).mul_right (1 / ((K : ℝ) - 2))
  have hsummable : Summable (fun i : ℕ => poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2)) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hdom_hasSum.summable
  set S := ∑' i : ℕ, poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2)
  have hhasSum_S : HasSum (fun i : ℕ => poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2)) S :=
    hsummable.hasSum
  have hlint_nc : ∫⁻ q : ℝ, ENNReal.ofReal q⁻¹
      ∂(StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal) =
      ENNReal.ofReal S := by
    rw [hbind, Measure.lintegral_bind Measurable.of_discrete.aemeasurable (by fun_prop)]
    have hinner : (fun i : ℕ =>
        ∫⁻ q : ℝ, ENNReal.ofReal q⁻¹ ∂(StatLean.MultipleTesting.chiSquared (K + 2 * i))) =
        fun i : ℕ => ENNReal.ofReal (1 / ((K : ℝ) + 2 * (i : ℝ) - 2)) := by
      ext i
      rw [lintegral_inv_chiSquared (r := K + 2 * i) (by omega)]
      congr 2
      push_cast; ring
    rw [hinner, poissonMeasure, lintegral_sum_measure]
    have hpo_term : (fun i : ℕ =>
        ∫⁻ a, ENNReal.ofReal (1 / ((K : ℝ) + 2 * (a : ℝ) - 2))
          ∂(ENNReal.ofReal (Real.exp (-(lam.toNNReal / 2 : ℝ≥0)) *
            (lam.toNNReal / 2 : ℝ≥0) ^ i / (i ! : ℝ)) • Measure.dirac i)) =
        fun i : ℕ => ENNReal.ofReal (poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2)) := by
      ext i
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [poissonWeight, NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ hlam,
        neg_div, mul_one_div]
    rw [hpo_term, ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsummable]
  have hnn_Q : ∀ x, 0 ≤ (quadForm V x)⁻¹ := fun x => inv_nonneg.mpr (quadForm_nonneg hV x)
  have hlint_N : ∫⁻ x, ‖(quadForm V x)⁻¹‖ₑ ∂N = ENNReal.ofReal S := by
    have hen : (fun x => ‖(quadForm V x)⁻¹‖ₑ) = fun x => ENNReal.ofReal (quadForm V x)⁻¹ := by
      ext x; exact Real.enorm_eq_ofReal (hnn_Q x)
    rw [hen, ← lintegral_map (f := fun q : ℝ => ENNReal.ofReal q⁻¹) (by fun_prop) hQ_meas,
      hmap, hlint_nc]
  have hint_N : Integrable (fun x => (quadForm V x)⁻¹) N :=
    ⟨(hQ_meas.inv).aestronglyMeasurable, hlint_N.trans_lt ENNReal.ofReal_lt_top⟩
  have hJ_eq_S : invQuadMoment V θ = S := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_N (ae_of_all _ hnn_Q)
    have h2 : ∫⁻ x, ENNReal.ofReal (quadForm V x)⁻¹ ∂N = ENNReal.ofReal S := by
      rw [← lintegral_map (f := fun q : ℝ => ENNReal.ofReal q⁻¹) (by fun_prop) hQ_meas,
        hmap, hlint_nc]
    rw [h2] at h1
    have hS_nn : 0 ≤ S := tsum_nonneg hterm_nn
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_Q) hS_nn).mp h1
  have hS_pos : 0 < S := by
    have h0_pos : 0 < poissonWeight lam 0 / ((K : ℝ) + 2 * ((0 : ℕ) : ℝ) - 2) := by
      unfold poissonWeight
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, Nat.cast_zero,
        mul_zero, add_zero]
      have hden : 0 < (K : ℝ) - 2 := by linarith
      exact div_pos (Real.exp_pos _) hden
    exact lt_of_lt_of_le h0_pos (hsummable.le_tsum 0 fun i _ => hterm_nn i)
  have hS_le : S ≤ 1 / ((K : ℝ) - 2) :=
    hsummable.tsum_le_tsum hterm_le hdom_hasSum.summable |>.trans_eq hdom_hasSum.tsum_eq
  rw [hJ_eq_S]
  exact ⟨hint_N, hS_pos, hS_le, hhasSum_S⟩

/-- PSE Theorem 15.5.
For `3 ≤ K` and `V.PosDef`, the expected reciprocal quadratic form `J_K = invQuadMoment V θ`
is the sum of the convergent Poisson-weighted series
`∑_{i=0}^∞ (e^{-λ/2} (λ/2)^i / i!) / (K + 2i - 2)` where `λ = θ' V⁻¹ θ`. -/
theorem theorem_15_5 {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) :
    HasSum (fun i : ℕ => poissonWeight (noncentrality V θ) i / ((K : ℝ) + 2 * (i : ℝ) - 2))
      (invQuadMoment V θ) :=
  (integrable_and_hasSum_invQuadMoment hK hV θ).2.2.2

/-! ### Result 15.9 (Noncentral Chi-Square Density Recurrence (15.12)) -/

private lemma factorial_mul_gamma_le_gamma_add {z : ℝ} (hz : 1 ≤ z) (m : ℕ) :
    (m ! : ℝ) * Real.Gamma z ≤ Real.Gamma (z + (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hzm : 0 < z + (m : ℝ) := by positivity
    have h1 : z + ((m + 1 : ℕ) : ℝ) = (z + (m : ℝ)) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one hzm.ne', Nat.factorial_succ, Nat.cast_mul]
    have hle : ((m + 1 : ℕ) : ℝ) ≤ z + (m : ℝ) := by push_cast; linarith
    calc
      ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) * Real.Gamma z
        = ((m + 1 : ℕ) : ℝ) * ((m ! : ℝ) * Real.Gamma z) := by ring
      _ ≤ (z + (m : ℝ)) * Real.Gamma (z + (m : ℝ)) :=
          mul_le_mul hle ih (by positivity) hzm.le

/-- PSE Result (15.9 noncentral chi-square density recurrence).
Pointwise summability of the Poisson-mixture chi-square density series (3.4) for `1 ≤ K`,
`0 ≤ lam`, and every `x : ℝ`. -/
theorem summable_ncChiSqDensity {K : ℕ} (hK : 1 ≤ K) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    Summable (fun i : ℕ =>
      poissonWeight lam i * gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) := by
  rw [← summable_nat_add_iff 1]
  by_cases hx : 0 < x
  · set z : ℝ := (K : ℝ) / 2 + 1
    have hz : 1 ≤ z := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      dsimp only [z]; linarith
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
    set C : ℝ := (1 / 2 : ℝ) ^ z / Real.Gamma z * x ^ (z - 1)
    have hnn : ∀ m : ℕ, 0 ≤ poissonWeight lam (m + 1) *
        gammaPDFReal (((K : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2) (1 / 2) x := fun m => by
      refine mul_nonneg (poissonWeight_nonneg hlam (m + 1)) ?_
      exact gammaPDFReal_nonneg (by positivity) (by norm_num) x
    have hle : ∀ m : ℕ,
        poissonWeight lam (m + 1) *
          gammaPDFReal (((K : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2) (1 / 2) x ≤
        poissonWeight lam (m + 1) * C := fun m => by
      refine mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg hlam (m + 1))
      have ha_eq : ((K : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2 = z + (m : ℝ) := by
        dsimp only [z]; push_cast; ring
      rw [ha_eq, gammaPDFReal, ite_eq_left hx.le]
      have hpow12 : (1 / 2 : ℝ) ^ (z + (m : ℝ)) = (1 / 2 : ℝ) ^ z * (1 / 2 : ℝ) ^ m := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      have hpowx : x ^ (z + (m : ℝ) - 1) = x ^ (z - 1) * x ^ m := by
        rw [show z + (m : ℝ) - 1 = (z - 1) + (m : ℝ) from by ring,
          Real.rpow_add hx, Real.rpow_natCast]
      have hxm : (1 / 2 : ℝ) ^ m * x ^ m = (x / 2) ^ m := by
        rw [← mul_pow]; congr 1; ring
      have hexp_bound : (x / 2) ^ m / (m ! : ℝ) * Real.exp (-(1 / 2 * x)) ≤ 1 := by
        have hsum := NormedSpace.expSeries_div_hasSum_exp (x / 2)
        have hle_exp : (x / 2) ^ m / (m ! : ℝ) ≤ Real.exp (x / 2) := by
          rw [Real.exp_eq_exp_ℝ, ← hsum.tsum_eq]
          exact hsum.summable.le_tsum m fun j _ => by positivity
        calc
          (x / 2) ^ m / (m ! : ℝ) * Real.exp (-(1 / 2 * x))
            ≤ Real.exp (x / 2) * Real.exp (-(1 / 2 * x)) :=
              mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hG_le := factorial_mul_gamma_le_gamma_add hz m
      have hGz : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz_pos
      have hGzm : 0 < Real.Gamma (z + (m : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
      have hinv_G : (Real.Gamma (z + (m : ℝ)))⁻¹ ≤ ((m ! : ℝ) * Real.Gamma z)⁻¹ :=
        inv_anti₀ (by positivity) hG_le
      calc
        (1 / 2 : ℝ) ^ (z + (m : ℝ)) / Real.Gamma (z + (m : ℝ)) *
            x ^ (z + (m : ℝ) - 1) * Real.exp (-(1 / 2 * x))
          = (1 / 2 : ℝ) ^ z * x ^ (z - 1) * ((x / 2) ^ m * Real.exp (-(1 / 2 * x))) *
              (Real.Gamma (z + (m : ℝ)))⁻¹ := by
              rw [hpow12, hpowx]
              calc
                (1 / 2 : ℝ) ^ z * (1 / 2 : ℝ) ^ m / Real.Gamma (z + (m : ℝ)) *
                    (x ^ (z - 1) * x ^ m) * Real.exp (-(1 / 2 * x))
                  = (1 / 2 : ℝ) ^ z * x ^ (z - 1) *
                      (((1 / 2 : ℝ) ^ m * x ^ m) * Real.exp (-(1 / 2 * x))) *
                      (Real.Gamma (z + (m : ℝ)))⁻¹ := by ring
                _ = _ := by rw [hxm]
        _ ≤ (1 / 2 : ℝ) ^ z * x ^ (z - 1) * ((x / 2) ^ m * Real.exp (-(1 / 2 * x))) *
              ((m ! : ℝ) * Real.Gamma z)⁻¹ := by
              refine mul_le_mul_of_nonneg_left hinv_G ?_
              positivity
        _ = C * ((x / 2) ^ m / (m ! : ℝ) * Real.exp (-(1 / 2 * x))) := by
              dsimp only [C]
              rw [mul_inv]
              ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp_bound (by dsimp only [C]; positivity)
        _ = C := mul_one C
    exact Summable.of_nonneg_of_le hnn hle
      (((summable_nat_add_iff 1).mpr (hasSum_poissonWeight hlam).summable).mul_right C)
  · have hzero : (fun m : ℕ => poissonWeight lam (m + 1) *
        gammaPDFReal (((K : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2) (1 / 2) x) = fun _ => 0 := by
      ext m
      have hx_le : x ≤ 0 := not_lt.mp hx
      rcases eq_or_lt_of_le hx_le with rfl | hx_neg
      · have hexp_ne : ((K : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2 - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ K := by exact_mod_cast hK
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          push_cast; linarith
        rw [gammaPDFReal, ite_eq_left le_rfl, Real.zero_rpow hexp_ne]
        ring
      · rw [gammaPDFReal, ite_eq_right (not_le.mpr hx_neg), mul_zero]
    rw [hzero]
    exact summable_zero

/-- PSE Result (15.9 noncentral chi-square density recurrence).
Link between `StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal` and the series
density `ncChiSqDensity K lam` (`1 ≤ K`, `0 ≤ lam`). -/
theorem noncentralChiSquared_eq_withDensity_ncChiSqDensity
    {K : ℕ} (hK : 1 ≤ K) {lam : ℝ} (hlam : 0 ≤ lam) :
    StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (ncChiSqDensity K lam x)) := by
  have hK0 : 0 < K := by omega
  rw [noncentralChiSquared_eq_poisson_bind_chiSquared hK0 lam.toNNReal]
  have hnc_eq : (poissonMeasure (lam.toNNReal / 2)).bind
      (fun i : ℕ => StatLean.MultipleTesting.chiSquared (K + 2 * i)) =
      ncChiSqReal (K : ℝ) lam.toNNReal := by
    unfold ncChiSqReal StatLean.MultipleTesting.chiSquared chiSqReal
    congr 1; ext i; push_cast; rfl
  rw [hnc_eq, ncChiSqReal_eq_sum]
  ext B hB
  rw [Measure.sum_apply _ hB, withDensity_apply _ hB]
  have hterm : ∀ i : ℕ,
      (ENNReal.ofReal (Real.exp (-(lam.toNNReal : ℝ) / 2) *
        ((lam.toNNReal : ℝ) / 2) ^ i / (i ! : ℝ)) •
        chiSqReal ((K : ℝ) + 2 * (i : ℝ))) B =
      ∫⁻ x in B, ENNReal.ofReal
        (poissonWeight lam i * gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) := by
    intro i
    have hg_meas : Measurable (gammaPDF (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2)) :=
      (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [Measure.smul_apply, smul_eq_mul, chiSqReal, gammaMeasure, withDensity_apply _ hB,
      ← lintegral_const_mul _ hg_meas]
    refine setLIntegral_congr_fun hB fun x _ => ?_
    rw [gammaPDF, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp [poissonWeight, Real.coe_toNNReal _ hlam, neg_div]
  simp_rw [hterm]
  rw [← lintegral_tsum (fun i => ((measurable_gammaPDFReal _ _).const_mul _).ennreal_ofReal.aemeasurable)]
  refine setLIntegral_congr_fun hB fun x _ => ?_
  rw [ncChiSqDensity, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (poissonWeight_nonneg hlam i)
      (gammaPDFReal_nonneg (by positivity) (by norm_num) x))
    (summable_ncChiSqDensity hK hlam x)]

/-- PSE Result (15.9 noncentral chi-square density recurrence).
For `1 ≤ K`, `0 ≤ lam`, and `0 < x`, the noncentral chi-square density `f_K(x, λ)` satisfies
both `Summable` of its defining series and the recurrence (15.12):
`f_K(x, λ) = (K / x) * f_{K + 2}(x, λ) + (λ / x) * f_{K + 4}(x, λ)`. -/
theorem result_15_9_noncentral_chi_square_density
    {K : ℕ} (hK : 1 ≤ K) {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    Summable (fun i : ℕ =>
      poissonWeight lam i * gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) ∧
    ncChiSqDensity K lam x =
      ((K : ℝ) / x) * ncChiSqDensity (K + 2) lam x +
        (lam / x) * ncChiSqDensity (K + 4) lam x := by
  have hsumK := summable_ncChiSqDensity hK hlam x
  have hsumK2 := summable_ncChiSqDensity (K := K + 2) (by omega) hlam x
  refine ⟨hsumK, ?_⟩
  have hchi_step : ∀ i : ℕ,
      gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x =
        (((K : ℝ) + 2 * (i : ℝ)) / x) *
          gammaPDFReal ((((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x := fun i => by
    have hK_r : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hi_r : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hr : 2 < ((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ) := by push_cast; linarith
    have hinv := gammaPDFReal_chiSq_inv_mul hr hx
    have hsub : ((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ) - 2 = (K : ℝ) + 2 * (i : ℝ) := by
      push_cast; ring
    rw [hsub] at hinv
    have hri : (K : ℝ) + 2 * (i : ℝ) ≠ 0 := by linarith
    calc
      gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x
        = ((K : ℝ) + 2 * (i : ℝ)) *
            (((K : ℝ) + 2 * (i : ℝ))⁻¹ *
              gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) := by
            field_simp [hri]
      _ = ((K : ℝ) + 2 * (i : ℝ)) *
            (x⁻¹ * gammaPDFReal ((((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) := by
            rw [← hinv]
      _ = (((K : ℝ) + 2 * (i : ℝ)) / x) *
            gammaPDFReal ((((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x := by
            ring
  have hsplit_term : (fun i : ℕ =>
      poissonWeight lam i * gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) =
      fun i : ℕ =>
        ((K : ℝ) / x) *
          (poissonWeight lam i *
            gammaPDFReal ((((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) +
        (2 * (i : ℝ) / x) * poissonWeight lam i *
          gammaPDFReal ((((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x := by
    ext i
    rw [hchi_step i]
    ring
  have hsum_part1 : Summable (fun i : ℕ =>
      ((K : ℝ) / x) *
        (poissonWeight lam i *
          gammaPDFReal ((((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x)) :=
    hsumK2.mul_left ((K : ℝ) / x)
  have hsum_part2 : Summable (fun i : ℕ =>
      (2 * (i : ℝ) / x) * poissonWeight lam i *
        gammaPDFReal ((((K + 2 : ℕ) : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x) := by
    have hdiff := hsumK.sub hsum_part1
    refine hdiff.congr fun i => ?_
    have hi := congrFun hsplit_term i
    linarith
  unfold ncChiSqDensity
  rw [hsplit_term, hsum_part1.tsum_add hsum_part2, tsum_mul_left]
  congr 1
  rw [hsum_part2.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hw_succ : (2 * ((j + 1 : ℕ) : ℝ) / x) * poissonWeight lam (j + 1) =
      (lam / x) * poissonWeight lam j := by
    unfold poissonWeight
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hfj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    field_simp [hx.ne', hfj, hj1]
  have hdof : (((K + 2 : ℕ) : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) / 2 =
      (((K + 4 : ℕ) : ℝ) + 2 * (j : ℝ)) / 2 := by
    push_cast; ring
  rw [hw_succ, hdof, mul_assoc]

end Hansen_PSE.Ch15
