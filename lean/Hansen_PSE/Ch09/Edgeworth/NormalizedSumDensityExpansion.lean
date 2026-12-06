import Hansen_PSE.Ch09.Edgeworth.SmoothedExpansion
import Hansen_PSE.Ch09.Edgeworth.NormalizedGaussianDensity
import Hansen_PSE.Ch09.Edgeworth.FourierInversionBound

noncomputable section

open Set Filter MeasureTheory Complex ProbabilityTheory StatLean.HypothesisTesting
open scoped Topology ContDiff InnerProductSpace FourierTransform

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_characteristic_inversion_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F G : E → ℂ}
    (hF : Integrable F (volume : Measure E)) (hG : Integrable G (volume : Measure E))
    (t : E) :
    edgeworthCharacteristicInversion (fun x => F x-G x) t =
      edgeworthCharacteristicInversion F t - edgeworthCharacteristicInversion G t := by
  let c := (2*Real.pi)⁻¹ • t
  let W := fun x => exp ((-2*Real.pi*⟪x,c⟫_ℝ : ℝ) * I)
  have hNorm (x : E) : ‖W x‖ = 1 := by simp [W,norm_exp,Complex.mul_re]
  have hPhase : Continuous W := by dsimp [W]; fun_prop
  have hInt (H : E → ℂ) (hH : Integrable H (volume : Measure E)) :
      Integrable (fun x => W x*H x) (volume : Measure E) := by
    apply hH.norm.mono' (hPhase.aestronglyMeasurable.mul hH.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simp [hNorm]
  simp only [edgeworthCharacteristicInversion,Real.fourier_eq',smul_eq_mul]
  change _ * (∫ x, W x*(F x-G x)) = _ * (∫ x, W x*F x) - _ * (∫ x, W x*G x)
  simp_rw [mul_sub]
  rw [integral_sub (hInt _ hF) (hInt _ hG),mul_sub]

/-- PSE Theorem 9.11. Compared against the real part of the two-term inverse transform,
the actual smoothed, normalized, clipped iid sum has o(n⁻¹) error
in its Lebesgue density. -/
theorem edgeworth_normalized_sum_smoothed_density_L1
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [ProperSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hInd : iIndepFun X P) (hId : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hMom : ∀ j ≤ 4, Integrable (fun x : E => ‖x‖^j) (P.map (X 0)))
    (hLp₃ : MemLp id 3 (P.map (X 0)))
    (hI₁ : ∀ t : E, Integrable (fun x => ⟪t,x⟫_ℝ) (P.map (X 0)))
    (hMean : ∀ t : E, (∫ x, ⟪t,x⟫_ℝ ∂(P.map (X 0))) = 0)
    (hI₂ : ∀ t v : E, Integrable (fun x => ⟪t,x⟫_ℝ*⟪v,x⟫_ℝ) (P.map (X 0)))
    (hIso : ∀ t v : E, (∫ x, ⟪t,x⟫_ℝ*⟪v,x⟫_ℝ ∂(P.map (X 0))) = ⟪t,v⟫_ℝ)
    (hCramer : VecCramerCondition (P.map (X 0))) :
    let T := fun n : ℕ => P.map (fun x => ∑ i ∈ Finset.range n,
      edgeworthClippedNormalizedRow n (X i x))
    let b := fun n : ℕ => (edgeworthSmoothingBandwidth n)^2/2
    let p := fun n x => (edgeworthCharacteristicInversion
      (fun t => edgeworthComplexTwoTerms (P.map (X 0)) id n t 0 0) x).re
    (∀ n, 0 < n →
        T n ∗ edgeworthGaussianSmoothingLaw (E := E) (b n) =
          volume.withDensity (fun x =>
            ENNReal.ofReal (edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x))) ∧
    Tendsto (fun n : ℕ => (n : ℝ)*∫ x, 
      |edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x-p n x|)
      atTop (𝓝 0) := by
  intro T b p
  let μ := P.map (X 0)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hId 0).aemeasurable_snd).2 inferInstance
  have hTmeas (n : ℕ) : AEMeasurable (fun x => ∑ i ∈ Finset.range n,
      edgeworthClippedNormalizedRow n (X i x)) P := by
    apply Finset.aemeasurable_fun_sum
    intro i _
    exact (edgeworth_measurable_clipped_normalized_row n).comp_aemeasurable
      (hId i).aemeasurable_fst
  let _ (n : ℕ) : IsProbabilityMeasure (T n) := (Measure.isProbabilityMeasure_map_iff (hTmeas n)).2 inferInstance
  have hb (n : ℕ) (hn : 0 < n) : 0 < b n := by
    have hN : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    dsimp [b,edgeworthSmoothingBandwidth]
    positivity
  refine ⟨fun n hn => edgeworth_gaussian_smoothed_law_density (hb n hn),?_⟩
  have hRate := edgeworth_actual_smoothed_frequency_inversion_rate
    (μ := μ) hMom hLp₃ hI₁ hMean hI₂ hIso hCramer
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) ?_ hRate
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let F := fun t : E => charFun (T n) t * exp (-(b n : ℂ)*(‖t‖ : ℂ)^2)
  let G := fun t : E => edgeworthComplexTwoTerms μ id n t 0 0
  have hF : Integrable F (volume : Measure E) := by
    have hrad := edgeworth_integrable_polynomial_gaussian_radial (E := E) (μ := volume) (hb n hn) 0
    simp only [pow_zero,one_mul] at hrad
    apply hrad.mono' (by dsimp [F]; fun_prop)
    apply Eventually.of_forall
    intro t
    have hChar := norm_charFun_le_one (μ := T n) t
    dsimp [F]
    rw [norm_mul,Complex.norm_exp]
    have hRe : (-(b n : ℂ)*(‖t‖ : ℂ)^2).re = -b n*‖t‖^2 := by
      norm_cast
    rw [hRe]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) hChar
  have hG : Integrable G (volume : Measure E) := by
    obtain ⟨D,hD,hMD⟩ := edgeworth_complex_directional_moment_bound (μ := μ) id measurable_id hMom
    let K := Real.exp (3/2)*(1+2*D+D^2)
    have hrad := edgeworth_integrable_polynomial_gaussian_radial (E := E) (μ := volume)
      (show 0 < (1/4 : ℝ) by norm_num) 6
    apply (hrad.const_mul K).mono' (by
      have h₂ := (edgeworth_complex_moment_real_center_hasTemperateGrowth (μ := μ)
        n 2 (hMom 2 (by decide))).1.continuous
      have h₃ := (edgeworth_complex_moment_real_center_hasTemperateGrowth (μ := μ)
        n 3 (hMom 3 (by decide))).1.continuous
      have h₄ := (edgeworth_complex_moment_real_center_hasTemperateGrowth (μ := μ)
        n 4 (hMom 4 le_rfl)).1.continuous
      have h : Continuous G := by dsimp [G,edgeworthComplexTwoTerms]; fun_prop
      exact h.aestronglyMeasurable)
    apply Eventually.of_forall
    intro t
    let M := edgeworthComplexMoment μ id n t 0 0
    let s := (Real.sqrt (n : ℝ))⁻¹
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hM (j : ℕ) (hj : j ≤ 4) : ‖M j‖ ≤ D*(s*(1+‖t‖))^j :=
      (hMD t 0 (by simp) 0 (by simp) s hs j hj).2
    have hQ := edgeworth_isotropic_complex_moment_two (X := id) hI₂ hIso hn t (0 : E) 0
    have h := edgeworth_complex_two_terms_disk_envelope t (0 : E) (by simp)
      (z := 0) (by simp) n hn (M 2) (M 3) (M 4) hQ (zero_le_one.trans hD)
      (hM 2 (by decide)) (hM 3 (by decide)) (hM 4 le_rfl)
    simpa only [G,edgeworthComplexTwoTerms,K,M,
      show -‖t‖^2/4 = -(1/4 : ℝ)*‖t‖^2 by ring] using h
  have hFG : (fun t => F t - G t) = edgeworthSmoothedFrequencyResidual μ n := by
    funext t
    have hC := edgeworth_charFun_clipped_normalized_sum hInd hId n t
    dsimp [F,G,edgeworthSmoothedFrequencyResidual,T]
    rw [hC, edgeworth_gaussian_smoothing_real_center, Complex.ofReal_exp]
    congr 2
    dsimp [b]
    push_cast
    ring
  rw [← edgeworth_characteristic_inversion_L1 (edgeworthSmoothedFrequencyResidual μ n)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hMaj (x : E) :
      |edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x - p n x| ≤
        ‖edgeworthCharacteristicInversion (edgeworthSmoothedFrequencyResidual μ n) x‖ := by
    rw [← hFG, edgeworth_characteristic_inversion_sub hF hG]
    have hD := edgeworth_characteristic_inversion_smoothed_density (μ := T n) (hb n hn) x
    change |edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x -
      (edgeworthCharacteristicInversion G x).re| ≤
      ‖edgeworthCharacteristicInversion F x-edgeworthCharacteristicInversion G x‖
    rw [show edgeworthCharacteristicInversion F x =
      (edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x : ℂ) from hD]
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      Complex.abs_re_le_norm ((edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x : ℂ) -
        edgeworthCharacteristicInversion G x)
  have hInv : Integrable (fun x => ‖edgeworthCharacteristicInversion
      (edgeworthSmoothedFrequencyResidual μ n) x‖) (volume : Measure E) := by
    have hSmooth := edgeworth_smoothed_frequency_derivatives hMom hI₂ hIso hn
    have hFourier := (edgeworth_integral_fourier_norm_le_sum_derivatives
      (m := Module.finrank ℝ E + 1) (Nat.lt_succ_self _) (hSmooth.1.of_le (by simp))
      (fun j _ => hSmooth.2 j)).1
    have hPos : 0 ≤ ((2*Real.pi)^Module.finrank ℝ E)⁻¹ := by positivity
    simpa only [edgeworthCharacteristicInversion,norm_mul,Complex.norm_real,Real.norm_of_nonneg hPos] using
      (hFourier.norm.comp_smul (by positivity : (2*Real.pi)⁻¹ ≠ 0)).const_mul
        (((2*Real.pi)^Module.finrank ℝ E)⁻¹ : ℝ)
  have hI : Integrable (fun x =>
      |edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x - p n x|)
      (volume : Measure E) := by
    apply hInv.mono' (by
      have hFs : Continuous (edgeworthCharacteristicInversion F) :=
        continuous_const.mul ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hF).comp (continuous_const_smul _))
      have hGs : Continuous (edgeworthCharacteristicInversion G) :=
        continuous_const.mul ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hG).comp (continuous_const_smul _))
      have hM : edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) =
          fun x => (edgeworthCharacteristicInversion F x).re := by
        funext x
        rw [show edgeworthCharacteristicInversion F x =
          (edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n)) x : ℂ) from
            edgeworth_characteristic_inversion_smoothed_density (μ := T n) (hb n hn) x]
        simp
      simp_rw [hM]
      change AEStronglyMeasurable (fun x =>
        |(edgeworthCharacteristicInversion F x).re-(edgeworthCharacteristicInversion G x).re|)
      exact (((Complex.continuous_re.comp hFs).sub
        (Complex.continuous_re.comp hGs)).abs).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_abs] using hMaj x
  exact integral_mono hI hInv hMaj

end Hansen_PSE.Ch09.SmoothEdgeworth
