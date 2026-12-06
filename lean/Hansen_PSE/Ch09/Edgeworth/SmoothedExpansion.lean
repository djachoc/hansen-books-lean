import Hansen_PSE.Ch09.Edgeworth.ActualSmoothedEnvelope
import Hansen_PSE.Ch09.Edgeworth.ActualDiskExtension
import Hansen_PSE.Ch09.Edgeworth.GaussianDerivatives
import Hansen_PSE.Ch09.Edgeworth.CharacteristicDerivative
import Hansen_PSE.Ch09.Edgeworth.DirectionalSmoothing
import Hansen_PSE.Ch09.Edgeworth.ProjectionMomentPolynomial

noncomputable section

open Set Filter MeasureTheory Complex StatLean.HypothesisTesting
open scoped Topology ContDiff InnerProductSpace FourierTransform

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_clipped_characteristic_temperate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (n : ℕ) :
    (fun t => edgeworthClippedDiskCharacteristic μ id n t 0 0).HasTemperateGrowth := by
  let Y := edgeworthClippedNormalizedRow (E := E) n
  let ν := μ.map Y
  have hY : Measurable Y := edgeworth_measurable_clipped_normalized_row n
  have hν (j : ℕ) : MemLp id j ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mpr
      (MemLp.of_bound hY.aestronglyMeasurable 1
        (Eventually.of_forall (edgeworth_clipped_normalized_row_norm_le_one n)))
  have hEq (t : E) : edgeworthClippedDiskCharacteristic μ id n t 0 0 = charFun ν t := by
    simpa only [Function.comp_id,ν,Y] using
      (edgeworth_charFun_clipped_normalized_row (P := μ) (X := id) aemeasurable_id n t).symm
  simp_rw [hEq]
  refine ⟨contDiff_charFun' hν, fun j => ⟨0, ∫ x : E, ‖x‖^j ∂ν, fun t => ?_⟩⟩
  simpa only [pow_zero,mul_one] using edgeworth_norm_iteratedFDeriv_charFun_le_moment (hν j) t

theorem edgeworth_gaussian_smoothing_real_center
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : ℝ) (t : E) :
    edgeworthGaussianDiskSmoothing σ t 0 0 = (Real.exp (-(σ^2/2)*‖t‖^2) : ℂ) := by
  rw [Complex.ofReal_exp]
  simp only [edgeworthGaussianDiskSmoothing,zero_mul,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  push_cast
  congr 1
  ring

/-- PSE Theorem 9.11. The Fourier residual in the original characteristic-variable coordinates. -/
def edgeworthSmoothedFrequencyResidual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (n : ℕ) (t : E) : ℂ :=
  (edgeworthClippedDiskCharacteristic μ id n t 0 0)^n *
    edgeworthGaussianDiskSmoothing (edgeworthSmoothingBandwidth n) t 0 0 -
    edgeworthComplexTwoTerms μ id n t 0 0

theorem edgeworth_smoothed_frequency_derivatives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hMom : ∀ j ≤ 4, Integrable (fun x : E => ‖x‖^j) μ)
    (hI₂ : ∀ t v : E, Integrable (fun x => ⟪t,x⟫_ℝ * ⟪v,x⟫_ℝ) μ)
    (hIso : ∀ t v : E, (∫ x, ⟪t,x⟫_ℝ * ⟪v,x⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ ∞ (edgeworthSmoothedFrequencyResidual μ n) ∧
      ∀ j : ℕ, Integrable (iteratedFDeriv ℝ j (edgeworthSmoothedFrequencyResidual μ n))
        (volume : Measure E) := by
  let σ := edgeworthSmoothingBandwidth n
  let b := σ^2/2
  have hb : 0 < b := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    dsimp [b,σ,edgeworthSmoothingBandwidth]
    positivity
  let φ := fun t : E => (edgeworthClippedDiskCharacteristic μ id n t 0 0)^n
  let M := fun j t => edgeworthComplexMoment μ id n t 0 0 j
  let ψ := fun t : E =>
    1+(n : ℂ)*M 3 t+(n : ℂ)*(M 4 t-(M 2 t)^2/2)+((n : ℂ)*M 3 t)^2/2
  let F := fun t : E => Real.exp (-b*‖t‖^2) • φ t
  let G := fun t : E => Real.exp (-(1/2 : ℝ)*‖t‖^2) • ψ t
  have hφ : φ.HasTemperateGrowth := (edgeworth_clipped_characteristic_temperate (μ := μ) n).pow n
  have h₂ : (M 2).HasTemperateGrowth :=
    edgeworth_complex_moment_real_center_hasTemperateGrowth n 2 (hMom 2 (by decide))
  have h₃ : (M 3).HasTemperateGrowth :=
    edgeworth_complex_moment_real_center_hasTemperateGrowth n 3 (hMom 3 (by decide))
  have h₄ : (M 4).HasTemperateGrowth :=
    edgeworth_complex_moment_real_center_hasTemperateGrowth n 4 (hMom 4 le_rfl)
  have hψ : ψ.HasTemperateGrowth := by
    dsimp [ψ]
    simp only [div_eq_mul_inv]
    fun_prop
  have hNormSq := (Function.hasTemperateGrowth_norm_sq E).1
  have hF : ContDiff ℝ ∞ F :=
    (Real.contDiff_exp.comp (contDiff_const.mul hNormSq)).smul hφ.1
  have hG : ContDiff ℝ ∞ G :=
    (Real.contDiff_exp.comp (contDiff_const.mul hNormSq)).smul hψ.1
  have hQuad (t : E) : (n : ℂ)*M 2 t = -(‖t‖^2/2 : ℝ) := by
    have hh := edgeworth_isotropic_complex_moment_two (X := id) hI₂ hIso hn t (0 : E) 0
    simpa only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using hh
  have hQuad' (t : E) : exp ((n : ℂ)*M 2 t) = (Real.exp (-(1/2 : ℝ)*‖t‖^2) : ℂ) := by
    rw [hQuad,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hEq : edgeworthSmoothedFrequencyResidual μ n = fun t => F t-G t := by
    funext t
    dsimp [edgeworthSmoothedFrequencyResidual, F,G,φ,edgeworthComplexTwoTerms]
    rw [edgeworth_gaussian_smoothing_real_center]
    change φ t * (Real.exp (-b*‖t‖^2) : ℂ) -
      exp ((n : ℂ)*M 2 t)*ψ t = Real.exp (-b*‖t‖^2) • φ t -
        Real.exp (-(1/2 : ℝ)*‖t‖^2) • ψ t
    rw [hQuad',Complex.real_smul,Complex.real_smul,mul_comm (φ t)]
  refine ⟨by rw [hEq]; exact hF.sub hG, fun j => ?_⟩
  rw [hEq]
  change Integrable (iteratedFDeriv ℝ j (F-G)) (volume : Measure E)
  rw [iteratedFDeriv_sub (hF.of_le (by simp)) (hG.of_le (by simp))]
  exact (edgeworth_gaussian_temperate_integrable_derivatives hφ hb j).sub
    (edgeworth_gaussian_temperate_integrable_derivatives hψ (by norm_num : 0 < (1/2 : ℝ)) j)

/-- PSE Theorem 9.11. Fourier inversion of the actual smoothed
characteristic residual has o(n⁻¹) L¹ mass over the entire Euclidean space. -/
theorem edgeworth_actual_smoothed_frequency_inversion_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hMom : ∀ j ≤ 4, Integrable (fun x : E => ‖x‖^j) μ) (hLp₃ : MemLp id 3 μ)
    (hI₁ : ∀ t : E, Integrable (fun x => ⟪t,x⟫_ℝ) μ)
    (hMean : ∀ t : E, (∫ x, ⟪t,x⟫_ℝ ∂μ) = 0)
    (hI₂ : ∀ t v : E, Integrable (fun x => ⟪t,x⟫_ℝ * ⟪v,x⟫_ℝ) μ)
    (hIso : ∀ t v : E, (∫ x, ⟪t,x⟫_ℝ * ⟪v,x⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    (hCramer : VecCramerCondition μ) :
    Tendsto (fun n : ℕ => (n : ℝ)*∫ x, ‖𝓕 (edgeworthSmoothedFrequencyResidual μ n) x‖)
      atTop (𝓝 0) := by
  obtain ⟨G,hGi,hG₀,hG,hEv⟩ :=
    edgeworth_actual_smoothed_disk_envelope hMom hLp₃ hI₁ hMean hI₂ hIso hCramer
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℕ)).and hEv)
  let f := fun n : ℕ => if N ≤ n then edgeworthSmoothedFrequencyResidual μ n else 0
  let m := Module.finrank ℝ E + 1
  have hm : Module.finrank ℝ E < m := Nat.lt_succ_self _
  have hf (n : ℕ) : ContDiff ℝ m (f n) := by
    by_cases hn : N ≤ n
    · simpa only [f,ite_eq_left hn] using
        (edgeworth_smoothed_frequency_derivatives hMom hI₂ hIso (hN n hn).1).1.of_le
          (by simp : (m : ℕ∞ω) ≤ ∞)
    · simp only [f,ite_eq_right hn]
      exact contDiff_const
  have hfi (n j : ℕ) (_hj : j ≤ m) : Integrable (iteratedFDeriv ℝ j (f n))
      (volume : Measure E) := by
    by_cases hn : N ≤ n
    · simpa only [f,ite_eq_left hn] using
        (edgeworth_smoothed_frequency_derivatives hMom hI₂ hIso (hN n hn).1).2 j
    · simp only [f,ite_eq_right hn,iteratedFDeriv_zero]
      exact integrable_zero E (ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ) (volume : Measure E)
  have hExtend (n : ℕ) (t v : E) (hv : ‖v‖ ≤ 1) :
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        (∀ s : ℝ, f n (t+s • v) = g (s : ℂ)) ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g z‖ ≤ G n t := by
    by_cases hn : N ≤ n
    · let g := fun z => (edgeworthClippedDiskCharacteristic μ id n t v z)^n *
        edgeworthGaussianDiskSmoothing (edgeworthSmoothingBandwidth n) t v z -
        edgeworthComplexTwoTerms μ id n t v z
      have hg : Differentiable ℂ g := by
        have h₁ := edgeworth_clipped_characteristic_entire_disk (μ := μ) n t v hv
        have h₂ := edgeworth_complex_comparator_entire_disk (μ := μ) n t v hMom
        have h₃ : Differentiable ℂ (fun z => edgeworthGaussianDiskSmoothing
            (edgeworthSmoothingBandwidth n) t v z) := by
          dsimp [edgeworthGaussianDiskSmoothing]; fun_prop
        exact ((h₁.pow n).mul h₃).sub h₂
      refine ⟨g,hg,fun s => ?_, (hN n hn).2 t v hv⟩
      simp only [f,ite_eq_left hn,edgeworthSmoothedFrequencyResidual,
        edgeworth_clipped_disk_on_real_line,edgeworth_gaussian_disk_on_real_line,
        edgeworth_comparator_disk_on_real_line,g]
    · exact ⟨0,differentiable_const _,fun s => by simp [f,hn],fun z _ => by simpa using hG₀ n t⟩
  have hF0 : Tendsto (fun n : ℕ => (n : ℝ)*∫ t, ‖f n t‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)) (fun n => ?_) hG
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hIn : Integrable (fun t => ‖f n t‖) (volume : Measure E) := by
      simpa only [norm_iteratedFDeriv_zero] using (hfi n 0 (Nat.zero_le _)).norm
    apply integral_mono hIn (hGi n)
    intro t
    obtain ⟨g,_,hg,hw⟩ := hExtend n t 0 (by simp)
    have hcenter := hg 0
    simp only [zero_smul,add_zero,Complex.ofReal_zero] at hcenter
    change ‖f n t‖ ≤ G n t
    rw [hcenter]
    exact hw 0 (by simp)
  have hRate := edgeworth_inverse_fourier_L1_rate_from_complex_disks hm hf hfi hGi
    (fun n t v hv => by
      obtain ⟨g,hg,hEq,hB⟩ := hExtend n t v hv
      exact ⟨g,hg,hEq,fun z hz => hB z hz.le⟩) hF0 hG
  refine hRate.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [f,hn]

end Hansen_PSE.Ch09.SmoothEdgeworth
