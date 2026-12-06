import Hansen_PSE.Ch09.Edgeworth.ActualHighFrequency
import Hansen_PSE.Ch09.Edgeworth.ActualLowFrequency
import Hansen_PSE.Ch09.Edgeworth.ActualMediumFrequency
import Hansen_PSE.Ch09.Edgeworth.AwayFromOrigin
import Hansen_PSE.Ch09.Edgeworth.ComparatorEnvelope
import Hansen_PSE.Ch09.Edgeworth.GaussianWindow
import Hansen_PSE.Ch09.Edgeworth.SmoothedDiskEnvelope

noncomputable section

open Set Filter MeasureTheory Complex StatLean.HypothesisTesting
open scoped Topology InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The actual centred isotropic iid power and its
two-term comparator share a single integrable complex disk envelope
with integrated o(n⁻¹) residual after Gaussian smoothing. -/
theorem edgeworth_actual_smoothed_disk_envelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hMom : ∀ j ≤ 4, Integrable (fun x : E => ‖x‖^j) μ) (hLp₃ : MemLp id 3 μ)
    (hI₁ : ∀ t : E, Integrable (fun x => ⟪t,x⟫_ℝ) μ)
    (hMean : ∀ t : E, (∫ x, ⟪t,x⟫_ℝ ∂μ) = 0)
    (hI₂ : ∀ t v : E, Integrable (fun x => ⟪t,x⟫_ℝ * ⟪v,x⟫_ℝ) μ)
    (hIso : ∀ t v : E, (∫ x, ⟪t,x⟫_ℝ * ⟪v,x⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    (hCramer : VecCramerCondition μ) :
    ∃ G : ℕ → E → ℝ, (∀ n, Integrable (G n) (volume : Measure E)) ∧
      (∀ n t, 0 ≤ G n t) ∧
      Tendsto (fun n : ℕ => (n : ℝ)*∫ t, G n t) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ t v : E, ‖v‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖(edgeworthClippedDiskCharacteristic μ id n t v z)^n *
          edgeworthGaussianDiskSmoothing (edgeworthSmoothingBandwidth n) t v z -
          edgeworthComplexTwoTerms μ id n t v z‖ ≤ G n t := by
  let a : ℝ := 1/8
  let A := ∫ x : E, ‖x‖^2 ∂μ
  let B := ∫ x : E, ‖x‖^3 ∂μ
  have hA₀ : 0 ≤ A := integral_nonneg fun _ => by positivity
  have hB₀ : 0 ≤ B := integral_nonneg fun _ => by positivity
  have ha : 0 < a := by dsimp [a]; norm_num
  have hMean' (t : E) : (∫ x, ⟪x,t⟫_ℝ ∂μ) = 0 := by
    have hSwap (x : E) : ⟪x,t⟫_ℝ = ⟪t,x⟫_ℝ := real_inner_comm _ _
    simpa only [hSwap] using hMean t
  have hVar (t : E) (ht : ‖t‖ = 1) : (1 : ℝ) ≤ ∫ x, ⟪x,t⟫_ℝ^2 ∂μ := by
    have hSwap (x : E) : ⟪x,t⟫_ℝ = ⟪t,x⟫_ℝ := real_inner_comm _ _
    simp only [hSwap, pow_two]
    rw [hIso t t,real_inner_self_eq_norm_sq,ht]
    norm_num
  let δ := min (Real.sqrt (2/(A+1))) (3*(1 : ℝ)/(2*(B+1)))
  have hWin : 0 < δ ∧ ∀ t : E, ‖t‖ ≤ δ →
      ‖charFun μ t‖ ≤ Real.exp (-((1 : ℝ)*‖t‖^2/4)) :=
    edgeworth_charFun_gaussian_window zero_lt_one hA₀ hB₀ hLp₃ hMean' hVar le_rfl le_rfl
  let d := min δ 1
  have hd : 0 < d := lt_min hWin.1 zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hGaussian (t : E) (ht : ‖t‖ ≤ d) : ‖charFun μ t‖ ≤ Real.exp (-((1/4 : ℝ)*‖t‖^2)) := by
    exact (hWin.2 t (ht.trans (min_le_left _ _))).trans_eq (congrArg _ (by ring))
  obtain ⟨c,hc,hfar⟩ := edgeworth_cramer_away_from_origin hCramer hd
  have hI₀ : Integrable (fun x : E => ‖x‖) μ := by simpa using hMom 1 (by decide)
  obtain ⟨ρ,hρ,hρ₁,hHigh⟩ := edgeworth_actual_clipped_characteristic_high_frequency hI₀ hc hfar
  obtain ⟨ε,hε,hLow⟩ := edgeworth_actual_clipped_power_low_frequency id measurable_id
    hMom hI₁ hMean hI₂ hIso (show 0 ≤ 4/a by positivity)
  obtain ⟨D,hD,hMomD⟩ := edgeworth_complex_directional_moment_bound (μ := μ) id measurable_id hMom
  let K := Real.exp (3/2)*(1+2*D+D^2)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let r := fun n : ℕ => Real.sqrt ((4/a)*Real.log ((n : ℝ)+1))
  have hR : Tendsto r atTop atTop := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hlog := Real.tendsto_log_atTop.comp hNat
    exact Real.tendsto_sqrt_atTop.comp (hlog.const_mul_atTop (by positivity))
  have hExp (t : E) : Real.exp (-‖t‖^2/4) ≤ Real.exp (-a*‖t‖^2) :=
    Real.exp_le_exp.2 (by dsimp [a]; nlinarith [sq_nonneg ‖t‖])
  have hε' : Tendsto (fun n => |ε n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hε.abs
  apply edgeworth_smoothed_disk_three_band_envelope ha (d := d) hρ hρ₁ hK
    (fun n t v z => (edgeworthClippedDiskCharacteristic μ id n t v z)^n)
    (edgeworthComplexTwoTerms μ id) (fun n => |ε n|) hε'
  · filter_upwards [hLow] with n hn
    intro t v ht hv z hz
    have hG₀ : 0 ≤ (1+‖t‖)^9*Real.exp (-‖t‖^2/4) := by positivity
    calc
      _ ≤ ε n * ((1+‖t‖)^9*Real.exp (-‖t‖^2/4)) := by
        simpa only [mul_assoc] using hn t v ht hv z hz
      _ ≤ |ε n| * ((1+‖t‖)^9*Real.exp (-‖t‖^2/4)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hG₀
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hExp t) (by positivity)) (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), (hR.eventually_ge_atTop 1),
      hR.eventually_ge_atTop (12*A*Real.exp 1/(1/4 : ℝ))] with n hn hR₁ hRL
    intro t v ht ht' hv z hz
    have hN : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    have hN₂ : ‖t‖^2 ≤ (n : ℝ) := by
      have hh := ht'.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hd₁)
      exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hN.le)
    have hSmall : (1/4 : ℝ)*‖t‖^2/(n : ℝ) ≤ 1 :=
      (div_le_one hN).2 (by nlinarith)
    have hh := edgeworth_actual_clipped_power_intermediate_frequency
      (hMom 2 (by decide)) hI₁ hMean (show 0 < (1/4 : ℝ) by norm_num)
      hGaussian hn t v hv hz (hR₁.trans ht) ht' hSmall (hRL.trans ht)
    exact hh.trans_eq (congrArg _ (by dsimp [a]; ring))
  · filter_upwards [hHigh] with n hn
    intro t v ht hv z hz
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hn t v ht hv z hz) _
  · intro n hn t v hv z hz
    let M := edgeworthComplexMoment μ id n t v z
    let s := (Real.sqrt (n : ℝ))⁻¹
    have hs₀ : 0 ≤ s := by dsimp [s]; positivity
    have hMb (j : ℕ) (hj : j ≤ 4) : ‖M j‖ ≤ D*(s*(1+‖t‖))^j :=
      (hMomD t v hv z hz s hs₀ j hj).2
    have hQ := edgeworth_isotropic_complex_moment_two (X := id) hI₂ hIso hn t v z
    exact (edgeworth_complex_two_terms_disk_envelope t v hv hz n hn (M 2) (M 3) (M 4)
      hQ hD₀ (hMb 2 (by decide)) (hMb 3 (by decide)) (hMb 4 le_rfl)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hExp t) (by positivity)) hK)

end Hansen_PSE.Ch09.SmoothEdgeworth
