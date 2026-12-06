import Hansen_METRICS.Ch21.SharpRDLocalMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- An interval in units of the shrinking threshold bandwidth. -/
def thresholdLocalBin {Ω : Type*} (q : Ω → ℝ) (γ h u v : ℝ) : Set Ω :=
  (fun ω => (q ω - γ) / h) ⁻¹' Ico u v

/-- A local threshold bin is measurable whenever the threshold is. -/
theorem thresholdLocalBin_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → ℝ} (hq : Measurable q) (γ h u v : ℝ) :
    MeasurableSet (thresholdLocalBin q γ h u v) :=
  ((hq.sub_const γ).div_const h) measurableSet_Ico

/-- Points in a local bin lie within the fixed range of its bandwidth
multiplier from the cutoff. -/
theorem thresholdLocalBin_bound {Ω : Type*} {q : Ω → ℝ} {γ h u v : ℝ}
    (hh : 0 < h) {ω : Ω} (hω : ω ∈ thresholdLocalBin q γ h u v) :
    |q ω - γ| ≤ max |u| |v| * h := by
  change u ≤ (q ω - γ) / h ∧ (q ω - γ) / h < v at hω
  have hLeft : -max |u| |v| ≤ (q ω - γ) / h := by
    have ha := neg_abs_le u
    have hb := le_max_left |u| |v|
    linarith [hω.1]
  have hRight : (q ω - γ) / h ≤ max |u| |v| :=
    hω.2.le.trans ((le_abs_self v).trans (le_max_right _ _))
  have h := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hLeft, hRight⟩) hh.le
  rwa [abs_div, abs_of_pos hh, div_mul_cancel₀ _ hh.ne'] at h

/-- The local interval probability, divided by its bandwidth, tends to its
length in bandwidth units times the threshold density. -/
theorem threshold_local_bin_mass_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : Ω → ℝ} (hq : Measurable q) {f : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    {γ u v : ℝ} (huv : u ≤ v) (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (h n)⁻¹ * P.real (thresholdLocalBin q γ (h n) u v))
      atTop (𝓝 ((v-u) * f γ)) := by
  classical
  let G := (Ico u v).indicator (fun _ => (1 : ℝ))
  have hG : Measurable G := measurable_const.indicator measurableSet_Ico
  let a := max |u| |v|
  have ha : 0 ≤ a := (abs_nonneg u).trans (le_max_left _ _)
  have hGb (t : ℝ) : ‖G t‖ ≤ 1 := by
    by_cases ht : t ∈ Ico u v <;> simp [G, ht]
  have hGs (t : ℝ) (ht : a < |t|) : G t = 0 := by
    apply indicator_of_notMem
    intro htv
    have hl := (neg_abs_le u).trans htv.1
    have hr := htv.2.le.trans (le_abs_self v)
    exact (not_lt_of_ge (abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans hl, hr.trans (le_max_right _ _)⟩)) ht
  have hLim := Ch21.rd_population_kernel_limit (P := P) (X := q) (s := univ) (S := univ)
    (x := γ) (g := fun _ => (1 : ℝ)) hq MeasurableSet.univ hf measurable_const hG
    (by rw [hDensity]) ha hGb hGs hfc.continuousWithinAt continuousWithinAt_const hh h0
    (Eventually.of_forall fun _ _ _ => by simp)
  have hGInt : (∫ t, G t) = v-u := by
    dsimp only [G]
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  rw [hGInt, max_eq_left hfγ, mul_one] at hLim
  refine hLim.congr fun n => ?_
  have hCompose : (fun ω => G ((q ω - γ) / h n) * (1 : ℝ)) =
      (thresholdLocalBin q γ (h n) u v).indicator (fun _ => 1) := by
    funext ω
    by_cases hω : ω ∈ thresholdLocalBin q γ (h n) u v
    · have hqω : (q ω - γ) / h n ∈ Ico u v := hω
      simp only [G, indicator_of_mem hqω, indicator_of_mem hω, mul_one]
    · have hqω : (q ω - γ) / h n ∉ Ico u v := hω
      simp only [G, indicator_of_notMem hqω, indicator_of_notMem hω, mul_one]
  rw [hCompose, integral_indicator (thresholdLocalBin_measurableSet hq _ _ _ _),
    setIntegral_const, smul_eq_mul, mul_one]

/-- A locally continuous conditional mark mean can be averaged on shrinking
threshold bins. The conditional version needs continuity at the cutoff and
can be specified only almost everywhere as a function of the threshold. -/
theorem threshold_local_conditional_mark_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz : Integrable z P) {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ u v : ℝ} (huv : u ≤ v) (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ)
    (hDc : ContinuousAt D γ)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (h n)⁻¹ * ∫ ω in thresholdLocalBin q γ (h n) u v, z ω ∂P)
      atTop (𝓝 ((v-u) * f γ * D γ)) := by
  let A (n : ℕ) := thresholdLocalBin q γ (h n) u v
  let M := MeasurableSpace.comap q inferInstance
  let _ : MeasurableSpace Ω := mΩ
  let V := P[z | M]
  let mass (n : ℕ) := (h n)⁻¹ * P.real (A n)
  have hM : M ≤ mΩ := hq.comap_le
  have hAmM (n : ℕ) : MeasurableSet[M] (A n) := by
    refine ⟨(fun x : ℝ => (x - γ) / h n) ⁻¹' Ico u v, ?_, rfl⟩
    exact ((measurable_id.sub_const γ).div_const _ ) measurableSet_Ico
  have hLim : Tendsto mass atTop (𝓝 ((v-u) * f γ)) :=
    threshold_local_bin_mass_limit hq hf hDensity huv hfc hfγ hh h0
  have hMain : Tendsto (fun n => mass n * D γ) atTop (𝓝 ((v-u) * f γ * D γ)) :=
    hLim.mul_const _
  have hErr : Tendsto (fun n =>
      (h n)⁻¹ * (∫ ω in A n, z ω ∂P) - mass n * D γ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let C := (v-u) * f γ + 1
    have hC : 0 < C := by
      dsimp [C]
      linarith [mul_nonneg (sub_nonneg.mpr huv) hfγ]
    have hMassB : ∀ᶠ n in atTop, mass n < C :=
      hLim.eventually (Iio_mem_nhds (lt_add_one _))
    obtain ⟨δ, hδ, hNearby⟩ := Metric.continuousAt_iff.mp hDc (ε / (2*C)) (by positivity)
    have hSmall : ∀ᶠ n in atTop, max |u| |v| * h n < δ :=
      (show Tendsto (fun n => max |u| |v| * h n) atTop (𝓝 0) from by
        simpa only [mul_zero] using h0.const_mul (max |u| |v|)).eventually (Iio_mem_nhds hδ)
    filter_upwards [hMassB, hSmall] with n hn hsn
    have hVb : ∀ᵐ ω ∂P.restrict (A n), ‖V ω - D γ‖ ≤ ε / (2*C) := by
      filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem (hM _ (hAmM n))] with ω hw hω
      have hqδ : dist (q ω) γ < δ := by
        rw [Real.dist_eq]
        exact (thresholdLocalBin_bound (hh n) hω).trans_lt hsn
      rw [show V ω = D (q ω) from hw, Real.norm_eq_abs]
      have hnear := hNearby hqδ
      rw [Real.dist_eq] at hnear
      exact hnear.le
    have hSetInt : (∫ ω in A n, V ω ∂P) = ∫ ω in A n, z ω ∂P :=
      setIntegral_condExp hM hz (hAmM n)
    have hB : |(∫ ω in A n, z ω ∂P) - P.real (A n) * D γ| ≤
        P.real (A n) * (ε / (2*C)) := by
      have hBound := norm_integral_le_of_norm_le_const hVb
      rw [integral_sub integrable_condExp.integrableOn (integrable_const _), hSetInt,
        setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at hBound
      simpa only [measureReal_def, Measure.restrict_apply_univ, mul_comm _ (ε / (2*C))] using hBound
    rw [Real.dist_eq, sub_zero]
    change |(h n)⁻¹ * (∫ ω in A n, z ω ∂P) - mass n * D γ| < ε
    have hR : (h n)⁻¹ * (∫ ω in A n, z ω ∂P) - mass n * D γ =
        (h n)⁻¹ * ((∫ ω in A n, z ω ∂P) - P.real (A n) * D γ) := by
      dsimp only [mass]
      ring
    rw [hR, abs_mul, abs_of_pos (inv_pos.mpr (hh n))]
    calc
      _ ≤ mass n * (ε / (2*C)) := by
        simpa only [mass, mul_assoc] using mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (hh n).le)
      _ < C * (ε / (2*C)) := mul_lt_mul_of_pos_right hn (by positivity)
      _ < ε := by
        rw [show C * (ε / (2*C)) = ε / 2 by field_simp [hC.ne']]
        exact half_lt_self hε
  simpa only [A, zero_add, sub_add_cancel] using hErr.add hMain

/-- A local conditional envelope bounds the corresponding unconditional
moment on a threshold bin by a constant times its width. -/
theorem threshold_local_conditional_mark_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz : Integrable z P) {f : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    {γ u v : ℝ} (huv : u ≤ v) (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ)
    {U : Set ℝ} (hU : U ∈ 𝓝 γ) {C : ℝ} (hC : 0 ≤ C)
    (hLoc : ∀ᵐ ω ∂P, q ω ∈ U → P[z | MeasurableSpace.comap q inferInstance] ω ≤ C)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (∫ ω in thresholdLocalBin q γ (h n) u v, z ω ∂P) ≤ K * h n := by
  let A (n : ℕ) := thresholdLocalBin q γ (h n) u v
  let m := MeasurableSpace.comap q inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := hq.comap_le
  have hAm (n : ℕ) : MeasurableSet[m] (A n) :=
    ⟨(fun x : ℝ => (x-γ)/h n) ⁻¹' Ico u v,
      ((measurable_id.sub_const γ).div_const _) measurableSet_Ico, rfl⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  have hs := (show Tendsto (fun n => max |u| |v| * h n) atTop (𝓝 0) from by
    simpa only [mul_zero] using h0.const_mul (max |u| |v|)).eventually (Iio_mem_nhds hδ)
  let B := (v-u) * f γ + 1
  have hB : 0 ≤ B := by
    dsimp only [B]
    linarith [mul_nonneg (sub_nonneg.mpr huv) hfγ]
  have hMass := threshold_local_bin_mass_limit hq hf hDensity huv hfc hfγ hh h0
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  filter_upwards [hs, hMass.eventually (Iio_mem_nhds (lt_add_one _))] with n hn hm'
  have hb : P.real (A n) ≤ B * h n := by
    apply (div_le_iff₀ (hh n)).mp
    rw [div_eq_mul_inv, mul_comm]
    exact hm'.le
  have hCurr : ∀ᵐ ω ∂P.restrict (A n), P[z | m] ω ≤ C := by
    filter_upwards [ae_restrict_of_ae hLoc, ae_restrict_mem (hm _ (hAm n))] with ω hw hω
    apply hw
    apply hδU
    rw [Metric.mem_ball, Real.dist_eq]
    exact (thresholdLocalBin_bound (hh n) hω).trans_lt hn
  rw [← setIntegral_condExp hm hz (hAm n)]
  calc
    _ ≤ ∫ _ in A n, C ∂P :=
      integral_mono_ae integrable_condExp.integrableOn (integrable_const _) hCurr
    _ = C * P.real (A n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (C * B) * h n := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hC

end Hansen_METRICS.Ch23
