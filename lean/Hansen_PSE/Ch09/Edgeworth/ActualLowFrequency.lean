import Hansen_PSE.Ch09.Edgeworth.ComplexPhase
import Hansen_PSE.Ch09.Edgeworth.ComplexMoments
import Hansen_PSE.Ch09.Edgeworth.ComplexTaylorBound
import Hansen_PSE.Ch09.Edgeworth.UniformPowerEnvelope
import Hansen_PSE.Ch09.Edgeworth.ComplexIsotropy
import Hansen_PSE.Ch09.Edgeworth.LogWindow

noncomputable section

open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Untruncated normalized complex moments divided by their factorials. -/
def edgeworthComplexMoment {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (n : ℕ) (t v : E) (z : ℂ) (j : ℕ) : ℂ :=
  ∫ x, ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * edgeworthComplexPhase t v z (X x))^j /
    (j.factorial : ℂ) ∂μ

/-- PSE Theorem 9.11. The two Fourier correction terms for the normalized sum. -/
def edgeworthComplexTwoTerms {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (n : ℕ) (t v : E) (z : ℂ) : ℂ :=
  let M := edgeworthComplexMoment μ X n t v z
  exp ((n : ℂ)*M 2) *
    (1+(n : ℂ)*M 3+(n : ℂ)*(M 4-(M 2)^2/2)+((n : ℂ)*M 3)^2/2)

private theorem edgeworth_complex_phase_measurable
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → E} (hX : Measurable X)
    (t v : E) (z : ℂ) : Measurable (fun x => edgeworthComplexPhase t v z (X x)) := by
  have hi (w : E) : Measurable (fun x => ⟪w,X x⟫_ℝ) :=
    ((continuous_const.inner continuous_id : Continuous (fun y : E => ⟪w,y⟫_ℝ)).measurable).comp hX
  have ht := hi t
  have hv := hi v
  dsimp [edgeworthComplexPhase]
  fun_prop

private theorem edgeworth_centered_complex_moment_one
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} {X : Ω → E}
    (hI : ∀ t : E, Integrable (fun x => ⟪t,X x⟫_ℝ) μ)
    (hM : ∀ t : E, (∫ x, ⟪t,X x⟫_ℝ ∂μ) = 0)
    (n : ℕ) (t v : E) (z : ℂ) :
    edgeworthComplexMoment μ X n t v z 1 = 0 := by
  dsimp [edgeworthComplexMoment, edgeworthComplexPhase]
  simp only [pow_one, Nat.cast_one, div_one]
  have ht : Integrable (fun x : Ω => (⟪t,X x⟫_ℝ : ℂ)) μ := (hI t).ofReal
  have hv : Integrable (fun x : Ω => z * (⟪v,X x⟫_ℝ : ℂ)) μ := (hI v).ofReal.const_mul z
  rw [integral_const_mul, integral_mul_const, integral_add ht hv, integral_const_mul]
  simp only [integral_complex_ofReal, hM, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]

theorem edgeworth_isotropic_complex_moment_two
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} {X : Ω → E}
    (hInt : ∀ t v : E, Integrable (fun x => ⟪t,X x⟫_ℝ * ⟪v,X x⟫_ℝ) μ)
    (hIso : ∀ t v : E, (∫ x, ⟪t,X x⟫_ℝ * ⟪v,X x⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    {n : ℕ} (hn : 0 < n) (t v : E) (z : ℂ) :
    (n : ℂ)*edgeworthComplexMoment μ X n t v z 2 =
      -(‖t‖^2/2 : ℝ) - z * (⟪t,v⟫_ℝ : ℂ) - z^2 * ((‖v‖^2/2 : ℝ) : ℂ) := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : ¬ (n : ℂ) = 0 := by exact_mod_cast hn.ne'
  have hS : (((((√(n : ℝ))⁻¹)^2 : ℝ) : ℂ)) = (n : ℂ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hN.le]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  dsimp [edgeworthComplexMoment]
  simp_rw [mul_pow, ← Complex.ofReal_pow, hS, mul_div_assoc, integral_const_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ hs, one_mul]
  change (∫ x, (edgeworthComplexPhase t v z (X x))^2 / 2 ∂μ) = _
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, ← div_eq_mul_inv]
  exact edgeworth_isotropic_complex_quadratic_coefficient X hInt hIso t v z

set_option maxHeartbeats 1000000 in
/-- PSE Theorem 9.11. For the actual iid isotropic characteristic power
on the logarithmic frequency window, the unsubtracted two-term expansion
converges uniformly on every unit complex directional disk with a
polynomial Gaussian o(n⁻¹) envelope. -/
theorem edgeworth_actual_clipped_power_low_frequency
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (X : Ω → E) (hX : Measurable X)
    (hMom : ∀ j ≤ 4, Integrable (fun x => ‖X x‖^j) μ)
    (hInt₁ : ∀ t : E, Integrable (fun x => ⟪t,X x⟫_ℝ) μ)
    (hMean : ∀ t : E, (∫ x, ⟪t,X x⟫_ℝ ∂μ) = 0)
    (hInt₂ : ∀ t v : E, Integrable (fun x => ⟪t,X x⟫_ℝ * ⟪v,X x⟫_ℝ) μ)
    (hIso : ∀ t v : E, (∫ x, ⟪t,X x⟫_ℝ * ⟪v,X x⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t v : E, ‖t‖ ≤ Real.sqrt (d*Real.log ((n : ℝ)+1)) → ‖v‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 →
      (n : ℝ) * ‖(edgeworthClippedDiskCharacteristic μ X n t v z)^n -
          edgeworthComplexTwoTerms μ X n t v z‖ ≤
        δ n * (1+‖t‖)^9 * Real.exp (-‖t‖^2/4) := by
  let s := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
  let q := fun n : ℕ => 1+Real.sqrt (d*Real.log ((n : ℝ)+1))
  have hq (n : ℕ) : 1 ≤ q n := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hs0 (n : ℕ) : 0 ≤ s n := by dsimp [s]; positivity
  have hRate (p : ℕ) : Tendsto (fun n : ℕ => s n * (q n)^p) atTop (𝓝 0) := by
    have h := edgeworth_logarithmic_window_rate hd (show (0 : ℝ) < 1/2 by norm_num) p
    simpa only [s,q,Real.sqrt_eq_rpow,div_eq_mul_inv,mul_comm] using h
  have hsLim : Tendsto s atTop (𝓝 0) := by simpa only [pow_zero, mul_one] using hRate 0
  have hqLim : Tendsto (fun n : ℕ => s n * q n) atTop (𝓝 0) := by
    simpa only [pow_one] using hRate 1
  obtain ⟨ε,hε,hTaylor⟩ := edgeworth_clipped_characteristic_uniform_local_taylor
    (P := μ) hX.norm (fun x => norm_nonneg (X x)) (hMom 4 le_rfl) q hq hqLim
  obtain ⟨D,hD,hMomD⟩ := edgeworth_complex_directional_moment_bound X hX hMom
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let K := 100*D^3+5500*D^6+1200000*D^9
  let δ := fun n : ℕ => Real.exp (3/2) * (|ε n|+K*s n)
  have hLim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, abs_zero, mul_zero, add_zero] using
      (hε.abs.add (hsLim.const_mul K)).const_mul (Real.exp (3/2))
  have hWinLim : Tendsto (fun n : ℕ => 105*D^3*(s n*(q n)^3)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hRate 3).const_mul (105*D^3)
  have hSmallLim : Tendsto (fun n : ℕ => 4*D*(s n*q n)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      (hqLim.pow 2).const_mul (4*D)
  have hεAbs : Tendsto (fun n => |ε n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hε.abs
  refine ⟨δ,hLim,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hεAbs.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    hqLim.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    hSmallLim.eventually_le_const (show (0 : ℝ) < 1/2 by norm_num),
    hWinLim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)]
      with n hn hε₁ hq₁ hsmall hwindow
  intro t v ht hv z hz
  let L := 1+‖t‖
  let x := s n*L
  let M := edgeworthComplexMoment μ X n t v z
  let χ := edgeworthClippedDiskCharacteristic μ X n t v z
  let R := χ-(1+(M 2+M 3+M 4))
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := le_add_of_nonneg_right (norm_nonneg _)
  have hLq : L ≤ q n := by exact add_le_add le_rfl ht
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hx0 : 0 ≤ x := mul_nonneg (hs0 n) hL0
  have hxq : x ≤ s n*q n := mul_le_mul_of_nonneg_left hLq (hs0 n)
  have hns : (n : ℝ)*(s n)^2 = 1 := by
    change (n : ℝ)*((Real.sqrt (n : ℝ))⁻¹)^2 = 1
    rw [inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']
  have hTaylor' := hTaylor n hn (fun x => edgeworthComplexPhase t v z (X x)) L
    (edgeworth_complex_phase_measurable hX t v z).aemeasurable hL hLq
    (Eventually.of_forall fun x => (edgeworth_complex_projection_phase_bounds (X x) t v hv hz).2)
    (Eventually.of_forall fun x => (edgeworth_complex_projection_phase_bounds (X x) t v hv hz).1)
  change (n : ℝ)^2 * ‖χ - ∑ j ∈ Finset.range 5, M j‖ ≤ L^4*ε n at hTaylor'
  have hM0 : M 0 = 1 := by simp [M,edgeworthComplexMoment]
  have hM1 : M 1 = 0 := edgeworth_centered_complex_moment_one hInt₁ hMean n t v z
  have hMsum : (∑ j ∈ Finset.range 5, M j) = 1+(M 2+M 3+M 4) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hM0, hM1, zero_add, add_zero]
    ring
  rw [hMsum] at hTaylor'
  have hX4 : (n : ℝ)^2*x^4 = L^4 := calc
    _ = ((n : ℝ)*(s n)^2)^2*L^4 := by dsimp [x]; ring
    _ = _ := by rw [hns]; ring
  have hR : ‖R‖ ≤ |ε n| *x^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)^2 by positivity)
    calc
      _ ≤ L^4*ε n := hTaylor'
      _ ≤ L^4*|ε n| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = _ := by calc
        L^4*|ε n| = ((n : ℝ)^2*x^4)*|ε n| := by rw [hX4]
        _ = _ := by ring
  have hMbound (j : ℕ) (hj : j ≤ 4) : ‖M j‖ ≤ D*x^j :=
    (hMomD t v hv z hz (s n) (hs0 n) j hj).2
  have hX3 : (n : ℝ)*x^3 = s n*L^3 := calc
    _ = ((n : ℝ)*(s n)^2)*(s n*L^3) := by dsimp [x]; ring
    _ = _ := by rw [hns, one_mul]
  have hSmallX : 4*D*x^2 ≤ 1/2 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxq 2)
      (show 0 ≤ 4*D by positivity)).trans hsmall
  have hWindowX : 105*D^3*(n : ℝ)*x^3 ≤ 1 := by
    calc
      _ = 105*D^3*(s n*L^3) := by rw [mul_assoc, hX3]
      _ ≤ 105*D^3*(s n*(q n)^3) := by gcongr
      _ ≤ _ := hwindow
  have hPower := edgeworth_complex_power_gaussian_envelope n (M 2) (M 3) (M 4) R
    hD hx0 (hxq.trans hq₁) (abs_nonneg _) hε₁ (hMbound 2 (by decide))
    (hMbound 3 (by decide)) (hMbound 4 le_rfl) hR hSmallX hWindowX
  have hEq : 1+(M 2+M 3+M 4+R) = χ := by dsimp [R]; ring
  rw [hEq] at hPower
  have hxEq : L / Real.sqrt (n : ℝ) = x := by
    dsimp [x,s]
    rw [div_eq_mul_inv, mul_comm]
  have hScale := edgeworth_complex_power_normalized_envelope (D := D) (e := |ε n|) hN hD₀ hL
    (abs_nonneg _)
  dsimp only at hScale
  rw [hxEq] at hScale
  have hPower' := hPower.trans (mul_le_mul_of_nonneg_left hScale (Real.exp_nonneg _))
  have hGauss : Real.exp (((n : ℂ)*M 2).re) ≤ Real.exp (3/2)*Real.exp (-‖t‖^2/4) := by
    rw [← Complex.norm_exp, show (n : ℂ)*M 2 =
      -(‖t‖^2/2 : ℝ) - z * (⟪t,v⟫_ℝ : ℂ) - z^2 * ((‖v‖^2/2 : ℝ) : ℂ) from
        edgeworth_isotropic_complex_moment_two hInt₂ hIso hn t v z]
    exact edgeworth_gaussian_complex_directional_decay t v hv hz
  have hAct : (n : ℝ) * ‖χ^n - edgeworthComplexTwoTerms μ X n t v z‖ ≤
      (n : ℝ) * ((Real.exp (3/2)*Real.exp (-‖t‖^2/4)) * ((|ε n|+K*s n)*L^9/(n : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hN.le
    apply hPower'.trans
    have hKeq : (100*D^3+5500*D^6+1200000*D^9)/(Real.sqrt (n : ℝ)) = K*s n := by
      rw [div_eq_mul_inv]
    rw [hKeq]
    exact mul_le_mul_of_nonneg_right hGauss (by positivity)
  refine hAct.trans_eq ?_
  dsimp [δ,L]
  field_simp [hN.ne']

end Hansen_PSE.Ch09.SmoothEdgeworth
