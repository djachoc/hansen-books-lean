import Hansen_METRICS.Ch29.HonestForestRateExponents

noncomputable section

open Filter
open scoped Topology

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). If the signal energy decays at a polynomial rate, an
arbitrarily small loss in the local estimation-weight lower bound gives the same
lower bound for the full first projection. -/
theorem forest_incrementality_of_signal_decay
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (v signal : ℕ → ℝ)
    {a B c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hSignal : ∀ᶠ n in atTop, signal n ≤ B * (s n : ℝ)^(-a))
    (hLocal : ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, c ≤ C * (s n : ℝ)^b * ((s n : ℝ)*v n + signal n)) :
    ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ n in atTop, κ * (s n : ℝ)^(-ε) ≤ (s n : ℝ)*v n := by
  intro ε hε
  let b := min (ε / 2) (a / 2)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbε : b ≤ ε := (min_le_left _ _).trans (by linarith)
  have hba : b < a := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C, hC, hLoc⟩ := hLocal b hb
  have hsReal : Tendsto (fun n => (s n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hPow : Tendsto (fun n => (s n : ℝ)^(b-a)) atTop (𝓝 0) := by
    rw [show b-a = -(a-b) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hba)).comp hsReal
  have hSmall : Tendsto (fun n => (C*B)*(s n : ℝ)^(b-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C*B)).mul hPow
  refine ⟨c/(2*C), by positivity, ?_⟩
  filter_upwards [hLoc, hSignal, hSmall.eventually
    (Iio_mem_nhds (by positivity : 0 < c/2)), hs.eventually_ge_atTop 1]
    with n hLocn hSign hsmall hOne
  let x : ℝ := s n
  have hx1 : 1 ≤ x := by
    change (1 : ℝ) ≤ (s n : ℝ)
    exact_mod_cast hOne
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hxb : 0 < x^b := Real.rpow_pos_of_pos hx _
  have hScale : 0 < C*x^b := mul_pos hC hxb
  have hError : C*x^b*signal n ≤ c/2 := by
    calc
      _ ≤ C*x^b*(B*x^(-a)) := mul_le_mul_of_nonneg_left hSign hScale.le
      _ = (C*B)*x^(b-a) := by
        rw [sub_eq_add_neg, Real.rpow_add hx]
        ring
      _ ≤ _ := hsmall.le
  change c ≤ C*x^b*(x*v n + signal n) at hLocn
  rw [mul_add] at hLocn
  have hHalf : c/2 ≤ (x*v n)*(C*x^b) := by
    rw [mul_comm (x*v n)]
    linarith only [hLocn, hError]
  calc
    c/(2*C)*x^(-ε) ≤ c/(2*C)*x^(-b) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hbε)) (by positivity)
    _ = (c/2)/(C*x^b) := by
      rw [Real.rpow_neg hx.le]
      field_simp [hC.ne', hxb.ne']
    _ ≤ _ := (div_le_iff₀ hScale).2 hHalf

/-- ECON Result (29.17). A small feature-region mass converts a weighted
projection estimate into a loss of only the chosen power of the sample size. -/
theorem forest_localized_projection_numeric {s M b A c v signal : ℝ}
    (hs : 0 < s) (hv : 0 ≤ v) (hSignal : 0 ≤ signal)
    (hMass : A ≤ M*s^(b-1))
    (hRole : c ≤ s*A*(2*(s*v)+2*signal)) :
    c ≤ (2*M)*s^b*(s*v + signal) := by
  have hEnergy : 0 ≤ 2*(s*v)+2*signal := by positivity
  have hScale : s*s^(b-1) = s^b := by
    rw [Real.rpow_sub_one hs.ne']
    field_simp [hs.ne']
  calc
    c ≤ s*A*(2*(s*v)+2*signal) := hRole
    _ ≤ (s*(M*s^(b-1)))*(2*(s*v)+2*signal) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass hs.le) hEnergy
    _ = (2*M)*s^b*(s*v+signal) := by
      rw [show s*(M*s^(b-1)) = M*s^b by rw [mul_left_comm, hScale]]
      ring

end Hansen_METRICS.Ch29
