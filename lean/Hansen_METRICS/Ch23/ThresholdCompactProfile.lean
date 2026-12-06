import Hansen_METRICS.Ch23.ThresholdProfileMeasurable
import Hansen_METRICS.Ch23.ThresholdCompactLimitTransfer

noncomputable section

open Filter MeasureTheory Set AsymptoticStatistics
open scoped BigOperators Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Sample-size-scaled improvement of the fitted threshold over the true cutoff. -/
def thresholdProfileImprovement {Ξ : Type*} {k₁ k₂ : ℕ} (n : ℕ) (ξ : Ξ)
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q : ℕ → Ξ → ℝ)
    (y : ℕ → ℕ → Ξ → ℝ) (γ₀ γhat : ℝ) : ℝ :=
  let l := profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
    (fun i => q i ξ) (fun i => y n i ξ)
  (n : ℝ)*(l γ₀ - l γhat)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Largest profile improvement on a compact interval in local units. -/
def thresholdCompactProfileImprovement {Ξ : Type*} {k₁ k₂ : ℕ} (n : ℕ) (ξ : Ξ)
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q : ℕ → Ξ → ℝ)
    (y : ℕ → ℕ → Ξ → ℝ) (γ₀ h : ℝ) (R : ℕ) : ℝ :=
  ⨆ t : Icc (-(R : ℝ)) (R : ℝ),
    thresholdProfileImprovement n ξ x₁ x₂ q y γ₀ (γ₀ + h*t.val)

theorem profiledThresholdLoss_nonneg {k₁ k₂ : ℕ} (n : ℕ)
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y : ℕ → ℝ) (t : ℝ) :
    0 ≤ profiledThresholdLoss n x₁ x₂ q y t := by
  unfold profiledThresholdLoss
  apply le_ciInf
  intro b
  positivity

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). If the global minimizing cutoff lies in a local compact interval
contained in the search set, the compact and full improvements agree. -/
theorem threshold_compact_profile_eq_of_minimizer {Ξ : Type*} {k₁ k₂ : ℕ}
    (n : ℕ) (ξ : Ξ) (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂])
    (q : ℕ → Ξ → ℝ) (y : ℕ → ℕ → Ξ → ℝ) (γ₀ γhat h : ℝ)
    (R : ℕ) (hh : 0 < h) {Γ : Set ℝ}
    (hSub : ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ), γ₀ + h*t ∈ Γ)
    (hFit : IsMinOn (profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
      (fun i => q i ξ) (fun i => y n i ξ)) Γ γhat)
    (hNear : |γhat - γ₀| ≤ (R : ℝ)*h) :
    thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ h R =
      thresholdProfileImprovement n ξ x₁ x₂ q y γ₀ γhat := by
  let T := Icc (-(R : ℝ)) (R : ℝ)
  have hAbs : |(γhat-γ₀)/h| ≤ R := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact hNear
  let t₀ : T := ⟨(γhat-γ₀)/h, abs_le.mp hAbs⟩
  let _ : Nonempty T := ⟨t₀⟩
  have ht₀ : γ₀+h*t₀.val = γhat := by
    change γ₀+h*((γhat-γ₀)/h) = γhat
    rw [mul_div_cancel₀ _ hh.ne']
    ring
  let l := profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
    (fun i => q i ξ) (fun i => y n i ξ)
  let G (t : T) := (n : ℝ)*(l γ₀-l (γ₀+h*t.val))
  have hUb (t : T) : G t ≤ (n : ℝ)*(l γ₀-l γhat) := by
    have h : l γhat ≤ l (γ₀+h*t.val) := hFit (hSub t.val t.prop)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (Nat.cast_nonneg _)
  refine le_antisymm (ciSup_le hUb) ?_
  have hb : BddAbove (range G) := ⟨_, forall_mem_range.2 hUb⟩
  have hGe := le_ciSup hb t₀
  change (n : ℝ)*(l γ₀-l (γ₀+h*t₀.val)) ≤ (⨆ t : T, G t) at hGe
  rwa [ht₀] at hGe

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Localization of the fitted cutoff and convergence of the compact
profile laws imply convergence of the full sample improvement. -/
theorem threshold_profileImprovement_weakLimit_of_compact {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ν : Measure ℝ} {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q : ℕ → Ξ → ℝ)
    (y : ℕ → ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (hy : ∀ n i, Measurable (y n i))
    (γ₀ : ℝ) (γhat : ℕ → Ξ → ℝ) (hγhat : ∀ n, Measurable (γhat n))
    {Γ : Set ℝ} (hγ : γ₀ ∈ interior Γ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0))
    (hFit : ∀ n, ∀ᵐ ξ ∂μ, IsMinOn (profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
      (fun i => q i ξ) (fun i => y n i ξ)) Γ (γhat n ξ))
    (hRate : ∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop, μ.real {ξ | M*h n ≤ |γhat n ξ-γ₀|} < ε)
    (νR : ℕ → Measure ℝ)
    (hC : ∀ R, WeakConvergesOuter (fun _ => μ)
      (fun n ξ => thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R) (νR R))
    (hL : WeakConverges νR ν) :
    WeakConverges (fun n => μ.map (fun ξ => thresholdProfileImprovement n ξ x₁ x₂ q y γ₀ (γhat n ξ))) ν := by
  let Z (n : ℕ) (ξ : Ξ) := thresholdProfileImprovement n ξ x₁ x₂ q y γ₀ (γhat n ξ)
  let Zc (R n : ℕ) (ξ : Ξ) := thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R
  have hm (n : ℕ) : Measurable (Z n) := by
    have hQ₀ := measurable_profiledThresholdLoss n x₁ x₂ q (y n) (fun _ => γ₀)
      hx₁ hx₂ hq (hy n) measurable_const
    have hQhat := measurable_profiledThresholdLoss n x₁ x₂ q (y n) (γhat n) hx₁ hx₂ hq (hy n) (hγhat n)
    exact (hQ₀.sub hQhat).const_mul _
  refine threshold_weakLimit_of_compact_localization Z Zc νR hm hC ?_ hL
  intro η hη K
  obtain ⟨M,hM,hTail⟩ := hRate η hη
  obtain ⟨R,hR⟩ := exists_nat_ge (max (K : ℝ) M)
  have hRK : K ≤ R := by exact_mod_cast (le_max_left (K : ℝ) M).trans hR
  have hRM : M ≤ (R : ℝ) := (le_max_right (K : ℝ) M).trans hR
  refine ⟨R,hRK,?_⟩
  obtain ⟨d,hd,hΓ⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hγ)
  have hH : Tendsto (fun n => (R : ℝ)*h n) atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (R : ℝ)
  filter_upwards [hTail,hH.eventually (Iio_mem_nhds hd)] with n hn hne
  have hInside (t : ℝ) (ht : t ∈ Icc (-(R : ℝ)) (R : ℝ)) : γ₀+h n*t ∈ Γ := by
    apply hΓ
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (hh n)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (hh n).le).trans_lt (by
      simpa only [mul_comm] using hne)
  let B := {ξ | |γhat n ξ-γ₀| > (R : ℝ)*h n}
  have hSub : ∀ᵐ ξ ∂μ, ξ ∈ {ξ | Z n ξ ≠ Zc R n ξ} → ξ ∈ B := by
    filter_upwards [hFit n] with ξ hmin hne
    change (R : ℝ)*h n < |γhat n ξ-γ₀|
    apply lt_of_not_ge
    intro hNear
    exact hne (threshold_compact_profile_eq_of_minimizer n ξ x₁ x₂ q y γ₀ (γhat n ξ)
      (h n) R (hh n) hInside hmin hNear).symm
  have hMass : μ.real {ξ | Z n ξ ≠ Zc R n ξ} ≤ μ.real B :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hSub)
  refine hMass.trans ?_
  refine (measureReal_mono ?_).trans hn.le
  intro ξ hx
  exact ((mul_le_mul_of_nonneg_right hRM (hh n).le).trans_lt hx).le

end Hansen_METRICS.Ch23
