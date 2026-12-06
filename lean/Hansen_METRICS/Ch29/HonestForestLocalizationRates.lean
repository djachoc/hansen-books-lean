import Hansen_METRICS.Ch29.HonestForestLocalizedFeatures
import Hansen_METRICS.Ch29.HonestForestDiameterRates

noncomputable section

open Filter MeasureTheory Real Set
open scoped Classical Topology

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). The power in the uniform small-rectangle estimate
can be taken arbitrarily close to one. -/
theorem forest_choose_localization_exponents (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ b c : ℝ, b ∈ Ioo (0 : ℝ) c ∧ c < 1 ∧
      ∃ N : ℕ, 0 < N ∧ d ≤ N ∧ 1-η ≤ b ∧ 1-η ≤ b*((N-d:ℕ):ℝ)/(N:ℝ) := by
  obtain ⟨b,hb₀,hb₁⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) (by linarith only [hη] : 1-η < 1))
  obtain ⟨c,hbc,hc⟩ := exists_between hb₁
  have hb : 0 < b := (le_max_left _ _).trans_lt hb₀
  have hGap : 0 < b-(1-η) := sub_pos.mpr ((le_max_right _ _).trans_lt hb₀)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (d:ℝ) (b*(d:ℝ)/(b-(1-η))))
  have hDN : (d:ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN₀ : 0 < (N:ℝ) := (Nat.cast_nonneg d).trans_lt hDN
  have hNd : d ≤ N := Nat.cast_le.mp hDN.le
  refine ⟨b,c,⟨hb,hbc⟩,hc,N,Nat.cast_pos.mp hN₀,hNd,(le_max_right _ _).trans hb₀.le,?_⟩
  have hMul := (div_lt_iff₀ hGap).mp ((le_max_right _ _).trans_lt hN)
  apply (le_div_iff₀ hN₀).2
  rw [Nat.cast_sub hNd]
  linarith only [hMul]

/-- ECON Result (29.17). A grid cutoff s^(-c) detects every rectangle of
volume above s^(-b) that could contain at most 2k−1 estimation points. -/
theorem forest_localization_rate_gates {d k : ℕ} {b c : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) c) (hc : c < 1) :
    ∀ᶠ s : ℕ in atTop,
      let p₀ := (s:ℝ)^(-c)
      let q := (s:ℝ)^(-b)
      2 ≤ s ∧ 0 < p₀ ∧ 2/(s:ℝ) ≤ p₀ ∧ p₀+2*(d:ℝ)/(s:ℝ) ≤ q ∧
      ((2*k-1 : ℕ):ℝ) < (1-(1/2:ℝ))*((s:ℝ)/3)*(q-2*(d:ℝ)/(s:ℝ)) := by
  have hc₀ : 0 < c := hb.1.trans hb.2
  have hGates := forest_diameter_rate_gates (d := d) (k := k) (ε := 1/2) (η := c/2) (b := c)
    (by norm_num) ⟨by linarith only [hc₀],by linarith only [hc₀]⟩ hc
  have hPower : Tendsto (fun s : ℕ => (s:ℝ)^(b-c)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (sub_pos.mpr hb.2)).comp tendsto_natCast_atTop_atTop using 1
    ext s
    simp only [Function.comp_apply]
    congr 1
    ring
  have hOccupancy : Tendsto (fun s : ℕ => (s:ℝ)^(1-b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr (hb.2.trans hc))).comp tendsto_natCast_atTop_atTop
  have hSmall := hPower.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
  have hBig := tendsto_atTop.1 hOccupancy (12*((2*k-1 : ℕ):ℝ)+1)
  filter_upwards [hGates,hSmall,hBig] with s hgate hsmall hbig
  obtain ⟨hs,hp₀,hmesh,hΔ,_,_⟩ := hgate
  let p₀ := (s:ℝ)^(-c)
  let q := (s:ℝ)^(-b)
  let Δ := 2*(d:ℝ)/(s:ℝ)
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < q := rpow_pos_of_pos hs₀ _
  have hRat : (s:ℝ)^(b-c)*q = p₀ := by
    unfold q p₀
    rw [← rpow_add hs₀, show b-c + -b = -c by ring]
  have hpq : p₀ ≤ (1/2)*q :=
    hRat ▸ mul_le_mul_of_nonneg_right hsmall.le hq.le
  have hΔ' : Δ ≤ q/2 := by
    change Δ ≤ (1/2)*p₀ at hΔ
    linarith only [hΔ,hpq,hq]
  have hCut : p₀+Δ ≤ q := by linarith only [hpq,hΔ']
  refine ⟨hs,hp₀,hmesh,hCut,?_⟩
  have hID : (s:ℝ)^(1-b) = (s:ℝ)*q := by
    unfold q
    rw [show 1-b = 1 + -b by ring, rpow_add hs₀,rpow_one]
  have hSimple : ((2*k-1 : ℕ):ℝ) < (s:ℝ)*q/12 := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 12)).2
    rw [← hID]
    linarith only [hbig]
  refine hSimple.trans_le ?_
  calc
    _ = (1-(1/2:ℝ))*((s:ℝ)/3)*(q/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hΔ'])
      (mul_nonneg (by norm_num) (div_nonneg hs₀.le (by norm_num)))

/-- The observation-level probability of the localization region equals its
probability under the feature marginal. -/
theorem forest_localized_observation_measureReal {d : ℕ} (Q : Measure ((Fin d → ℝ) × ℝ))
    (hLaw : Measure.map Prod.fst Q = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (x : Fin d → ℝ) (r q : ℝ) :
    Q.real (Prod.fst ⁻¹' forestLocalizedFeatures x r q) =
      (volume.restrict (Icc (0 : Fin d → ℝ) 1)).real (forestLocalizedFeatures x r q) := by
  rw [measureReal_def, measureReal_def, ← hLaw,
    Measure.map_apply measurable_fst (forestLocalizedFeatures_measurableSet x r q)]

end Hansen_METRICS.Ch29
