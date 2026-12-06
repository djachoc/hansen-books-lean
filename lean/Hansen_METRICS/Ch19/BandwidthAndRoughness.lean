import Hansen_PSE.Ch17.IMSEAndEpanechnikov
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Asymptotics.Defs

noncomputable section

open Asymptotics Filter MeasureTheory Set

namespace Hansen_METRICS.Ch19

/-- ECON Theorem 19.11. Integrated leading asymptotic risk at a common bandwidth.
The dimension enters through the variance denominator. -/
def bandwidthRisk (d : ℕ) (B C : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  B * h ^ 4 + C / ((n : ℝ) * h ^ d)

private def risk (d B C n h : ℝ) : ℝ :=
  B * h ^ (4 : ℝ) + C / (n * h ^ d)

private theorem bandwidthRisk_eq_risk (d : ℕ) (B C : ℝ) (n : ℕ) (h : ℝ) :
    bandwidthRisk d B C n h = risk d B C n h := by
  have h4 : h ^ (4 : ℝ) = h ^ (4 : ℕ) := Real.rpow_natCast h 4
  simp only [bandwidthRisk, risk, h4, Real.rpow_natCast]

private theorem risk_at_power_bandwidth {d B C c : ℝ} (hd : 0 < d) (hc : 0 < c)
    {n : ℝ} (hn : 0 < n) :
    risk d B C n (c * n ^ (-(1 / (4 + d)))) =
      (B * c ^ (4 : ℝ) + C / c ^ d) * n ^ (-(4 / (4 + d))) := by
  have hd' : 4 + d ≠ 0 := by positivity
  have hn' : 0 ≤ n ^ (-(1 / (4 + d))) := Real.rpow_nonneg hn.le _
  have hN4 : (n ^ (-(1 / (4 + d)))) ^ (4 : ℝ) = n ^ (-(4 / (4 + d))) := by
    rw [← Real.rpow_mul hn.le]
    congr 1
    field_simp
  have hNd : n * (n ^ (-(1 / (4 + d)))) ^ d = n ^ (4 / (4 + d)) := by
    rw [← Real.rpow_mul hn.le]
    calc
      _ = n ^ (1 : ℝ) * n ^ (-(1 / (4 + d)) * d) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hn]
        congr 1
        field_simp
        ring
  unfold risk
  rw [Real.mul_rpow hc.le hn', Real.mul_rpow hc.le hn', hN4,
    mul_left_comm n (c ^ d), hNd, Real.rpow_neg hn.le]
  ring

set_option maxHeartbeats 600000 in
private theorem power_risk_minimizer {d B C n : ℝ} (hd : 0 < d) (hB : 0 < B)
    (hC : 0 < C) (hn : 0 < n) :
    let h₀ := (d * C / (4 * B * n)) ^ (1 / (4 + d))
    0 < h₀ ∧ IsMinOn (risk d B C n) (Ioi 0) h₀ ∧
      (∀ h > 0, h ≠ h₀ → risk d B C n h₀ < risk d B C n h) ∧
      risk d B C n h₀ =
        (1 + 4 / d) * B ^ (d / (4 + d)) * (d * C / 4) ^ (4 / (4 + d)) *
          n ^ (-(4 / (4 + d))) := by
  let D := 4 + d
  let base := d * C / (4 * B * n)
  let h₀ := base ^ (1 / D)
  change 0 < h₀ ∧ IsMinOn (risk d B C n) (Ioi 0) h₀ ∧
    (∀ h > 0, h ≠ h₀ → risk d B C n h₀ < risk d B C n h) ∧
    risk d B C n h₀ = (1 + 4 / d) * B ^ (d / D) * (d * C / 4) ^ (4 / D) * n ^ (-(4 / D))
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : 0 < base := by dsimp [base]; positivity
  have hh₀ : 0 < h₀ := Real.rpow_pos_of_pos hb _
  have hpow : h₀ ^ D = base := by
    dsimp only [h₀]
    rw [← Real.rpow_mul hb.le, one_div_mul_cancel hD.ne', Real.rpow_one]
  have hbalance : C / (n * h₀ ^ d) = (4 / d) * B * h₀ ^ (4 : ℝ) := by
    apply (div_eq_iff (mul_ne_zero hn.ne' (Real.rpow_pos_of_pos hh₀ _).ne')).2
    calc
      C = ((4 / d) * B * n) * base := by dsimp only [base]; field_simp
      _ = ((4 / d) * B * n) * (h₀ ^ (4 : ℝ) * h₀ ^ d) := by
        rw [← Real.rpow_add hh₀]
        exact congrArg (fun z : ℝ => ((4 / d) * B * n) * z) hpow.symm
      _ = _ := by ring
  have hvalue : risk d B C n h₀ = (1 + 4 / d) * (B * h₀ ^ (4 : ℝ)) := by
    unfold risk
    rw [hbalance]
    ring
  have hvaluePos : 0 < risk d B C n h₀ := by rw [hvalue]; positivity
  let w := d / D
  let v := 4 / D
  have hw : 0 < w := div_pos hd hD
  have hv : 0 < v := div_pos (by norm_num) hD
  have hwv : w + v = 1 := by dsimp only [w, v, D]; field_simp; ring
  have hexp : (4 : ℝ) * w + (-d) * v = 0 := by
    dsimp only [w, v]
    field_simp
    ring
  have hstandard h (hh : 0 < h) :
      risk d B C n h =
        risk d B C n h₀ * (w * (h / h₀) ^ (4 : ℝ) + v * (h / h₀) ^ (-d)) := by
    have hratio := div_pos hh hh₀
    have hratio₄ := Real.div_rpow hh.le hh₀.le (4 : ℝ)
    have hratio_d := Real.div_rpow hh.le hh₀.le d
    rw [hvalue, hratio₄, Real.rpow_neg hratio.le, hratio_d, inv_div]
    have hV : C = (4 / d) * B * h₀ ^ (4 : ℝ) * (n * h₀ ^ d) :=
      (div_eq_iff (mul_ne_zero hn.ne' (Real.rpow_pos_of_pos hh₀ _).ne')).1 hbalance
    unfold risk
    rw [hV]
    dsimp only [w, v]
    field_simp [(Real.rpow_pos_of_pos hh _).ne', (Real.rpow_pos_of_pos hh₀ _).ne', hd.ne', hD.ne']
    dsimp only [D]
    ring
  have hgeometric h (hh : 0 < h) :
      ((h / h₀) ^ (4 : ℝ)) ^ w * ((h / h₀) ^ (-d)) ^ v = 1 := by
    have hq := div_pos hh hh₀
    rw [← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_add hq, hexp, Real.rpow_zero]
  refine ⟨hh₀, ?_, ?_, ?_⟩
  · intro h hh
    change risk d B C n h₀ ≤ risk d B C n h
    have hq := div_pos hh hh₀
    have hge := Real.geom_mean_le_arith_mean2_weighted hw.le hv.le
      (Real.rpow_pos_of_pos hq (4 : ℝ)).le (Real.rpow_pos_of_pos hq (-d)).le hwv
    rw [hgeometric h hh] at hge
    rw [hstandard h hh]
    exact le_mul_of_one_le_right hvaluePos.le hge
  · intro h hh hne
    have hq := div_pos hh hh₀
    have hneq : (h / h₀) ^ (4 : ℝ) ≠ (h / h₀) ^ (-d) := by
      intro heq
      have hqD : (h / h₀) ^ D = 1 := by
        dsimp only [D]
        rw [Real.rpow_add hq, heq, Real.rpow_neg hq.le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hq d).ne']
      have hratio : h / h₀ = 1 :=
        (Real.rpow_left_inj hq.le zero_le_one hD.ne').1 (by simpa using hqD)
      exact hne (by simpa using (div_eq_iff hh₀.ne').1 hratio)
    have hstrict := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw hv
      (Real.rpow_pos_of_pos hq (4 : ℝ)).le (Real.rpow_pos_of_pos hq (-d)).le hwv).2 hneq
    rw [hgeometric h hh] at hstrict
    rw [hstandard h hh]
    exact lt_mul_of_one_lt_right hvaluePos hstrict
  · rw [hvalue]
    have hh₀4 : h₀ ^ (4 : ℝ) = base ^ (4 / D) := by
      dsimp only [h₀]
      rw [← Real.rpow_mul hb.le]
      congr 1
      field_simp
    rw [hh₀4]
    have hbase : base = (d * C / 4) / (B * n) := by
      dsimp [base]
      field_simp
    rw [hbase, Real.div_rpow (by positivity : 0 ≤ d * C / 4) (mul_nonneg hB.le hn.le),
      Real.mul_rpow hB.le hn.le, Real.rpow_neg hn.le]
    have hBpow : B ^ (d / D) * B ^ (4 / D) = B := by
      rw [← Real.rpow_add hB]
      have he : d / D + 4 / D = 1 := hwv
      rw [he, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hB _).ne', (Real.rpow_pos_of_pos hn _).ne']
    exact hBpow.symm.trans (mul_comm _ _)

/-- ECON Theorem 19.11. Exact optimal multivariate common bandwidth, its risk, and
the risk order for any positive multiple of the optimal power of sample size. -/
theorem theorem_19_11 (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (B R σ₂ : ℝ)
    (hB : 0 < B) (hR : 0 < R) (hσ₂ : 0 < σ₂) :
    let h₀ := ((d : ℝ) * R ^ d * σ₂ / (4 * B * n)) ^ (1 / (4 + (d : ℝ)))
    0 < h₀ ∧ IsMinOn (bandwidthRisk d B (R ^ d * σ₂) n) (Ioi 0) h₀ ∧
      (∀ h > 0, h ≠ h₀ → bandwidthRisk d B (R ^ d * σ₂) n h₀ <
        bandwidthRisk d B (R ^ d * σ₂) n h) ∧
      bandwidthRisk d B (R ^ d * σ₂) n h₀ =
        (1 + 4 / (d : ℝ)) * B ^ ((d : ℝ) / (4 + (d : ℝ))) *
          ((d : ℝ) * R ^ d * σ₂ / 4) ^ (4 / (4 + (d : ℝ))) *
          (n : ℝ) ^ (-(4 / (4 + (d : ℝ)))) ∧
      ∀ c > 0, (fun s : ℕ => bandwidthRisk d B (R ^ d * σ₂) s
        (c * (s : ℝ) ^ (-(1 / (4 + (d : ℝ)))))) =O[atTop]
          (fun s : ℕ => (s : ℝ) ^ (-(4 / (4 + (d : ℝ))))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : 0 < R ^ d * σ₂ := mul_pos (pow_pos hR d) hσ₂
  obtain ⟨hh, hm, hstrict, hv⟩ :=
    power_risk_minimizer (d := d) (n := n) hd' hB hC hn'
  have hRiskEq : bandwidthRisk d B (R ^ d * σ₂) n = risk d B (R ^ d * σ₂) n :=
    funext (bandwidthRisk_eq_risk d B (R ^ d * σ₂) n)
  simp only [hRiskEq, bandwidthRisk_eq_risk]
  rw [mul_assoc (d : ℝ) (R ^ d) σ₂]
  refine ⟨hh, hm, hstrict, hv, fun c hc => ?_⟩
  refine IsBigO.of_bound ‖B * c ^ (4 : ℝ) + (R ^ d * σ₂) / c ^ (d : ℝ)‖ ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : (0 : ℝ) < s := by exact_mod_cast (zero_lt_one.trans_le hs)
  rw [risk_at_power_bandwidth hd' hc hs', norm_mul]

/-- ECON Theorem 19.11. The leading risk is `O(n^{-4/(4+d)})` along every bandwidth sequence
whose ratio to `n^{-1/(4+d)}` stays eventually in a compact subset of `(0, ∞)`. -/
theorem theorem_19_11_bounded_ratio (d : ℕ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : ℕ → ℝ)
    (hlo : ∀ᶠ s : ℕ in atTop, c₁ ≤ (s : ℝ) ^ (1 / (4 + (d : ℝ))) * h s)
    (hhi : ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ (1 / (4 + (d : ℝ))) * h s ≤ c₂) :
    (fun s : ℕ => bandwidthRisk d B C s (h s)) =O[atTop]
      (fun s : ℕ => (s : ℝ) ^ (-(4 / (4 + (d : ℝ))))) := by
  refine IsBigO.of_bound (B * c₂ ^ 4 + C / c₁ ^ d) ?_
  filter_upwards [hlo, hhi, eventually_ge_atTop 1] with s hl hu hs
  have hs' : (0 : ℝ) < s := by exact_mod_cast (zero_lt_one.trans_le hs)
  set a := (s : ℝ) ^ (1 / (4 + (d : ℝ))) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos hs' _
  set t := a * h s with ht_def
  have ht : 0 < t := hc₁.trans_le hl
  have hh : h s = t / a := by rw [ht_def]; field_simp
  have hpow : a ^ (4 + d) = s := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hs'.le]
    have h1 : (1 / (4 + (d : ℝ))) * ((4 + d : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [h1, Real.rpow_one]
  have hs_eq : (s : ℝ) = a ^ 4 * a ^ d := by rw [← pow_add, hpow]
  have hneg : (s : ℝ) ^ (-(4 / (4 + (d : ℝ)))) = (a ^ 4)⁻¹ := by
    rw [Real.rpow_neg hs'.le, ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hs'.le]
    congr 2
    push_cast
    ring
  have hrisk : bandwidthRisk d B C s (h s) = (B * t ^ 4 + C / t ^ d) * (a ^ 4)⁻¹ := by
    have hta : a ^ d * (t / a) ^ d = t ^ d := by rw [div_pow]; field_simp
    rw [bandwidthRisk, hh, hs_eq, mul_assoc, hta, div_pow]
    field_simp
    try ring
  rw [hrisk, hneg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu 4) hB)
    (div_le_div_of_nonneg_left hC (pow_pos hc₁ d) (pow_le_pow_left₀ hc₁.le hl d))

/-- ECON Theorem 19.3. Exact optimal univariate bandwidth and minimum integrated
leading risk, with the sample-size order at any positive bandwidth constant. -/
theorem theorem_19_3 (n : ℕ) (hn : 0 < n) (B R σ₂ : ℝ)
    (hB : 0 < B) (hR : 0 < R) (hσ₂ : 0 < σ₂) :
    let h₀ := (R * σ₂ / (4 * B)) ^ (1 / (5 : ℝ)) * (n : ℝ) ^ (-(1 / (5 : ℝ)))
    let A := fun h : ℝ => B * h ^ 4 + R * σ₂ / ((n : ℝ) * h)
    0 < h₀ ∧ IsMinOn A (Ioi 0) h₀ ∧ (∀ h > 0, h ≠ h₀ → A h₀ < A h) ∧
      A h₀ = 5 * (4 : ℝ) ^ (-(4 / (5 : ℝ))) * B ^ (1 / (5 : ℝ)) *
        (R * σ₂) ^ (4 / (5 : ℝ)) * (n : ℝ) ^ (-(4 / (5 : ℝ))) ∧
      ∀ c > 0, (fun s : ℕ => B * (c * (s : ℝ) ^ (-(1 / (5 : ℝ)))) ^ 4 +
        R * σ₂ / ((s : ℝ) * (c * (s : ℝ) ^ (-(1 / (5 : ℝ)))))) =O[atTop]
          (fun s : ℕ => (s : ℝ) ^ (-(4 / (5 : ℝ)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := theorem_19_11 1 n one_pos hn B R σ₂ hB hR hσ₂
  simp only [bandwidthRisk, pow_one, Nat.cast_one, one_mul,
    show (4 : ℝ) + 1 = 5 by norm_num, show 1 + (4 : ℝ) / 1 = 5 by norm_num] at h
  have hbase : (R * σ₂ / (4 * B * n)) ^ (1 / (5 : ℝ)) =
      (R * σ₂ / (4 * B)) ^ (1 / (5 : ℝ)) * (n : ℝ) ^ (-(1 / (5 : ℝ))) := by
    rw [show R * σ₂ / (4 * B * n) = (R * σ₂ / (4 * B)) / n by field_simp,
      Real.div_rpow (by positivity : 0 ≤ R * σ₂ / (4 * B)) hn'.le, Real.rpow_neg hn'.le]
    rfl
  rw [hbase] at h
  have hpower : (R * σ₂ / 4) ^ (4 / (5 : ℝ)) =
      (R * σ₂) ^ (4 / (5 : ℝ)) * (4 : ℝ) ^ (-(4 / (5 : ℝ))) := by
    rw [Real.div_rpow (mul_nonneg hR.le hσ₂.le) (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    ring
  rw [hpower] at h
  obtain ⟨hh, hm, hs, hv, hO⟩ := h
  have hA : bandwidthRisk 1 B (R * σ₂) n =
      (fun h : ℝ => B * h ^ 4 + R * σ₂ / ((n : ℝ) * h)) := by
    funext h
    simp only [bandwidthRisk, pow_one]
  rw [hA] at hm
  refine ⟨hh, hm, hs, ?_, hO⟩
  dsimp only
  rw [hv]
  ring

/-- ECON Theorem 19.3. The univariate leading risk is `O(n^{-4/5})` along every bandwidth
sequence with `c₁ ≤ n^{1/5} h_n ≤ c₂` eventually. -/
theorem theorem_19_3_bounded_ratio (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : ℕ → ℝ)
    (hlo : ∀ᶠ s : ℕ in atTop, c₁ ≤ (s : ℝ) ^ (1 / (5 : ℝ)) * h s)
    (hhi : ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ (1 / (5 : ℝ)) * h s ≤ c₂) :
    (fun s : ℕ => B * h s ^ 4 + C / ((s : ℝ) * h s)) =O[atTop]
      (fun s : ℕ => (s : ℝ) ^ (-(4 / (5 : ℝ)))) := by
  have e : (4 : ℝ) + ((1 : ℕ) : ℝ) = 5 := by norm_num
  have H := theorem_19_11_bounded_ratio 1 B C hB hC hc₁ h (by rw [e]; exact hlo) (by rw [e]; exact hhi)
  rw [e] at H
  simpa only [bandwidthRisk, pow_one] using H

/-- ECON Theorem 19.4. The normalized Epanechnikov kernel has roughness
`3 * sqrt 5 / 25` and minimizes roughness among kernels of unit second moment.
The optimized leading integrated risk is increasing in that roughness. -/
theorem theorem_19_4 {K : ℝ → ℝ} (hKm : Measurable K) (hK : ∀ u, 0 ≤ K u)
    (hI : Integrable K) (hOne : (∫ u, K u) = 1)
    (hI₂ : Integrable (fun u => u ^ 2 * K u)) (hTwo : (∫ u, u ^ 2 * K u) = 1)
    (hLp : MemLp K 2 volume) :
    let R := fun (J : ℝ → ℝ) => ∫ u, (J u) ^ 2
    R Hansen_PSE.Ch17.epanechnikovKernel = 3 * Real.sqrt 5 / 25 ∧
      R Hansen_PSE.Ch17.epanechnikovKernel ≤ R K ∧
      ∀ B σ₂ : ℝ, 0 ≤ B → 0 ≤ σ₂ → ∀ n : ℕ, 0 < n →
        5 * (4 : ℝ) ^ (-(4 / (5 : ℝ))) *
            ((R Hansen_PSE.Ch17.epanechnikovKernel) ^ 4 * B * σ₂ ^ 4) ^ (1 / (5 : ℝ)) *
            (n : ℝ) ^ (-(4 / (5 : ℝ))) ≤
          5 * (4 : ℝ) ^ (-(4 / (5 : ℝ))) *
            ((R K) ^ 4 * B * σ₂ ^ 4) ^ (1 / (5 : ℝ)) * (n : ℝ) ^ (-(4 / (5 : ℝ))) := by
  have hlo := (Hansen_PSE.Ch17.theorem_17_4 hKm hK hI hOne hI₂ hTwo hLp.integrable_sq).1
  have he : (∫ u, (Hansen_PSE.Ch17.epanechnikovKernel u) ^ 2) = 3 * Real.sqrt 5 / 25 :=
    Hansen_PSE.Ch17.epanechnikovKernel_roughness
  have hle : (∫ u, (Hansen_PSE.Ch17.epanechnikovKernel u) ^ 2) ≤ ∫ u, (K u) ^ 2 := by
    rw [he]
    exact hlo
  refine ⟨he, hle, fun B σ₂ hB hσ₂ n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : 0 ≤ ∫ u, (Hansen_PSE.Ch17.epanechnikovKernel u) ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn'.le _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hne hle 4) hB)
    (pow_nonneg hσ₂ _)

/-- ECON Theorem 19.4. Equality in the roughness bound holds exactly for kernels a.e.
equal to the normalized Epanechnikov kernel. -/
theorem theorem_19_4_unique {K : ℝ → ℝ} (hKm : Measurable K) (hK : ∀ u, 0 ≤ K u)
    (hI : Integrable K) (hOne : (∫ u, K u) = 1)
    (hI₂ : Integrable (fun u => u ^ 2 * K u)) (hTwo : (∫ u, u ^ 2 * K u) = 1)
    (hLp : MemLp K 2 volume) :
    (∫ u, (K u) ^ 2) = (∫ u, (Hansen_PSE.Ch17.epanechnikovKernel u) ^ 2) ↔
      K =ᵐ[volume] Hansen_PSE.Ch17.epanechnikovKernel := by
  have h := (Hansen_PSE.Ch17.theorem_17_4 hKm hK hI hOne hI₂ hTwo hLp.integrable_sq).2.1
  have he : (∫ u, (Hansen_PSE.Ch17.epanechnikovKernel u) ^ 2) = 3 * Real.sqrt 5 / 25 :=
    Hansen_PSE.Ch17.epanechnikovKernel_roughness
  rw [he]
  exact h

end Hansen_METRICS.Ch19
