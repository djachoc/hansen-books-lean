import Hansen_METRICS.Ch29.ForestKernelRemainder

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped BigOperators Classical ENNReal Topology

namespace Hansen_METRICS.Ch29

variable {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]

/-- The first-coordinate score, with the empty kernel's score defined to be zero. -/
noncomputable def forestFirstKernelScore (Q : Measure E) {s : ℕ}
    (τ : (Fin s → E) → ℝ) : E → ℝ :=
  if h : 0 < s then forestKernelScore Q τ ⟨0, h⟩ else 0

theorem forest_firstKernelScore_eq_update_zero (Q : Measure E) {s : ℕ}
    (τ : (Fin s → E) → ℝ) (z : E) :
    forestFirstKernelScore Q τ z =
      (∫ y, τ (fun i => if i.val = 0 then z else y i) ∂Measure.pi (fun _ : Fin s => Q)) -
        ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q) := by
  unfold forestFirstKernelScore
  by_cases hs : 0 < s
  · rw [dite_eq_left hs, forestKernelScore]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => congrArg τ (by
      funext i
      by_cases hi : i = (⟨0, hs⟩ : Fin s)
      · subst i
        simp
      · have hi' : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
        rw [Function.update_of_ne hi]
        simp [hi'])
  · have hs' : s = 0 := Nat.eq_zero_of_not_pos hs
    subst s
    rw [dite_eq_right hs]
    have hAll (y : Fin 0 → E) : (fun i : Fin 0 => if i.val = 0 then z else y i) = y := by
      funext i
      exact Fin.elim0 i
    simp only [Pi.zero_apply, hAll, sub_self]

set_option maxHeartbeats 1400000 in
/-- Gaussian limit for the exact symmetric subsample average under quantitative
second-moment, variance, bias, and truncation rates. -/
theorem forest_symmetric_subsample_gaussian_of_rates
    (Q : Measure E) [IsProbabilityMeasure Q] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Z : ℕ → Ξ → E) (hZ : ∀ i, Measurable (Z i))
    (hInd : iIndepFun Z μ) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : μ.map (Z 0) = Q) (s : ℕ → ℕ)
    (τ : ∀ n, (Fin (s n) → E) → ℝ) (target : ℝ)
    (hs : ∀ n, s n ≤ n) (hsPos : ∀ᶠ n in atTop, 0 < s n)
    (hFraction : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 0))
    (hτ : ∀ n, Measurable (τ n))
    (hτ₂ : ∀ n, MemLp (τ n) 2 (Measure.pi (fun _ : Fin (s n) => Q)))
    (hSymm : ∀ n data (p : Equiv.Perm (Fin (s n))), τ n (data ∘ p) = τ n data)
    (K₂ Kp δ : ℝ) (hδ : 0 < δ)
    (hSecond : ∀ᶠ n in atTop, (∫ x, (τ n x)^2 ∂Measure.pi (fun _ : Fin (s n) => Q)) ≤ K₂)
    (hMoment : ∀ᶠ n in atTop,
      Integrable (fun x => |τ n x| ^ (2 + δ)) (Measure.pi (fun _ : Fin (s n) => Q)) ∧
      (∫ x, |τ n x| ^ (2 + δ) ∂Measure.pi (fun _ : Fin (s n) => Q)) ≤ Kp)
    (M : ℕ → ℝ) (hM : ∀ᶠ n in atTop, 0 < M n) :
    let ψ (n : ℕ) := forestFirstKernelScore Q (τ n)
    let v (n : ℕ) := forestScoreSecondMoment Q (ψ n)
    let V := forestFirstOrderVariance Q ψ s
    (∀ᶠ n in atTop, 0 < v n) →
    Tendsto (fun n : ℕ => ((n : ℝ) * v n)⁻¹) atTop (𝓝 0) →
    Tendsto (fun n => M n * (Real.sqrt (v n))⁻¹ / Real.sqrt n) atTop (𝓝 0) →
    Tendsto (fun n => ((s n : ℝ) * v n * (M n) ^ δ)⁻¹) atTop (𝓝 0) →
    Tendsto (fun n =>
      ((∫ data, τ n data ∂Measure.pi (fun _ : Fin (s n) => Q)) - target) /
        Real.sqrt (V n)) atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < V n) ∧ Tendsto V atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun n ω => (forestSubsampleAverage (τ n) (fun i : Fin n => Z i.val ω) - target) /
          Real.sqrt (V n)) atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  intro ψ v V hv hInv hCutSmall hCutLarge hBias
  let second (n : ℕ) := ∫ data, (τ n data)^2 ∂Measure.pi (fun _ : Fin (s n) => Q)
  have hnPos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hψ (n : ℕ) : Measurable (ψ n) := by
    by_cases hsn : 0 < s n
    · simpa only [ψ, forestFirstKernelScore, dite_eq_left hsn] using
        forest_kernelScore_measurable Q (hτ n) ⟨0, hsn⟩
    · simp only [ψ, forestFirstKernelScore, dite_eq_right hsn]
      change Measurable (fun _ : E => (0 : ℝ))
      exact measurable_const
  have hψ₂ (n : ℕ) : MemLp (ψ n) 2 Q := by
    by_cases hsn : 0 < s n
    · simpa only [ψ, forestFirstKernelScore, dite_eq_left hsn] using
        forest_kernelScore_memLp Q (hτ n) (hτ₂ n) ⟨0, hsn⟩
    · simp [ψ, forestFirstKernelScore, hsn]
  have hMean (n : ℕ) : ∫ z, ψ n z ∂Q = 0 := by
    by_cases hsn : 0 < s n
    · simpa only [ψ, forestFirstKernelScore, dite_eq_left hsn] using
        forest_kernelScore_mean Q (hτ n) (hτ₂ n) ⟨0, hsn⟩
    · simp [ψ, forestFirstKernelScore, hsn]
  have hv₂ (n : ℕ) : 0 ≤ v n := integral_nonneg fun z => sq_nonneg (ψ n z)
  have hVEq (n : ℕ) : V n = ((s n : ℝ) / n) * ((s n : ℝ) * v n) := by
    dsimp only [V, forestFirstOrderVariance, v]
    ring
  have hPos : ∀ᶠ n in atTop, 0 < V n := by
    filter_upwards [hsPos, hnPos, hv] with n hsn hn hν
    have hs' : 0 < (s n : ℝ) := by exact_mod_cast hsn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [hVEq]
    positivity
  have hVzero : Tendsto V atTop (𝓝 0) := by
    have hK : Tendsto (fun n => ((s n : ℝ) / n) * K₂) atTop (𝓝 0) := by
      simpa only [zero_mul] using hFraction.mul_const K₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK
    · exact hPos.mono (fun _ h => h.le)
    · filter_upwards [hsPos, hSecond] with n hsn hn
      rw [hVEq]
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := forest_kernelScore_energy_le Q (hτ n) (hτ₂ n) (hSymm n) ⟨0, hsn⟩
      have hEq : ψ n = forestKernelScore Q (τ n) ⟨0, hsn⟩ := by
        dsimp only [ψ, forestFirstKernelScore]
        rw [dite_eq_left hsn]
      simpa only [second, v, hEq] using h.trans hn
  let τ₀ (n : ℕ) (x : Fin (s n) → E) := if |τ n x| ≤ M n then τ n x else 0
  let b (n : ℕ) := forestFirstKernelScore Q (τ₀ n)
  let r (n : ℕ) (z : E) := ψ n z - b n z
  have hTrunc : ∀ᶠ n in atTop, (∀ z, |b n z| ≤ 2 * M n) ∧ MemLp (r n) 2 Q ∧
      (s n : ℝ) * forestScoreSecondMoment Q (r n) ≤ Kp / (M n) ^ δ := by
    filter_upwards [hsPos, hM, hMoment] with n hsn hMn hMom
    have h := forest_kernelScore_truncation_bounds Q (hτ n) (hτ₂ n) (hSymm n)
      ⟨0, hsn⟩ hδ hMn hMom.1
    have hscale := div_le_div_of_nonneg_right hMom.2 (Real.rpow_nonneg hMn.le δ)
    simpa only [b, r, ψ, forestFirstKernelScore, dite_eq_left hsn, τ₀] using
      And.intro h.1 (And.intro h.2.1 (h.2.2.trans hscale))
  have hResidual : Tendsto (fun n => (∫ z, (r n z)^2 ∂Q) / v n) atTop (𝓝 0) := by
    have hUp : Tendsto (fun n => Kp * ((s n : ℝ) * v n * (M n) ^ δ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hCutLarge.const_mul Kp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    · exact Eventually.of_forall fun n => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hv₂ n)
    · filter_upwards [hsPos, hv, hM, hTrunc] with n hsn hvn hMn ht
      have hsn' : 0 < (s n : ℝ) := by exact_mod_cast hsn
      have hMn' : 0 < (M n)^δ := Real.rpow_pos_of_pos hMn _
      have hUpper := div_le_div_of_nonneg_right ht.2.2 (mul_pos hsn' hvn).le
      have hEq : ((s n : ℝ) * forestScoreSecondMoment Q (r n)) / ((s n : ℝ) * v n) =
          (∫ z, (r n z)^2 ∂Q) / v n := by
        unfold forestScoreSecondMoment
        exact mul_div_mul_left _ _ hsn'.ne'
      calc
        _ = ((s n : ℝ) * forestScoreSecondMoment Q (r n)) / ((s n : ℝ) * v n) := hEq.symm
        _ ≤ _ := hUpper
        _ = _ := by rw [div_div, mul_comm ((M n)^δ), div_eq_mul_inv]
  have hSmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z,
      |(Real.sqrt (v n))⁻¹ * b n z| ≤ ε * Real.sqrt n / 2 := by
    intro ε hε
    have hHit := Metric.tendsto_nhds.1 hCutSmall (ε / 4) (by positivity)
    filter_upwards [hnPos, hTrunc, hHit] with n hnp ht hHitn z
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hnp
    have hsqrt := Real.sqrt_pos.2 hn'
    have hnCut : M n * (Real.sqrt (v n))⁻¹ / Real.sqrt n < ε / 4 := by
      rw [Real.dist_eq, sub_zero] at hHitn
      exact (le_abs_self _).trans_lt hHitn
    have hCut := (div_lt_iff₀ hsqrt).1 hnCut
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    apply (mul_le_mul_of_nonneg_left (ht.1 z) (inv_nonneg.2 (Real.sqrt_nonneg _))).trans
    nlinarith only [hCut]
  have hLin := forest_lindeberg_of_truncated_scores Q ψ b r hψ
    (fun n z => by dsimp [r]; ring) hSmall (hTrunc.mono (fun _ h => h.2.1.integrable_sq)) hResidual
  have hCLT := forest_firstOrderProjection_gaussian Q μ Z hZ hInd hIdent hLaw ψ s hψ hψ₂
    hMean hsPos hv hLin
  have hAllLaws (i : ℕ) : μ.map (Z i) = Q := (hIdent i).map_eq.trans hLaw
  let R := forestProjectionRemainder Q Z s τ ψ
  have hRBound : ∀ᶠ n in atTop,
      Integrable (fun ω => (R n ω)^2) μ ∧
        (∫ ω, (R n ω)^2 ∂μ) ≤ ((s n : ℝ) / n)^2 * K₂ := by
    filter_upwards [hsPos, hSecond] with n hsn hn
    have hR := forest_iid_subsample_remainder_sq_le Q μ Z hZ hInd hAllLaws
      (hs n) ⟨0, hsn⟩ (hτ n) (hτ₂ n) (hSymm n)
    have hEq : ψ n = forestKernelScore Q (τ n) ⟨0, hsn⟩ := by
      dsimp only [ψ, forestFirstKernelScore]
      rw [dite_eq_left hsn]
    simpa only [R, forestProjectionRemainder, forestFirstOrderProjection, hEq, second] using
      And.intro hR.1 (hR.2.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _)))
  have hRRate : Tendsto (fun n => (∫ ω, (R n ω)^2 ∂μ) / V n) atTop (𝓝 0) := by
    have hUp : Tendsto (fun n : ℕ => K₂ * ((n : ℝ) * v n)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInv.const_mul K₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    · exact hPos.mono fun n h => div_nonneg (integral_nonneg fun _ => sq_nonneg _) h.le
    · filter_upwards [hRBound, hPos, hsPos, hnPos, hv] with n hn hVn hsn hnn hvn
      have hs' : 0 < (s n : ℝ) := by exact_mod_cast hsn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hnn
      refine (div_le_div_of_nonneg_right hn.2 hVn.le).trans_eq ?_
      rw [hVEq]
      field_simp [hs'.ne', hn'.ne', hvn.ne']
  exact ⟨hPos, hVzero, forest_subsampleAverage_gaussian_of_projection Q μ Z hZ s τ ψ target
    hτ hCLT (hRBound.mono fun _ h => h.1) hRRate hBias⟩

end Hansen_METRICS.Ch29
