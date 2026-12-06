import Hansen_METRICS.Ch10.BootstrapRegressionMoments
import Hansen_METRICS.Ch10.TrimmedBootstrapVariance

noncomputable section

open Filter Set Function MeasureTheory ProbabilityTheory Matrix Asymptotics
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Hansen_METRICS.Ch10

private theorem efron_replicated_trimmed_covariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} {Z : ∀ n, Ω → (Fin n → Fin n) → EuclideanSpace ℝ (Fin q)}
    {τ : ℕ → ℝ} {B : ℕ → ℕ} {v : ℝ} (i j : Fin q)
    (hτ : Tendsto τ atTop atTop) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hτB : Tendsto (fun n => τ n ^ 4 / (B n : ℝ)) atTop (𝓝 0))
    (hV : TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω _ => ch10c_bootCov (ch10c_efronKernel Ω)
        (fun n ω ι => ch10c_trim (τ n) (Z n ω ι)) n ω i j) (fun _ => v)) :
    ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (fun n ω =>
      (Measure.pi fun _ : Fin (B n) => ch10c_efronKernel Ω n ω).real
        {x | ε < |ch10c_bootVarB (fun ι => ch10c_trim (τ n) (Z n ω ι)) (B n) x i j - v|})
      atTop (fun _ => 0) := by
  intro ε hε
  let C := fun n ω => ch10c_bootCov (ch10c_efronKernel Ω)
    (fun n ω ι => ch10c_trim (τ n) (Z n ω ι)) n ω i j
  let V := fun n ω => ch10c_bootVarB (fun ι => ch10c_trim (τ n) (Z n ω ι)) (B n)
  let R := fun n ω => Measure.pi fun _ : Fin (B n) => ch10c_efronKernel Ω n ω
  let A := fun n ω => (ch10c_efronKernel Ω n ω).real
    {ι | ε / 2 < dist (C n ω) v}
  have hA : TendstoInMeasure P A atTop (fun _ => 0) := hV (ε / 2) (half_pos hε)
  have hB2 : ∀ᶠ n in atTop, 2 ≤ B n := by
    filter_upwards [hB, hτ.eventually_ge_atTop (2 : ℝ), hτB.eventually (Iio_mem_nhds one_pos)] with n hb ht hr
    by_contra hb'
    have h1 : B n = 1 := by omega
    have hr' : τ n ^ 4 < 1 := by simpa [h1] using hr
    have hτ4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 4
    norm_num at hτ4
    linarith
  let D := fun n : ℕ => (256 / (ε / 2) ^ 2) * (τ n ^ 4 / (B n : ℝ))
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [D, mul_zero] using tendsto_const_nhds.mul hτB
  have hEstimate : ∀ᶠ n in atTop, ∀ ω, (R n ω).real {x | ε < |V n ω x i j - v|} ≤ A n ω + D n := by
    filter_upwards [hB2, hτ.eventually_ge_atTop (1 : ℝ)] with n hb ht ω
    by_cases hC : ε / 2 < dist (C n ω) v
    · have ha : A n ω = 1 := by
        dsimp only [A]
        rw [show {ι : Fin n → Fin n | ε / 2 < dist (C n ω) v} = univ by simp [hC]]
        exact probReal_univ
      rw [ha]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by dsimp [D]; positivity))
    · have hd : |C n ω - v| ≤ ε / 2 := by simpa only [Real.dist_eq] using le_of_not_gt hC
      have hsub : {x | ε < |V n ω x i j - v|} ⊆
          {x | ε / 2 ≤ |V n ω x i j - C n ω|} := by
        intro x hx
        change ε < |V n ω x i j - v| at hx
        change ε / 2 ≤ |V n ω x i j - C n ω|
        have ht := abs_sub_le (V n ω x i j) (C n ω) v
        linarith only [hx, hd, ht]
      have hcheb := (theorem_10_11 (κ := ch10c_efronKernel Ω) (Zs := Z)
        (fun _ _ => measurable_of_finite _) (zero_lt_one.trans_le ht) n ω i j (half_pos hε)).1 (B n) hb
      have hrate : 256 * τ n ^ 4 / (↑(B n) * (ε / 2) ^ 2) = D n := by
        dsimp only [D]
        have hbR : (B n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hbR, hε.ne']
      rw [hrate] at hcheb
      have hD0 : 0 ≤ D n := by dsimp [D]; positivity
      have hbound : (R n ω).real {x | ε / 2 ≤ |V n ω x i j - C n ω|} ≤ D n := by
        change R n ω {x | ε / 2 ≤ |V n ω x i j - C n ω|} ≤ ENNReal.ofReal (D n) at hcheb
        simpa only [measureReal_def, ENNReal.toReal_ofReal hD0]
          using ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      exact (measureReal_mono hsub).trans (hbound.trans (le_add_of_nonneg_left measureReal_nonneg))
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_norm.mp hA (δ / 2) (half_pos hδ)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hEstimate, hD.eventually (Iio_mem_nhds (half_pos hδ))] with n hEst hDn
  refine measure_mono fun ω hω => ?_
  change δ ≤ ‖(R n ω).real {x | ε < |V n ω x i j - v|} - 0‖ at hω
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at hω ⊢
  change δ / 2 ≤ |A n ω|
  rw [abs_of_nonneg (show 0 ≤ A n ω from measureReal_nonneg)]
  linarith only [hω, hEst ω, show D n < δ / 2 from hDn]

/-- ECON Theorem 10.19. The replicated trimmed covariance of a smooth
transformation of the pairs-bootstrap OLS estimator converges in bootstrap
probability to the transformed asymptotic covariance. -/
theorem theorem_10_19 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {X : ℕ → Ω → Fin k → ℝ} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable fun ω => (X i ω, Y i ω))
    (hindep : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X 0 ω a * X 0 ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X 0 ω a * Y 0 ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩ : ∀ a b, Ωm a b = ∫ ω, X 0 ω a * X 0 ω b * (Y 0 ω - X 0 ω ⬝ᵥ β) ^ 2 ∂P)
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hg : Measurable g)
    (hgC1 : ContDiffAt ℝ 1 g (WithLp.toLp 2 β))
    {τ : ℕ → ℝ} {B : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    (hτexp : ∃ c : ℝ, (fun n : ℕ => τ n) =O[atTop] fun n : ℕ => Real.exp (c * Real.sqrt n))
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hτB : Tendsto (fun n => τ n ^ 4 / (B n : ℝ)) atTop (𝓝 0)) (i j : Fin q) :
    ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (fun n ω =>
      (Measure.pi fun _ : Fin (B n) => ch10c_efronKernel Ω n ω).real
        {x | ε < |ch10c_bootVarB (fun ι => ch10c_trim (τ n) (Real.sqrt n •
            (g (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω))) -
              g (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_Xmat X n ω) (fun i => Y i ω)))))) (B n) x i j -
          ((ch10c_jacobian g (WithLp.toLp 2 β)).transpose * (Q⁻¹ * Ωm * Q⁻¹) *
            ch10c_jacobian g (WithLp.toLp 2 β)) i j|}) atTop (fun _ => 0) := by
  obtain ⟨h, f, μ, hh, hL2, hμ, hf, hfC, _, hS, hRepr⟩ :=
    regression_moment_model hY4 hX4 hQ hQpd hβ hΩ hg hgC1
  let W := fun i ω => h (X i ω, Y i ω)
  let V := Hansen_PSE.Common.covMatrix (W 0) P
  have hV (a b : Fin (k * k + k)) :
      V a b = cov[fun ω => W 0 ω a, fun ω => W 0 ω b; P] := rfl
  have hτpos : ∀ᶠ n in atTop, 0 < τ n :=
    (hτ.eventually_ge_atTop (1 : ℝ)).mono fun n hn => one_pos.trans_le hn
  have hτrate : ∃ c C : ℝ, ∀ᶠ n : ℕ in atTop, τ n ≤ C * Real.exp (c * Real.sqrt n) := by
    obtain ⟨c, hc⟩ := hτexp
    obtain ⟨C, hC⟩ := hc.bound
    refine ⟨c, C, hC.mono fun n hn => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] at hn
    exact (le_abs_self _).trans hn
  have hCov := trimmed_bootstrap_covariance hmeas hindep hident hh hL2 hμ hV hf hfC hτpos hτ hτrate i j
  rw [show (ch10c_jacobian f μ).transpose * V * ch10c_jacobian f μ = _ from hS] at hCov
  have hRoot := regression_boot_root_eq X Y h f g hRepr
  have hTrim := congrArg (fun (Z : ∀ n : ℕ, Ω → (Fin n → Fin n) → EuclideanSpace ℝ (Fin q))
    n ω ι => ch10c_trim (τ n) (Z n ω ι)) hRoot
  rw [hTrim] at hCov
  exact efron_replicated_trimmed_covariance i j hτ hB hτB hCov

/-- ECON Theorem 10.19. The ideal (`B = ∞`) form: the conditional covariance
`var*[Z_n**]` of the trimmed transformed pairs-bootstrap OLS root converges in
bootstrap probability to `R′ V_β R`. Together with `theorem_10_11` at fixed `n`
this is the iterated-limit reading of the theorem, and `theorem_10_19` is the
joint `B = Bₙ` reading. -/
theorem theorem_10_19_ideal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {X : ℕ → Ω → Fin k → ℝ} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable fun ω => (X i ω, Y i ω))
    (hindep : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X 0 ω a * X 0 ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X 0 ω a * Y 0 ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩ : ∀ a b, Ωm a b = ∫ ω, X 0 ω a * X 0 ω b * (Y 0 ω - X 0 ω ⬝ᵥ β) ^ 2 ∂P)
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hg : Measurable g)
    (hgC1 : ContDiffAt ℝ 1 g (WithLp.toLp 2 β))
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hτexp : ∃ c : ℝ, (fun n : ℕ => τ n) =O[atTop] fun n : ℕ => Real.exp (c * Real.sqrt n))
    (i j : Fin q) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω _ => ch10c_bootCov (ch10c_efronKernel Ω)
        (fun n ω ι => ch10c_trim (τ n) (Real.sqrt n •
          (g (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω))) -
            g (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_Xmat X n ω) (fun i => Y i ω)))))) n ω i j)
      (fun _ => ((ch10c_jacobian g (WithLp.toLp 2 β)).transpose * (Q⁻¹ * Ωm * Q⁻¹) *
        ch10c_jacobian g (WithLp.toLp 2 β)) i j) := by
  obtain ⟨h, f, μ, hh, hL2, hμ, hf, hfC, _, hS, hRepr⟩ :=
    regression_moment_model hY4 hX4 hQ hQpd hβ hΩ hg hgC1
  let W := fun i ω => h (X i ω, Y i ω)
  let V := Hansen_PSE.Common.covMatrix (W 0) P
  have hV (a b : Fin (k * k + k)) :
      V a b = cov[fun ω => W 0 ω a, fun ω => W 0 ω b; P] := rfl
  have hτpos : ∀ᶠ n in atTop, 0 < τ n :=
    (hτ.eventually_ge_atTop (1 : ℝ)).mono fun n hn => one_pos.trans_le hn
  have hτrate : ∃ c C : ℝ, ∀ᶠ n : ℕ in atTop, τ n ≤ C * Real.exp (c * Real.sqrt n) := by
    obtain ⟨c, hc⟩ := hτexp
    obtain ⟨C, hC⟩ := hc.bound
    refine ⟨c, C, hC.mono fun n hn => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] at hn
    exact (le_abs_self _).trans hn
  have hCov := trimmed_bootstrap_covariance hmeas hindep hident hh hL2 hμ hV hf hfC hτpos hτ hτrate i j
  rw [show (ch10c_jacobian f μ).transpose * V * ch10c_jacobian f μ = _ from hS] at hCov
  have hRoot := regression_boot_root_eq X Y h f g hRepr
  have hTrim := congrArg (fun (Z : ∀ n : ℕ, Ω → (Fin n → Fin n) → EuclideanSpace ℝ (Fin q))
    n ω ι => ch10c_trim (τ n) (Z n ω ι)) hRoot
  rw [hTrim] at hCov
  exact hCov

end Hansen_METRICS.Ch10

