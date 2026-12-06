import Hansen_METRICS.Ch05.ExactInferenceAndCRLB

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

namespace Hansen_METRICS.Ch05

/-- ECON Result (5.14 Cramér–Rao lower bound). The marginal bound for the
regression coefficients also holds for a saturated design. An additional
Gaussian observation with a zero regressor row leaves every estimator based
on the original observations unchanged in distribution. -/
theorem result_5_14_cram_r_rao_lower_beta_fullRank {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β₀ : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {β_tilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hb_meas : Measurable β_tilde)
    (hb_L2 : MemLp β_tilde 2 (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)))
    (h_unbiased : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2), ∀ j : Fin k,
      ∫ y, β_tilde y j ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ p.1)) (p.2 • 1)) = p.1 j) :
    (Matrix.of (fun j₁ j₂ => cov[fun y => β_tilde y j₁, fun y => β_tilde y j₂;
        multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀)) (σ ^ 2 • 1)]) -
      σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef := by
  let Xplus : Matrix (Fin (n + 1)) (Fin k) ℝ := Matrix.of fun i j =>
    Fin.addCases (fun t => X t j) (fun _ : Fin 1 => 0) i
  let A : Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
    if j = Fin.castAdd 1 i then 1 else 0
  let select := ProbabilityTheory.matrixToEuclideanCLMRect A
  have hSelect (f : Fin (n + 1) → ℝ) (i : Fin n) : (A *ᵥ f) i = f (Fin.castAdd 1 i) := by
    simp [A, Matrix.mulVec, dotProduct, ite_mul]
  have hAX : A * Xplus = X := by
    ext i j
    change (A *ᵥ (fun t => Xplus t j)) i = X i j
    rw [hSelect]
    simp [Xplus]
  have hAA : A * Aᵀ = 1 := by
    ext i j
    change (A *ᵥ (fun t => A j t)) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [hSelect]
    simp [A, Matrix.one_apply]
  have hGram : Xplusᵀ * Xplus = Xᵀ * X := by
    ext i j
    simp [Matrix.mul_apply, Xplus, Fin.sum_univ_add]
  have hRank : Xplus.rank = k := by
    rw [← Matrix.rank_transpose_mul_self Xplus, hGram, Matrix.rank_transpose_mul_self, hrank]
  have hkn : k < n + 1 := by
    rw [← hrank]
    exact lt_of_le_of_lt X.rank_le_height (Nat.lt_succ_self n)
  let Pplus (b : Fin k → ℝ) (v : ℝ) :=
    multivariateGaussian (WithLp.toLp 2 (Xplus *ᵥ b)) (v • 1)
  let Pbase (b : Fin k → ℝ) (v : ℝ) :=
    multivariateGaussian (WithLp.toLp 2 (X *ᵥ b)) (v • 1)
  have hLaw (b : Fin k → ℝ) (v : ℝ) (hv : 0 ≤ v) :
      (Pplus b v).map select = Pbase b v := by
    have h := Hansen_PSE.Ch05.theorem_5_15 0 A (WithLp.toLp 2 (Xplus *ᵥ b))
      (Matrix.PosSemidef.one.smul hv)
    have hMean : select (WithLp.toLp 2 (Xplus *ᵥ b)) = WithLp.toLp 2 (X *ᵥ b) := by
      ext i
      simp only [select, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
        Matrix.mulVec_mulVec, hAX]
    have hCov : A * (v • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * Aᵀ = v • 1 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hAA]
    simp only [zero_add] at h
    change (Pplus b v).map select = multivariateGaussian (select (WithLp.toLp 2 (Xplus *ᵥ b))) _ at h
    simpa only [Pbase, hMean, hCov] using h
  let lifted := β_tilde ∘ select
  have hSelectMeas : Measurable select := select.continuous.measurable
  have hLiftedMeas : Measurable lifted := hb_meas.comp hSelectMeas
  have hLiftedL2 : MemLp lifted 2 (Pplus β₀ (σ ^ 2)) := by
    have h : MemLp β_tilde 2 ((Pplus β₀ (σ ^ 2)).map select) := by
      rw [hLaw _ _ (sq_nonneg σ)]
      exact hb_L2
    exact h.comp_of_map hSelectMeas.aemeasurable
  have hV : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2), 0 < p.2 :=
    continuous_snd.continuousAt.eventually_const_lt (sq_pos_of_pos hσ)
  have hLiftedUnbiased : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (β₀, σ ^ 2), ∀ j : Fin k,
      ∫ y, lifted y j ∂(Pplus p.1 p.2) = p.1 j := by
    filter_upwards [h_unbiased, hV] with p hp hv j
    have hm := integral_map (μ := Pplus p.1 p.2) hSelectMeas.aemeasurable
      (f := fun y => β_tilde y j)
      ((PiLp.continuous_apply 2 _ j).measurable.comp hb_meas).aestronglyMeasurable
    rw [hLaw p.1 p.2 hv.le] at hm
    exact hm.symm.trans (hp j)
  have hBound : (Matrix.of (fun i j =>
      cov[fun y => lifted y i, fun y => lifted y j; Pplus β₀ (σ ^ 2)]) -
      σ ^ 2 • (Xplusᵀ * Xplus)⁻¹).PosSemidef :=
    result_5_14_cram_r_rao_lower_beta hkn hRank β₀ hσ hLiftedMeas hLiftedL2 hLiftedUnbiased
  have hCov : Matrix.of (fun i j => cov[fun y => lifted y i, fun y => lifted y j; Pplus β₀ (σ ^ 2)]) =
      Matrix.of (fun i j => cov[fun y => β_tilde y i, fun y => β_tilde y j; Pbase β₀ (σ ^ 2)]) := by
    ext i j
    have hm := covariance_map (μ := Pplus β₀ (σ ^ 2))
      (((PiLp.continuous_apply 2 _ i).measurable.comp hb_meas).aestronglyMeasurable)
      (((PiLp.continuous_apply 2 _ j).measurable.comp hb_meas).aestronglyMeasurable)
      hSelectMeas.aemeasurable
    rw [hLaw β₀ (σ ^ 2) (sq_nonneg σ)] at hm
    exact hm.symm
  rw [hCov, hGram] at hBound
  exact hBound

end Hansen_METRICS.Ch05
