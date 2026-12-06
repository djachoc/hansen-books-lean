import Hansen_METRICS.Ch20.SeriesGaussianCouplingReadout
import Hansen_METRICS.Ch20.SeriesGaussianScoreMoments

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal InnerProductSpace

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ} [IsProbabilityMeasure P]
  (R : SeriesRegression Ω Ξ S P μ k)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A coupling of the two oracle vectors at the Euclidean norm rate gives the same
uniform rate for all population-standardized series directions. -/
theorem series_pairwise_of_euclidean_coupling
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hN : R.normalityAssumptions)
    (ρ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n)) × EuclideanSpace ℝ (Fin (k n))))
    (hNorm : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ρ n {z | ε ≤ Real.sqrt (Real.log (k n : ℝ)) *
        ‖z.1 - seriesGaussianOracleVector R n z.2‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ρ n {z | ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal
        (Real.sqrt (Real.log (k n : ℝ)) *
          |⟪z.1 - seriesGaussianOracleVector R n z.2,
            seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ|)}) atTop (𝓝 0) := by
  obtain ⟨b, hb, hLower⟩ := hN.positiveVariance
  let B : ℝ := (Real.sqrt b)⁻¹
  have hB : 0 < B := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hNorm (ε / B) (div_pos hε hB)) (Eventually.of_forall (fun _ => bot_le))
    (Eventually.of_forall fun n => measure_mono ?_)
  intro z hz
  have hL := Real.sqrt_nonneg (Real.log (k n : ℝ))
  have hSup : (⨆ x : S, ENNReal.ofReal
        (Real.sqrt (Real.log (k n : ℝ)) *
          |⟪z.1 - seriesGaussianOracleVector R n z.2,
            seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ|)) ≤
      ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ)) *
        ‖z.1 - seriesGaussianOracleVector R n z.2‖ * B) := by
    refine iSup_le (fun x => ENNReal.ofReal_le_ofReal ?_)
    have hDir := series_normalizedDirection_norm_le R (k n) (R.basis (k n) x)
      (hA.positiveGram _) hb hLower
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hDir (norm_nonneg _))) hL
  have hR : ε ≤ Real.sqrt (Real.log (k n : ℝ)) *
      ‖z.1 - seriesGaussianOracleVector R n z.2‖ * B :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hL (norm_nonneg _)) hB.le)).mp
      ((show ENNReal.ofReal ε ≤ _ from hz).trans hSup)
  exact (div_le_iff₀ hB).mpr hR

end Hansen_METRICS.Ch20
